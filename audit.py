"""Run the standalone checks, optionally including the pinned 2LTT comparison."""

import argparse
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
REVISION = "79af7b95abc536c0e4ba7bbbe2a2a45c541dab21"

# Names in source order, including declarations inside parameterized modules.
ORDINARY = {
    "HoTT.Extensionality": ["ext"],
    "HoTT.Pushout": ["PO", "inl", "inr", "glue", "universal"],
    "HoTT.Truncation": ["∥_∥", "∣_∣", "squash", "descend"],
    "HoTT.Univalence": ["univalence"],
    "HoTT.Components": ["π₀", "η", "components-set", "elim", "β"],
}
REFERENCE = {
    "2LTT_C.Exotypes.Functions": ["funextᵉ"],
    "2LTT_C.Types.Id_Type": ["FUNEXT"],
    "2LTT_C.Types.Equivalences": ["UNIVALENCE"],
}


def postulates(path, source):
    """Check the layout used here: one signature per declaration in an indented block."""
    names = []
    indent = None
    for number, line in enumerate(source.splitlines(), 1):
        text = line.strip()
        if not text or text.startswith("--"):
            continue
        if re.search(r"\bpostulate\b", text):
            if text != "postulate":
                raise SystemExit(f"{path}:{number}: unexpected postulate syntax")
            indent = 0
        elif indent is not None:
            spaces = len(line) - len(line.lstrip())
            if not indent:
                indent = spaces
            if spaces < indent:
                indent = None
            elif spaces == indent:
                match = re.fullmatch(r"(\S+)\s+:[^;]*", text)
                if not match:
                    raise SystemExit(f"{path}:{number}: unexpected postulate syntax")
                names.append(match[1])
    return names


def inventory(directory, base, expected):
    # All local files have exactly one pragma. Review any change to these options.
    options = {"{-# OPTIONS --safe --without-K #-}", "{-# OPTIONS --without-K #-}"}
    if directory == ROOT / "comparison":
        options.add("{-# OPTIONS --without-K --two-level #-}")
    modules = {}
    for path in directory.rglob("*.agda"):
        name = ".".join(path.relative_to(base).with_suffix("").parts)
        modules[name] = path
        source = path.read_text(encoding="utf-8")
        if directory.parent == ROOT and (
            source.partition("\n")[0] not in options or source.count("{-#") != 1
        ):
            raise SystemExit(f"{path}: review Agda pragmas")
        found = postulates(path, source)
        if found != expected.get(name, []):
            raise SystemExit(f"{path}: postulates {found}, expected {expected.get(name, [])}")
    missing = expected.keys() - modules.keys()
    if missing:
        raise SystemExit(f"Missing postulate modules: {sorted(missing)}")
    print(f"{directory.name}: {len(modules)} modules, {sum(map(len, expected.values()))} postulates")
    return modules


def check(target, sources, allowed, *, safe=False, exclude=()):
    print(f"Checking {target}{' --safe' if safe else ''} ...", flush=True)
    cmd = ["agda", "--no-libraries", "--ignore-interfaces", "-Werror"]
    if safe:
        cmd.append("--safe")
    for directory in sources:
        cmd.extend(["-i", str(directory)])
    run = subprocess.run([*cmd, str(target)], cwd=ROOT, encoding="utf-8",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode:
        raise SystemExit(run.stdout or f"agda failed for {target}")

    # With interfaces ignored, Agda reports each source in its import trace.
    loaded = {}
    for line in run.stdout.splitlines():
        match = re.fullmatch(r"\s*Checking (\S+) \((.+)\)\.", line)
        if match and not match[1].startswith("Agda."):
            name, path = match.groups()
            if not any(modules.get(name) == Path(path) for modules in sources.values()):
                raise SystemExit(f"{target}: unexpected source for {name}: {path}")
            loaded[name] = Path(path)
    if target not in loaded.values():
        raise SystemExit(f"{target}: missing from source trace")
    sites = loaded.keys() & (ORDINARY.keys() | REFERENCE.keys())
    if sites != allowed:
        raise SystemExit(f"{target}: postulate modules {sorted(sites)}, expected {sorted(allowed)}")
    unexpected = [name for name in loaded
                  if any(name == mod or name.startswith(mod + ".") for mod in exclude)]
    if unexpected:
        raise SystemExit(f"{target}: unexpected imports: {sorted(unexpected)}")
    print(f"  OK: {len(loaded)} modules; postulate modules: {', '.join(sorted(sites)) or 'none'}")
    return set(loaded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--two-level", type=Path, metavar="CHECKOUT",
                        help="also check the comparisons against this 2LTT-Agda checkout")
    args = parser.parse_args()
    src = ROOT / "src"
    sources = {src: inventory(src, src, ORDINARY)}
    if args.two_level:
        ref = args.two_level.resolve()
        git = ["git", "-C", str(ref)]
        revision = subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip()
        if revision != REVISION or subprocess.check_output(git + ["status", "--porcelain", "--", "2LTT_C"]):
            raise SystemExit(f"Expected a clean 2LTT_C at {REVISION}")
        comp = ROOT / "comparison"
        comparison = {comp: inventory(comp, comp, {}), **sources,
                      ref: inventory(ref / "2LTT_C", ref, REFERENCE)}

    covered = check(src / "Construction.agda", sources, set(), safe=True)
    covered |= check(src / "Construction/Fillers.agda", sources, set(), safe=True)
    covered |= check(src / "Examples/LowDimensions.agda", sources, set(), safe=True)
    covered |= check(src / "Foundations.agda", sources, {"HoTT.Extensionality", "HoTT.Pushout"})
    # Set truncation enters through choice or the least class of bounded sets.
    axiomatic = ORDINARY.keys() - {"HoTT.Components"}
    small = ("Bounded", "BoundedCovers", "Absorbing")
    covered |= check(src / "Main.agda", sources, axiomatic, exclude=small)
    covered |= check(src / "Examples/Laws.agda", sources, axiomatic)
    covered |= check(src / "Examples/NameLevels.agda", sources, axiomatic, exclude=small)
    covered |= check(src / "Examples/Sets.agda", sources, axiomatic)
    covered |= check(src / "Examples/Classical.agda", sources, ORDINARY.keys(), exclude=small)
    covered |= check(src / "Examples/BoundedCovers.agda", sources, axiomatic,
                     exclude=("Bounded.Least", "Absorbing", "Classical"))
    covered |= check(src / "Examples/Absorbing.agda", sources, ORDINARY.keys(),
                     exclude=("Classical",))
    missing = sources[src].keys() - covered
    if args.two_level:
        compared = check(comp / "Comparison.agda", comparison, REFERENCE.keys())
        compared |= check(comp / "AxiomComparison.agda", comparison, axiomatic | REFERENCE.keys())
        compared |= check(comp / "ClassicalComparison.agda", comparison, ORDINARY.keys() | REFERENCE.keys())
        compared |= check(comp / "AbsorbingComparison.agda", comparison,
                          ORDINARY.keys() | REFERENCE.keys(), exclude=("Classical",))
        compared |= check(comp / "LimitComparison.agda", comparison, axiomatic | REFERENCE.keys())
        compared |= check(comp / "AbsorbingLimitComparison.agda", comparison,
                          ORDINARY.keys() | REFERENCE.keys(), exclude=("Classical",))
        missing |= comparison[comp].keys() - compared
    if missing:
        raise SystemExit(f"Unchecked modules: {sorted(missing)}")
    print("Audit passed.")


if __name__ == "__main__":
    main()
