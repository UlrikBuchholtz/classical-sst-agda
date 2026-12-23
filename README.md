# Semi-simplicial types from classical choice in Agda

This Agda formalization constructs the type of semi-simplicial types in
book homotopy type theory, assuming **choice for sets and the existence
of small set covers**. Starting with a type of vertices, one specifies
a type of edges for each pair of vertices, a type of triangles for each
triangle boundary, and so on. The fillers in every dimension can form
arbitrary small types.

[Main](src/Main.agda) defines the whole tower by induction on an ordinary
natural number. A semi-simplicial type is a compatible sequence in this
tower. An optional [comparison in two-level type theory](#finite-comparison-in-2ltt)
identifies the tower at every finite height with Elif Üsküplü’s
formalization, including the boundary types and the maps that forget the
top dimension.

The companion [AnTT formalization](https://github.com/UlrikBuchholtz/classical-sst)
also develops applications to higher category theory.

## Quick start

With Agda 2.9.0, run this from the repository root:

```sh
agda --no-libraries -i src src/Main.agda
```

The ordinary build uses only Agda primitives and builtins. For incremental
work, `agda src/Main.agda` uses the local [library file](classical-sst.agda-lib).

- [The construction](#the-construction) gives the interface and the first two boundary calculations.
- [Proof and repository map](#proof-and-repository-map) explains where choice enters and how the induction works.
- [Assumptions](#assumptions) lists the postulates and the scope of `--safe`.
- [Checking the comparison](#checking-the-comparison) and [running the audit](#running-the-audit) give the remaining build commands.

## The construction

Fix a universe level `i`. In [Main](src/Main.agda), `FromCovers` takes
ordinary choice for sets and mere small set covers. `FromChoice` takes
the equivalent form of choice with type-valued fibres:

```agda
open import Main

module A (i : Level) (ac : ACset i) (sc : Covers i) = FromCovers i ac sc
module B (i : Level) (ac : ACtype i) = FromChoice i ac
```

Both expose the following definitions. `F n` classifies semi-simplicial
types through dimension `n`. For `X : F n`, the matching type `M n X`
consists of labelled boundaries of an `(n + 1)`-simplex. Extending `X`
amounts to giving a type of fillers for each such boundary.

```text
F    : ℕ → Set (lsuc i)
M    : (n : ℕ) → F n → Set i
drop : (n : ℕ) → F (suc n) → F n

F zero    ≡ Set i
F (suc n) ≡ Σ (F n) (λ X → M n X → Set i)
drop n    ≡ fst

SST : Set (lsuc i)
SST = Σ ((n : ℕ) → F n) λ X → (n : ℕ) → drop n (X (suc n)) ≡ X n
```

The three equations hold by conversion, even for a variable `n`.
[Examples.Classical](src/Examples/Classical.agda) checks them by `refl`.

For example, an edge boundary is a pair of vertices. Given an edge
family `D : X → X → Set i`, let `E : M 0 X → Set i` apply `D` to the
two endpoints. A triangle boundary then consists of three vertices and
one edge for each pair, in the order `01, 02, 12`:

```text
M 0 X       ≃ X × X
M 1 (X , E) ≃ Σ (X × X × X) λ (a , b , c) → D a b × D a c × D b c
```

See `Boundaries X` in either entry point, or the proofs
`endpoints-of-edge`, `Triangle.boundary` and `Triangle.order` in
[Examples.LowDimensions](src/Examples/LowDimensions.agda).

### The two forms of choice

Write `∥ A ∥` for propositional truncation. For a set `I : Set i` and
a family `D : I → Set i`, `ACtype i` gives

```text
((x : I) → ∥ D x ∥) → ∥ ((x : I) → D x) ∥.
```

`ACset i` requires in addition that every `D x` be a set. `Covers i`
says that every `X : Set i` merely admits a surjection from a set in
`Set i`. Surjectivity means that each fibre is merely inhabited.

[Classical.Choice](src/Classical/Choice.agda) proves
`hypotheses : ACtype i ≃ Classical i`, where `Classical i` pairs
`ACset i` with `Covers i`. One direction uses choice to obtain mere
representatives for the components of `X`. For the converse, cover
`Σ I D` by a set and apply set choice to the fibres of its projection
to `I`. The conclusion is truncated, so a mere cover suffices.

## Proof and repository map

The key problem is to restrict a labelled simplex along a face.
Restricting a newly added filler requires a path
between two ways of computing its boundary: restricting twice or along
the composite face. These paths matter because the fillers can be
higher types.

The construction first computes the paths using auxiliary **names**
that belong to sets. It then proves that the paths descend to the
labels themselves. The interface between these two arguments is
[`Operation i`](src/Construction/Supply.agda).

### Names and placements

For each `X : Set i`, a supply consists of a parameter type
`Θ : Set (lsuc i)`, sets `N θ : Set i` and labellings `h θ : N θ → X`.
Given a finite `J : Set`, a placement of a list `x : J → X` chooses one parameter,
distinct names for the entries, and paths witnessing their labels:

```text
Placed J x = Σ Θ λ θ → Σ (J ↪ N θ) λ a → (t : J) → h θ (fst a t) ≡ x t
```

For instance, two vertices with the same label still get distinct
names. The paths in the last component are called *pins*.

`Operation i` supplies this data for every `X`, with the following
[adequacy](src/Construction/Adequacy.agda) property. For every finite
`J`, including the empty one, and every `u v : Y` in a small type `Y`,
the constant map

```text
(u ≡ v) → (Placed J x → u ≡ v)
```

is an equivalence. Its inverse turns a path computed at each placement
into a single path on the labels.

### From placements to the tower

Start at [Construction.Tower](src/Construction.agda) for the public
equations and [Construction.Iteration](src/Construction/Iteration.agda)
for the recursion. The state at height `n` stores rows of labellings of
the `n`-skeletons of larger simplices, their restriction maps and a
presentation by names. The first row is `M n X`.

| Where to look | What to follow |
|---|---|
| [Columns](src/Faces/Columns.agda), [Classification](src/Faces/Classification.agda), [Enumeration](src/Faces/Enumeration.agda) | Face selections `Tag p t` compose by substitution and correspond to strictly increasing maps `Fin (suc p) → Fin (suc t)`. |
| [Vertex](src/Construction/Vertex.agda), [Subselection](src/Faces/Subselection.agda) | Distinct vertex names remain distinct under every further restriction. |
| [Move](src/Construction/Move.agda), [Update](src/Construction/Update.agda) | Adequacy makes the type of composition paths together with their commuting squares contractible. The chosen paths transport the new fillers. |
| [Step](src/Construction/Step.agda), [Renewal](src/Construction/Renewal.agda) | A placement splits into an old placement and a fresh list. Sethood fills coherence equations on names while the comparison retains the actual paths on labels. |

The state and `Operation i` live in `Set (lsuc (lsuc i))` because they
include a parameter type in `Set (lsuc i)`. Each row lives in `Set i`.
Only the preceding classifier and its first row enter the next classifier,
so `F n` stays in `Set (lsuc i)` without resizing.

### From choice to placements

[Classical.ChoiceSupply](src/Classical/ChoiceSupply.agda) assembles the
operation. It proves the stronger property that every placement type is
**acyclic**, meaning its suspension is contractible.

- **Produce covers.** Choice gives mere sections of `X → π₀ X` and mere
  paths between sections. [ListParameter](src/Supply/ListParameter.agda)
  and [ListCovers](src/Supply/ListCovers.agda) turn these into an acyclic
  family of covers. A separate application of set choice in
  [Classical.Choice](src/Classical/Choice.agda) gives decidable equality
  on name sets by Diaconescu’s argument.
- **Accommodate finite lists.** [LabelledBlocks](src/Supply/LabelledBlocks.agda)
  adjoins countably many copies of a labelled set. [MarkedColimit](src/Supply/MarkedColimit.agda)
  and [MarkedTail](src/Supply/MarkedTail.agda) track finitely many marked
  names and their pins. [PlacementDeletion](src/Supply/PlacementDeletion.agda)
  shows that deleting and reinserting these names preserves acyclicity.
- **Prove acyclicity.** Both the list and labelled block arguments use
  [BinaryBlocks](src/Supply/BinaryBlocks.agda). Its two criteria reduce
  the problem to [finite joins of paths](src/Supply/FiniteJoins.agda),
  [forward orbits](src/Supply/Orbits.agda) and
  [null maps between suspensions](src/Supply/SuspendedBlocks.agda).
  [Supply.Criteria](src/Supply/Criteria.agda) collects the results.
- **Descend to labels.** [PlacementSum](src/Supply/PlacementSum.agda)
  combines the supplies over the family of covers.
  [HoTT.Acyclic](src/HoTT/Acyclic.agda) proves the constant-map
  equivalence above from contractibility of the suspension.

For the underlying colimit arguments, start with
[Foundations](src/Foundations.agda). [Sequential](src/HoTT/Sequential.agda)
coequalizes the identity and the shift on `Σ ℕ A`.
[Flattening](src/HoTT/Flattening.agda) proves that taking the total
space of a family over the colimit agrees with taking the colimit of
the total spaces. [Pullback.generator](src/HoTT/Pullback.agda) computes
the path used to transport a mark.

## Finite comparison in 2LTT

The optional `comparison/` build uses the same `Construction.Iteration`
as `Main`. [Target](comparison/Target.agda) states the comparison,
[Comparison](comparison/Comparison.agda) proves it for any `Operation i`,
and [ClassicalComparison](comparison/ClassicalComparison.agda) specializes
it to both classical entry points.

For an outer natural number `k : ℕᵉ`, let `n = height k` be its ordinary
counterpart. Write `SST₂` for the reference family, `e k` for the forward
map of `classifier k`, and `B k y` for the reference boundary after
unpacking `y`. The reference starts with the empty diagram, so its
vertices occur at `succᵉ zeroᵉ`.

```text
classifier k : F n ≃ SST₂ i (succᵉ k)
boundary k x : M n x ≃ B k (e k x)
extend k x D : e (succᵉ k) (x , D) ≡ (e k x , λ b → D (back (asIso (boundary k x)) b))
drop-square k z : trunc i (succᵉ k) (e (succᵉ k) z) ≡ e k (drop n z)
```

The extension uses the inverse of **the displayed boundary equivalence**.
Projecting the extension path gives the drop square. This is an external
comparison at each finite height; it makes no claim about an equivalence
of infinite limits.

- [Strict.Iteration](comparison/Strict/Iteration.agda) compares the whole
  inner state with an auxiliary presentation whose restrictions compose
  by outer equality.
- [Tags](comparison/Faces/Tags.agda) reads the reference’s last vertex
  first. [Products](comparison/Faces/Products.agda) and
  [Rows](comparison/Faces/Rows.agda) identify the dependent products on
  faces and prove compatibility with restriction.
- [Vertices](comparison/Faces/Vertices.agda) starts the row comparison.
  [Shifted](comparison/Faces/Shifted.agda) aligns the dimensions as the
  rows advance. In [Comparison](comparison/Comparison.agda), `Assemble.build`
  constructs the reference diagram and all row comparisons together;
  `Packing.inverse` keeps the inverse fixed when packing the diagram.

### Checking the comparison

The reference is the noncumulative
[`2LTT_C`](https://github.com/UnivalencePrinciple/2LTT-Agda/tree/79af7b95abc536c0e4ba7bbbe2a2a45c541dab21/2LTT_C).
To check both entry points without registering a library, run from the
repository root:

```sh
TWO_LEVEL="$PWD/../2LTT-Agda"
git clone https://github.com/UnivalencePrinciple/2LTT-Agda.git "$TWO_LEVEL"
git -C "$TWO_LEVEL" checkout --detach 79af7b95abc536c0e4ba7bbbe2a2a45c541dab21
agda --no-libraries -i comparison -i src -i "$TWO_LEVEL" comparison/Comparison.agda
agda --no-libraries -i comparison -i src -i "$TWO_LEVEL" comparison/ClassicalComparison.agda
```

Alternatively, [comparison.agda-lib](comparison/comparison.agda-lib)
declares `depend: two-level-tt`. Register the absolute path of
`$TWO_LEVEL/two-level-tt.agda-lib` in Agda’s `libraries` file, then run
`agda ClassicalComparison.agda` from `comparison/`.

## Assumptions

All local modules use `--without-K`. The proofs use judgmental record η,
in particular for Σ, unit and `Tag`. The tower and the low-dimensional
examples check with `--safe`. They take function extensionality and a
placement operation as explicit parameters.

`Main` takes choice as a parameter and imports five modules with
postulates:

| Module | Assumption |
|---|---|
| [Extensionality](src/HoTT/Extensionality.agda) | A section of `happly` at every pair of universe levels |
| [Univalence](src/HoTT/Univalence.agda) | `id-to-equiv` is an equivalence in each universe |
| [Pushout](src/HoTT/Pushout.agda) | Pushouts for which dependent restriction to cocones is an equivalence, giving propositional computation including on glue |
| [Truncation](src/HoTT/Truncation.agda) | Propositional truncation with elimination into propositions at any level |
| [Components](src/HoTT/Components.agda) | Set truncation with dependent elimination into sets at any level and propositional computation |

There are no postulates in `comparison/`. The reference imports declare
`funextᵉ`, `FUNEXT` and `UNIVALENCE`. The reference proves `UIPᵉ` for
outer equality. Only the optional build uses `--two-level`.

## Running the audit

All eight checks passed with Agda 2.9.0. The optional [audit runner](audit.py)
uses the Python 3 standard library. From the repository root:

```sh
python3 audit.py                          # six ordinary checks
python3 audit.py --two-level "$TWO_LEVEL" # also check both comparisons
```

The full audit requires a clean `2LTT_C` at the revision above. Each
check runs `agda` with `--no-libraries --ignore-interfaces -Werror`.
The runner checks coverage of the local modules, Agda pragmas and the
names and locations of postulate declarations. It reports which
postulate modules Agda checks, without inferring which axioms occur
in the elaborated proof terms.

<details>
<summary>Run the eight checks directly with Agda</summary>

```sh
agda --no-libraries --ignore-interfaces -Werror --safe -i src src/Construction.agda
agda --no-libraries --ignore-interfaces -Werror --safe -i src src/Examples/LowDimensions.agda
agda --no-libraries --ignore-interfaces -Werror -i src src/Foundations.agda
agda --no-libraries --ignore-interfaces -Werror -i src src/Supply/Criteria.agda
agda --no-libraries --ignore-interfaces -Werror -i src src/Main.agda
agda --no-libraries --ignore-interfaces -Werror -i src src/Examples/Classical.agda
agda --no-libraries --ignore-interfaces -Werror -i comparison -i src -i "$TWO_LEVEL" comparison/Comparison.agda
agda --no-libraries --ignore-interfaces -Werror -i comparison -i src -i "$TWO_LEVEL" comparison/ClassicalComparison.agda
```

</details>

## Sources and license

- The [AnTT development](https://github.com/UlrikBuchholtz/classical-sst)
  at `49778443247f` supplied arguments for renewal (`Placement/Step`),
  flattening (`Base/Flattening`), acyclicity (`Base/Acyclic`) and the
  equivalence of choice hypotheses (`Hyp`).
- The sequential colimit presentation follows `Core.CanonicalSequentialColimits`
  by `samueltoth` in `agda-synthetic-categories` at `cfa8ead4`.
- The constant-cocone criterion in [NullTransitions](src/Supply/NullTransitions.agda)
  comes from `synthetic-homotopy-theory.commutator-towers` in agda-unimath
  at `244ca4c3cd76333bc98a3dfff87accfbb799dfa5`.

This project is [MIT licensed](LICENSE). The Agda formalization,
documentation and audit runner were prepared with AI assistance.
