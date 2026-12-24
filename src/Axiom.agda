{-# OPTIONS --without-K #-}

-- The axiom of acyclic set covers, its easy cases and first consequences.
--
-- A type is acyclic if its suspension is contractible. For a small type Y,
-- the axiom gives a connected type F and, for each f : F, a small set N f of
-- names with labels h f : N f → Y. All names of a point y, for all f
-- together, must form an acyclic type.
--
-- THE AXIOM IS DATA. It is an operation which chooses F, N and h for every
-- small type Y. It is not a proposition, and it is not the statement that
-- such F, N and h merely exist. The construction uses the chosen data.
module Axiom where

open import HoTT.Logic
open import HoTT.Univalence using (univalence)
open import HoTT.Levels using (Truncated)
open import HoTT.Acyclic public using (Acyclic)
open import HoTT.Acyclic using (module Acyclicity; acyclic-contr)
open import Agda.Builtin.Nat using (zero) renaming (Nat to ℕ)

record AcyclicSetCover {i : Level} (Y : Set i) : Set (lsuc (lsuc i)) where
  field
    F : Set (lsuc i)
    inhabited : ∥ F ∥
    connected : (f g : F) → ∥ f ≡ g ∥
    N : F → Set i
    sets : (f : F) → IsSet (N f)
    h : (f : F) → N f → Y
    acyclic : (y : Y) → Acyclic (Σ F λ f → Fibre (h f) y)

-- The axiom for a universe, and for its m-truncated types only.
AcyclicSetCovers : (i : Level) → Set (lsuc (lsuc i))
AcyclicSetCovers i = (Y : Set i) → AcyclicSetCover Y

TruncatedSetCovers : (i : Level) → ℕ → Set (lsuc (lsuc i))
TruncatedSetCovers i m = (Y : Set i) → Truncated m Y → AcyclicSetCover Y

restrict : ∀ {i} → AcyclicSetCovers i → ∀ m → TruncatedSetCovers i m
restrict one m Y _ = one Y

record Lift {i : Level} (A : Set i) : Set (lsuc i) where
  constructor up
  field down : A

module _ {i : Level} (Y : Set i) where
  -- A set names itself.
  of-set : IsSet Y → AcyclicSetCover Y
  of-set s = record
    { F = One (lsuc i) ; inhabited = ∣ ⋆ ∣ ; connected = λ _ _ → ∣ refl ∣
    ; N = λ _ → Y ; sets = λ _ → s ; h = λ _ y → y
    ; acyclic = λ y → acyclic-contr ((⋆ , y , refl) , λ { (_ , _ , refl) → refl }) }

  -- If Y is connected, its points can be the parameters, with one name each.
  of-connected : ∥ Y ∥ → ((x y : Y) → ∥ x ≡ y ∥) → AcyclicSetCover Y
  of-connected inhabited connected = record
    { F = Lift Y ; inhabited = map up inhabited
    ; connected = λ { (up x) (up y) → map (ap up) (connected x y) }
    ; N = λ _ → One i ; sets = λ _ → one-set ; h = λ f _ → Lift.down f
    ; acyclic = λ y → acyclic-contr ((up y , ⋆ , refl) , λ { (_ , _ , refl) → refl }) }

-- So the axiom holds for sets without any assumption.
for-sets : (i : Level) → TruncatedSetCovers i zero
for-sets i Y s = of-set Y (λ {x} {y} → s x y)

-- Acyclic types are merely inhabited: a map from P to the proposition 1 ≡ ∥P∥
-- determines a point of it.
acyclic-inhabited : ∀ {i} {P : Set i} → Acyclic P → ∥ P ∥
acyclic-inhabited {i} {P} a =
  tr (λ A → A) (fst (fst (Acyclicity.diagonal P a (One i) ∥ P ∥ (λ p → true ∣ p ∣)))) ⋆
  where
  true : ∥ P ∥ → One i ≡ ∥ P ∥
  true p = fst (fst (univalence (equiv (iso (λ _ → p) (λ _ → ⋆) (λ _ → refl) (squash p)))))

-- Every single h f is surjective, since F is connected.
module _ {i : Level} {Y : Set i} (o : AcyclicSetCover Y) where
  open AcyclicSetCover o

  surjective : (f : F) → Surjective (h f)
  surjective f y = descend squash
    (λ { (g , u) → map (λ p → tr (λ g → Fibre (h g) y) p u) (connected g f) })
    (acyclic-inhabited (acyclic y))

-- Hence the axiom implies that sets cover.
SetsCover : (i : Level) → Set (lsuc i)
SetsCover i = (X : Set i) → ∥ (Σ (Set i) λ S → Σ (IsSet S) λ _ → Σ (S → X) Surjective) ∥

sets-cover : (i : Level) → AcyclicSetCovers i → SetsCover i
sets-cover i one X = map (λ f → N f , sets f , h f , surjective (one X) f) inhabited
  where open AcyclicSetCover (one X)
