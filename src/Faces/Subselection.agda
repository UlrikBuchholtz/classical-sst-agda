{-# OPTIONS --safe --without-K #-}

-- Masks cancel on the left, so selections preserve lists without repetition.
module Faces.Subselection where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Faces.Columns using (Tag; id; _∘_)
open import Faces.Finite using (Fin; first; next; Injective)
open import Faces.Classification using (_≺_; Increasing; read; module Classification)

private
  variable
    i : Level
    m n p d : Nat

  absurd : {A : Set} → false ≡ true → A
  absurd ()

  irreflexive : (x y : Fin n) → x ≡ y → (x ≺ y) ≡ false
  irreflexive first .first refl = refl
  irreflexive (next x) .(next x) refl = irreflexive x x refl

  compare : (x y : Fin n) → ((x ≺ y) ≡ true → false ≡ true) →
            ((y ≺ x) ≡ true → false ≡ true) → x ≡ y
  compare first first l r = refl
  compare first (next y) l r = absurd (l refl)
  compare (next x) first l r = absurd (r refl)
  compare (next x) (next y) l r = ap next (compare x y l r)

  increasing-inj : (f : Fin m → Fin n) → Increasing f → Injective f
  increasing-inj f h x y e =
    compare x y (λ p → inv (irreflexive _ _ e) ∙ h x y p)
                (λ q → inv (irreflexive _ _ (inv e)) ∙ h y x q)

module Action (ext₀ : FunExt lzero lzero) where
  open Classification ext₀

  cancel : (s : Tag d m) → Injective (λ (l : Tag p d) → s ∘ l)
  cancel s l k e = by-read l k λ i →
    increasing-inj (read s) (strict s) _ _
      (inv (read-compose s l i) ∙ ap (λ t → read t i) e ∙ read-compose s k i)

-- Paths move along paths of both ends, computing at refl.
move : {A : Set i} {a b x y : A} → x ≡ a → y ≡ b → x ≡ y → a ≡ b
move refl refl q = q

-- Lists of tags without repetition. Quantifying over all later selections
-- makes restriction compose by conversion.
module Stable {i : Level} {K : Set i} (ext₀ : FunExt lzero lzero)
              (ext : FunExt lzero i) (down : FunExt i lzero) where
  open Classification ext₀ using (tags-set)
  open Action ext₀

  Good : (Tag p m → K) → Set i
  Good {p} {m} u = (k : Nat) (s : Tag k m) → Injective (λ (t : Tag p k) → u (s ∘ t))

  -- Keep these proofs folded when states are compared.
  opaque
    distinct-prop : (u : Tag p m → K) (v w : Injective u) → v ≡ w
    distinct-prop {p} {m} u v w = funext ext λ x → funext ext λ y → funext down λ q →
      tags-set p m (v x y q) (w x y q)

    good-prop : (u : Tag p m → K) (v w : Good u) → v ≡ w
    good-prop u v w = funext ext λ k → funext ext λ s →
      distinct-prop (λ t → u (s ∘ t)) (v k s) (w k s)

  distinct : (u : Tag p m → K) → Good u → Injective u
  distinct {m = m} u g = g m id

  good : (u : Tag p m → K) → Injective u → Good u
  good u v k s x y q = cancel s x y (v _ _ q)

  -- The tags of a selection may agree only up to paths.
  select : (s : Tag d m) (u : Tag p m → K) {v : Tag p d → K} →
           ((t : Tag p d) → v t ≡ u (s ∘ t)) → Good u → Good v
  select s u e g k l x y q = g k (s ∘ l) x y (move (e (l ∘ x)) (e (l ∘ y)) q)
