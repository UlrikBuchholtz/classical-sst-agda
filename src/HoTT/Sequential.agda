{-# OPTIONS --without-K #-}

-- Coequalize identity and shift on the sum of the stages, as in
-- Core.CanonicalSequentialColimits (stt, author samueltoth).
module HoTT.Sequential where

open import HoTT.Coequalizer public
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

Sequence : (i : Level) → Set (lsuc i)
Sequence i = Σ (ℕ → Set i) λ A → (n : ℕ) → A n → A (suc n)

module Seq {i : Level} (D : Sequence i) where
  private
    A = fst D
    t = snd D
    module Q = Parallel {A = Σ ℕ A} (λ z → z) (λ z → suc (fst z) , t (fst z) (snd z))
  open Q public using () renaming (Coeq to Colim)

  ι : (n : ℕ) → A n → Colim
  ι n x = Q.inc (n , x)

  glue : (n : ℕ) (x : A n) → ι n x ≡ ι (suc n) (t n x)
  glue n x = Q.rel (n , x)

  DCone : ∀ {j} → (Colim → Set j) → Set (i ⊔ j)
  DCone P = Σ ((n : ℕ) (x : A n) → P (ι n x)) λ s →
            (n : ℕ) (x : A n) → tr P (glue n x) (s n x) ≡ s (suc n) (t n x)

  Cone : ∀ {j} → Set j → Set (i ⊔ j)
  Cone Z = Σ ((n : ℕ) → A n → Z) λ s → (n : ℕ) (x : A n) → s n x ≡ s (suc n) (t n x)

  dependent : ∀ {j} (P : Colim → Set j) → Iso ((z : Colim) → P z) (DCone P)
  dependent P = Q.Dep.up P then iso
    (λ w → (λ n x → fst w (n , x)) , λ n x → snd w (n , x))
    (λ c → (λ z → fst c (fst z) (snd z)) , λ z → snd c (fst z) (snd z))
    (λ _ → refl) (λ _ → refl)

  module _ {j : Level} {Z : Set j} where
    restrict : (Colim → Z) → Cone Z
    restrict f = (λ n x → f (ι n x)) , λ n x → ap f (glue n x)

    private
      chain : Iso (Colim → Z) (Cone Z)
      chain = dependent (λ _ → Z) then alongΣ λ s → Π-iso λ n → Π-iso λ x →
        constant-over (glue n x) (s n x) (s (suc n) (t n x))

    up : Iso (Colim → Z) (Cone Z)
    up = retarget chain restrict λ f →
      ap (λ h → fst (restrict f) , h) (fe λ n → fe λ x → constant-ap f (glue n x))

    rec : Cone Z → Colim → Z
    rec = back up

    β : (c : Cone Z) → restrict (rec c) ≡ c
    β c = right up c

    generator : (c : Cone Z) (n : ℕ) (x : A n) → rec c (ι n x) ≡ fst c n x
    generator c n x = ap (λ d → fst d n x) (β c)
