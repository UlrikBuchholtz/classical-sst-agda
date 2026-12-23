{-# OPTIONS --without-K #-}

-- The suspension is the pushout of the two maps to the unit type.
module HoTT.Suspension where

open import HoTT.Pushout public
open import Agda.Builtin.Unit using (tt)

module Suspension {i : Level} (A : Set i) where
  module S = Span {C = A} (λ _ → tt) (λ _ → tt)
  open S public using () renaming (PO to Susp; glue to merid)

  north south : Susp
  north = S.inl tt
  south = S.inr tt

  Cone : ∀ {j} → Set j → Set (i ⊔ j)
  Cone Y = Σ Y λ y → Σ Y λ x → A → x ≡ y

  module _ {j : Level} {Y : Set j} where
    restrict : (Susp → Y) → Cone Y
    restrict g = g south , g north , λ a → ap g (merid a)

    private
      chain : Iso (Susp → Y) (Cone Y)
      chain =
        S.Dep.up (λ _ → Y) then
        iso (λ c → fst c tt , fst (snd c) tt , snd (snd c))
            (λ c → (λ _ → fst c) , (λ _ → fst (snd c)) , snd (snd c))
            (λ _ → refl) (λ _ → refl) then
        alongΣ λ y → alongΣ λ x → Π-iso λ a → constant-over (merid a) x y

    up : Iso (Susp → Y) (Cone Y)
    up = retarget chain restrict λ g →
      ap (λ h → g south , g north , h) (fe λ a → constant-ap g (merid a))

  -- Only descent of this particular family of meridians is needed.
  private
    over : {x y : Susp} (p q : x ≡ y) → q ≡ p →
           tr (λ w → y ≡ w) p (inv q) ≡ refl
    over refl ._ refl = refl

  contract : (q : north ≡ south) → ((a : A) → q ≡ merid a) → isContr Susp
  contract q h = south , back (S.Dep.up (λ z → south ≡ z))
    ((λ _ → refl) , (λ _ → inv q) , λ a → over (merid a) q (h a))

Acyclic : ∀ {i} → Set i → Set i
Acyclic A = isContr (Suspension.Susp A)

