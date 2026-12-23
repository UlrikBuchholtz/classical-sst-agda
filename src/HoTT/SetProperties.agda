{-# OPTIONS --without-K #-}

-- Proof irrelevance for set witnesses, and products at mixed levels.
module HoTT.SetProperties where

open import HoTT.Sets public
open import HoTT.Truncation

set-prop : ∀ {i} {A : Set i} → IsProp (IsSet A)
set-prop {A = A} s t = ap implicit
  (fe λ x → fe λ y → fe λ p → fe λ q → Closure.prop-set (s {x} {y}) (s p q) (t p q))
  where
  Proof = (x y : A) (p q : x ≡ y) → p ≡ q
  implicit : Proof → IsSet A
  implicit h {x} {y} = h x y

module _ {i j : Level} {A : Set i} {B : Set j} where
  private
    pair : {x y : Σ A (λ _ → B)} → fst x ≡ fst y → snd x ≡ snd y → x ≡ y
    pair refl refl = refl

    law : {x y : Σ A (λ _ → B)} (p : x ≡ y) → pair (ap fst p) (ap snd p) ≡ p
    law refl = refl

  product-set : IsSet A → IsSet B → IsSet (Σ A (λ _ → B))
  product-set s t {x} {y} p q = inv (law p) ∙
    ap (λ r → pair {x} {y} r (ap snd p)) (s (ap fst p) (ap fst q)) ∙
    ap (pair {x} {y} (ap fst q)) (t (ap snd p) (ap snd q)) ∙ law q
