{-# OPTIONS --safe --without-K #-}

-- Closure of sets under retracts, dependent sums and sections.
module HoTT.Sets where

open import HoTT.Paths hiding (lift)
open import HoTT.Sections using (module Sections)
open import HoTT.Fibres using (module Detect)

private
  variable
    i j : Level

IsSet : Set i → Set i
IsSet A = {x y : A} (p q : x ≡ y) → p ≡ q

private
  based : {A : Set i} {x y : A} (k : (z : A) → x ≡ z) (p : x ≡ y) →
          inv (k x) ∙ k y ≡ p
  based {x = x} k refl = cancel (k x)

module Closure where
  prop-set : {A : Set i} → ((x y : A) → x ≡ y) → IsSet A
  prop-set h {x} p q = inv (based (h x) p) ∙ based (h x) q

  module Retract {i j : Level} {A : Set i} {B : Set j} (f : A → B) (g : B → A)
                 (h : (x : A) → g (f x) ≡ x) where
    lift : {x y : A} → f x ≡ f y → x ≡ y
    lift {x} {y} r = inv (h x) ∙ (ap g r ∙ h y)

    β : {x y : A} (p : x ≡ y) → lift (ap f p) ≡ p
    β {x} refl = cancel (h x)

    set : IsSet B → IsSet A
    set s p q = inv (β p) ∙ ap lift (s (ap f p) (ap f q)) ∙ β q

  private
    module _ {A : Set i} (P : A → Set i) (fibres : (x : A) → IsSet (P x)) where
      open Detect P
      compare : {x y : A} {u : P x} {v : P y} (p q : x ≡ y)
                (r : tr P p u ≡ v) (s : tr P q u ≡ v) →
                p ≡ q → pack p r ≡ pack q s
      compare {y = y} p ._ r s refl = ap (pack p) (fibres y r s)

  setΣ : {A : Set i} (P : A → Set i) →
         IsSet A → ((x : A) → IsSet (P x)) → IsSet (Σ A P)
  setΣ P base fibres p q = inv (section p) ∙
    compare P fibres (ap fst p) (ap fst q) (unpack p) (unpack q) (base _ _) ∙ section q
    where open Detect P

  setΠ : {I : Set j} (ext : FunExt j i) (D : I → Set i) →
         ((t : I) → IsSet (D t)) → IsSet ((t : I) → D t)
  setΠ ext D sets p q = Sections.reflect ext p q (λ t → sets t (happly p t) (happly q t))
