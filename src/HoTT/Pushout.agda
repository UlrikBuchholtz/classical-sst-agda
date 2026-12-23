{-# OPTIONS --without-K #-}

-- Pushouts specified by dependent restriction. Its inverse has propositional
-- computation on the entire cocone, including the paths over the glue.
module HoTT.Pushout where

open import HoTT.Extensionality public

module Span {a b c : Level} {A : Set a} {B : Set b} {C : Set c}
            (l : C → A) (r : C → B) where
  postulate
    PO : Set (a ⊔ b ⊔ c)
    inl : A → PO
    inr : B → PO
    glue : (z : C) → inl (l z) ≡ inr (r z)

  module Dep {d : Level} (P : PO → Set d) where
    Cone : Set (a ⊔ b ⊔ c ⊔ d)
    Cone = Σ ((y : B) → P (inr y)) λ v →
           Σ ((x : A) → P (inl x)) λ u →
           (z : C) → tr P (glue z) (u (l z)) ≡ v (r z)

    restrict : ((x : PO) → P x) → Cone
    restrict s = (λ y → s (inr y)) , (λ x → s (inl x)) , λ z → apd s (glue z)

    postulate
      universal : isEquiv restrict

    up : Iso ((x : PO) → P x) Cone
    up = asIso (restrict , universal)

private
  variable
    a b : Level
    A : Set a
    B : Set b

constant-over : {x y : A} (p : x ≡ y) (u v : B) →
                Iso (tr (λ _ → B) p u ≡ v) (u ≡ v)
constant-over refl u v = iso (λ q → q) (λ q → q) (λ _ → refl) (λ _ → refl)

constant-ap : (f : A → B) {x y : A} (p : x ≡ y) →
              to (constant-over p (f x) (f y)) (apd f p) ≡ ap f p
constant-ap f refl = refl
