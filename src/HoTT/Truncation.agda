{-# OPTIONS --without-K #-}

-- Propositional truncation. Computation into propositions follows from
-- proof irrelevance. In particular, we can descend orbit contractions.
module HoTT.Truncation where

open import HoTT.Extensionality public
open import HoTT.Sets using (module Closure)

private variable i j : Level

IsProp : Set i → Set i
IsProp A = (x y : A) → x ≡ y

postulate
  ∥_∥ : Set i → Set i
  ∣_∣ : {A : Set i} → A → ∥ A ∥
  squash : {A : Set i} → IsProp ∥ A ∥
  descend : {A : Set i} {B : Set j} → IsProp B → (A → B) → ∥ A ∥ → B

contr-prop : {A : Set i} → IsProp (isContr A)
contr-prop = λ c d → Σ-path (snd c (fst d)) (fe λ x → Closure.prop-set (contr-path c) _ _)

map : {A : Set i} {B : Set j} → (A → B) → ∥ A ∥ → ∥ B ∥
map f = descend squash (λ x → ∣ f x ∣)

map₂ : ∀ {k} {A : Set i} {B : Set j} {C : Set k} →
       (A → B → C) → ∥ A ∥ → ∥ B ∥ → ∥ C ∥
map₂ f u v = descend squash (λ x → map (f x) v) u

subtype : {A : Set i} {P : A → Set j} → (∀ x → IsProp (P x)) →
          {u v : Σ A P} → fst u ≡ fst v → u ≡ v
subtype prop p = Σ-path p (prop _ _ _)
