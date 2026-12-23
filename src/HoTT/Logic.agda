{-# OPTIONS --without-K #-}

-- Decisions, mere surjections, and induction on pointwise paths.
module HoTT.Logic where

open import HoTT.Coproduct public
open import HoTT.Truncation public
open import HoTT.SetProperties public

private variable i j k : Level

data ⊥ : Set where

absurd : {A : Set i} → ⊥ → A
absurd ()

¬_ : Set i → Set i
¬ A = A → ⊥

Dec : Set i → Set i
Dec A = A ⊎ (¬ A)

Discrete : Set i → Set i
Discrete A = (x y : A) → Dec (x ≡ y)

Surjective : {A : Set i} {B : Set j} → (A → B) → Set (i ⊔ j)
Surjective f = ∀ y → ∥ Fibre f y ∥

hom-ind : {I : Set i} {B : I → Set j} (f : (x : I) → B x)
          (P : (g : (x : I) → B x) → (∀ x → f x ≡ g x) → Set k) →
          P f (λ _ → refl) → ∀ {g} (h : ∀ x → f x ≡ g x) → P g h
hom-ind f P d {g} h = tr (P g) (snd (ext h)) (base (fe h))
  where
  base : ∀ {v} (p : f ≡ v) → P v (happly p)
  base refl = d

-- A weakly constant endomap on each path type implies sethood.
path-set : {A : Set i} (d : {x y : A} → x ≡ y → x ≡ y) →
           (∀ {x y} (p q : x ≡ y) → d p ≡ d q) → IsSet A
path-set {A = A} d h {x} p q = inv (law p) ∙ ap (λ r → inv (d (refl {x = x})) ∙ r) (h p q) ∙ law q
  where
  law : ∀ {y} (r : x ≡ y) → inv (d (refl {x = x})) ∙ d r ≡ r
  law refl = cancel (d refl)

injective-set : {A : Set i} {B : Set j} (f : A → B) → IsSet B →
                (∀ x y → f x ≡ f y → x ≡ y) → IsSet A
injective-set f s h = path-set (λ {x} {y} p → h x y (ap f p))
  (λ {x} {y} p q → ap (h x y) (s (ap f p) (ap f q)))

neg-prop : {A : Set i} → IsProp (¬ A)
neg-prop f g = fe λ x → absurd (f x)

dec-prop : {A : Set i} → IsProp A → IsProp (Dec A)
dec-prop s (inl x) (inl y) = ap inl (s x y)
dec-prop s (inl x) (inr g) = absurd (g x)
dec-prop s (inr f) (inl y) = absurd (f y)
dec-prop s (inr f) (inr g) = ap inr (neg-prop f g)

DecideSets : (i : Level) → Set (lsuc i)
DecideSets i = (A : Set i) → IsSet A → Discrete A

record One (i : Level) : Set i where
  constructor ⋆

one-set : IsSet (One i)
one-set = Closure.prop-set (λ x y → refl)
