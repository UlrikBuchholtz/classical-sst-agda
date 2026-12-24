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

discrete-prop : {A : Set i} → IsSet A → IsProp (Discrete A)
discrete-prop s f g = fe λ x → fe λ y → dec-prop s (f x y) (g x y)

-- Hedberg: decide a path to normalize it.
discrete-set : {A : Set i} → Discrete A → IsSet A
discrete-set {A = A} d = path-set (λ {x} {y} p → norm (d x y) p) (λ {x} {y} p q → same (d x y) p q)
  where
  norm : {x y : A} → Dec (x ≡ y) → x ≡ y → x ≡ y
  norm (inl q) p = q
  norm (inr n) p = absurd (n p)

  same : {x y : A} (u : Dec (x ≡ y)) (p q : x ≡ y) → norm u p ≡ norm u q
  same (inl r) p q = refl
  same (inr n) p q = absurd (n p)

discrete-pair : {A : Set i} {B : Set j} → Discrete A → Discrete B → Discrete (Σ A λ _ → B)
discrete-pair d e (a , b) (x , y) with d a x | e b y
... | inl refl | inl refl = inl refl
... | inl p | inr n = inr λ q → n (ap snd q)
... | inr n | _ = inr λ q → n (ap fst q)

DecideSets : (i : Level) → Set (lsuc i)
DecideSets i = (A : Set i) → IsSet A → Discrete A

record One (i : Level) : Set i where
  constructor ⋆

one-set : IsSet (One i)
one-set = Closure.prop-set (λ x y → refl)
