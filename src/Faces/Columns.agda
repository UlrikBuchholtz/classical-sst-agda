{-# OPTIONS --safe --without-K #-}

-- Face masks compose strictly, including their preservation of tests.
module Faces.Columns where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; false; true)

infixr 5 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

-- Shape n has n+1 vertices. No empty product or unit eta.
Bits : Nat → Set
Bits zero = Bool
Bits (suc n) = Bool × Bits n

Column : Set
Column = Nat → Bool

Test : Set
Test = Bool → Column → Column → Bool

Row : (n : Nat) → Test → Column → (Nat → Bits n) → Set
Row zero R c x = R false c x ≡ true
Row (suc n) R c x = (R false c (λ a → fst (x a)) ≡ true) × Row n R c (λ a → snd (x a))

Checks : (n : Nat) → Test → (Nat → Bits n) → Set
Checks zero R x = R true x x ≡ true
Checks (suc n) R x =
  (R true (λ a → fst (x a)) (λ a → fst (x a)) ≡ true) ×
  Row n R (λ a → fst (x a)) (λ a → snd (x a)) ×
  Checks n R (λ a → snd (x a))

record Tag (p t : Nat) : Set where
  constructor tag
  field
    bits : Bits t → Bits p
    tests : (R : Test) (x : Nat → Bits t) →
            Checks t R x → Checks p R (λ a → bits (x a))

open Tag

private
  variable
    p q r t : Nat

id : Tag p p
id = tag (λ v → v) (λ R x h → h)

infixr 10 _∘_
_∘_ : Tag q t → Tag p q → Tag p t
f ∘ g = tag (λ v → bits g (bits f v))
            (λ R x h → tests g R (λ a → bits f (x a)) (tests f R x h))

assoc : (f : Tag r t) (g : Tag q r) (h : Tag p q) → (f ∘ g) ∘ h ≡ f ∘ (g ∘ h)
assoc f g h = refl

left : (f : Tag p t) → id ∘ f ≡ f
left f = refl

right : (f : Tag p t) → f ∘ id ≡ f
right f = refl
