{-# OPTIONS --safe --without-K #-}

-- Truncation levels counted from sets, as far as the fillers need them.
module HoTT.Levels where

open import HoTT.Paths hiding (lift)
open import HoTT.Sets using (IsSet; module Closure)
open import HoTT.Fibres using (module Detect)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

private variable i : Level

-- Level 0 consists of sets, level 1 of groupoids, and so on.
Truncated : ℕ → Set i → Set i
Truncated zero A = (x y : A) (p q : x ≡ y) → p ≡ q
Truncated (suc m) A = (x y : A) → Truncated m (x ≡ y)

retract-level : ∀ m {A B : Set i} (f : A → B) (g : B → A) → (∀ x → g (f x) ≡ x) →
                Truncated m B → Truncated m A
retract-level zero f g h s x y = Closure.Retract.set f g h (λ {u} {v} → s u v)
retract-level (suc m) f g h s x y =
  retract-level m (ap f) (Closure.Retract.lift f g h) (Closure.Retract.β f g h) (s (f x) (f y))

set-level : ∀ m {A : Set i} → IsSet A → Truncated m A
set-level zero s x y = s
set-level (suc m) s x y = set-level m (Closure.prop-set s)

sum-level : ∀ m {A : Set i} (P : A → Set i) → Truncated m A → (∀ x → Truncated m (P x)) →
            Truncated m (Σ A P)
sum-level zero P a b x y = Closure.setΣ P (λ {u} {v} → a u v) (λ z {u} {v} → b z u v)
sum-level (suc m) P a b x y =
  retract-level m (λ p → ap fst p , unpack p) (λ t → pack (fst t) (snd t)) section
    (sum-level m _ (a _ _) (λ p → b _ _ _))
  where open Detect P
