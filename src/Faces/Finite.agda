{-# OPTIONS --safe --without-K #-}

-- An enumeration includes its length, which may be zero.
module Faces.Finite where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Equivalence using (Iso)

data Fin : Nat → Set where
  first : {n : Nat} → Fin (suc n)
  next : {n : Nat} → Fin n → Fin (suc n)

Finite : Set → Set
Finite T = Σ Nat λ n → Iso (Fin n) T

private
  variable
    i : Level
    J : Set

Injective : {A : Set i} → (J → A) → Set i
Injective {J = J} a = (r s : J) → a r ≡ a s → r ≡ s

infix 3 _↪_
_↪_ : Set → Set i → Set i
J ↪ A = Σ (J → A) Injective
