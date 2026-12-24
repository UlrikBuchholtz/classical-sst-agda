{-# OPTIONS --without-K #-}

-- Check conversion through the public interface, including variable height
-- and variable truncation level.
module Examples.Laws where

open import Main

module All (i : Level) (one : AcyclicSetCovers i) where
  open FromAxiom i one

  vertices : F zero ≡ Set i
  vertices = refl

  extend : (n : ℕ) → F (suc n) ≡ (Σ (F n) λ X → M n X → Set i)
  extend n = refl

  forget : (n : ℕ) → drop n ≡ fst
  forget n = refl

  compatible : SST ≡ (Σ ((n : ℕ) → F n) λ X → (n : ℕ) → fst (X (suc n)) ≡ X n)
  compatible = refl

module Levels (i : Level) (m : ℕ) (one : TruncatedSetCovers i m) where
  open FromTruncatedAxiom i m one

  -- The m-truncated types.
  U = Σ (Set i) (Truncated m)

  vertices : F zero ≡ U
  vertices = refl

  extend : (n : ℕ) → F (suc n) ≡ (Σ (F n) λ X → M n X → U)
  extend n = refl

  forget : (n : ℕ) → drop n ≡ fst
  forget n = refl
