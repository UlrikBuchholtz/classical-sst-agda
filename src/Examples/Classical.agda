{-# OPTIONS --without-K #-}

-- Check conversion through the public classical interface, including
-- variable height and the second entry point.
module Examples.Classical where

open import Main

module Laws (i : Level) (ac : ACtype i) where
  open FromChoice i ac

  vertices : F zero ≡ Set i
  vertices = refl

  extend : (n : ℕ) → F (suc n) ≡ (Σ (F n) λ x → M n x → Set i)
  extend n = refl

  forget : (n : ℕ) → drop n ≡ fst
  forget n = refl

  compatible : SST ≡ (Σ ((n : ℕ) → F n) λ X → (n : ℕ) → fst (X (suc n)) ≡ X n)
  compatible = refl

module ViaCovers (i : Level) (ac : ACset i) (sc : Covers i) where
  module A = FromChoice i (combine ac sc)
  module B = FromCovers i ac sc

  same-operation : B.operation ≡ A.operation
  same-operation = refl

  same-type : B.SST ≡ A.SST
  same-type = refl
