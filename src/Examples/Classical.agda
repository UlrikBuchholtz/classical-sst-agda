{-# OPTIONS --without-K #-}

-- The equations also hold by conversion for the towers obtained from choice.
module Examples.Classical where

open import Classical

module Laws (i : Level) (ac : ACtype i) where
  open FromChoice i ac

  vertices : F zero ≡ Set i
  vertices = refl

  extend : (n : ℕ) → F (suc n) ≡ (Σ (F n) λ X → M n X → Set i)
  extend n = refl

module ViaCovers (i : Level) (ac : ACset i) (sc : Covers i) where
  module A = FromChoice i (combine ac sc)
  module B = FromCovers i ac sc

  same-type : B.SST ≡ A.SST
  same-type = refl
