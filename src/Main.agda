{-# OPTIONS --without-K #-}

-- Classical semi-simplicial types at one fixed level. Both entry
-- points use the same safe tower, including its conversion rules.
module Main where

open import Construction public using (Level; lsuc; ℕ; zero; suc; Σ; _,_; fst; snd;
                                       _≡_; refl; Operation)
open import Construction using (module Tower)
open import HoTT.Extensionality public using (ext; _≃_)
open import Classical.Choice public using (ACtype; ACset; Covers; Classical; hypotheses; combine)
import Classical.ChoiceSupply as Choice
import Examples.LowDimensions as Low

module FromChoice (i : Level) (ac : ACtype i) where
  open Choice.FromChoice i ac public using (operation)
  open Tower i ext ext ext ext ext ext operation public

  SST : Set (lsuc i)
  SST = Σ ((n : ℕ) → F n) λ X → (n : ℕ) → drop n (X (suc n)) ≡ X n

  module Boundaries = Low.Boundaries i ext ext ext ext ext ext operation

module FromCovers (i : Level) (ac : ACset i) (sc : Covers i) =
  FromChoice i (combine ac sc)
