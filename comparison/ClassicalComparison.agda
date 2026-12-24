{-# OPTIONS --without-K --two-level #-}

-- The comparison for the towers obtained from the two forms of choice.
module ClassicalComparison where

open import Classical using (Level; ACtype; ACset; Covers; combine)
open import Classical.SetCovers using (choice)
open import AxiomComparison using (module Compared)

module FromChoice (i : Level) (ac : ACtype i) = Compared i (choice i ac)

module FromCovers (i : Level) (ac : ACset i) (sc : Covers i) =
  FromChoice i (combine ac sc)
