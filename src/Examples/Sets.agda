{-# OPTIONS --without-K #-}

-- Semi-simplicial sets need no axiom, since a set names itself.
module Examples.Sets where

open import Main
open import Axiom using (for-sets)

module SemiSimplicialSets (i : Level) = FromTruncatedAxiom i zero (for-sets i)
