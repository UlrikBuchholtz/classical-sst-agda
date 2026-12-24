{-# OPTIONS --without-K #-}

-- Semi-simplicial types from choice, as a special case of the axiom.
--
--   FromChoice  assumes choice for type-valued families over sets;
--   FromCovers  assumes choice for sets together with mere set covers.
module Classical where

open import Main public
open import Classical.Choice public using (ACtype; ACset; Covers; combine)
open import Classical.SetCovers using (choice)

module FromChoice (i : Level) (ac : ACtype i) = FromAxiom i (choice i ac)

module FromCovers (i : Level) (ac : ACset i) (sc : Covers i) =
  FromChoice i (combine ac sc)
