{-# OPTIONS --without-K #-}

-- These equations pin down the forward maps of the
-- universal properties and the computational behaviour of the inverse.
module Foundations where

open import HoTT.Pullback
open import HoTT.Invariance
open import HoTT.Acyclic
import Supply.Adequacy

module _ {i j : Level} {A : Set i} {B : Set j} (e : Iso A B) where
  chosen-inverse : back (asIso (equiv e)) ≡ back e
  chosen-inverse = refl

  chosen-section : right (asIso (equiv e)) ≡ right e
  chosen-section = refl

module _ {i j : Level} (D : Sequence i) (P : Seq.Colim D → Set j) where
  open Seq D
  module T = Total D P

  dependent-restriction : (s : (z : Colim) → P z) →
    to (dependent P) s ≡ ((λ n x → s (ι n x)) , λ n x → apd s (glue n x))
  dependent-restriction s = refl

  -- The whole cocone, including the lifted paths, computes propositionally.
  total-computation : Seq.restrict T.diagram (fst T.flatten) ≡ T.cone
  total-computation = Seq.β T.diagram T.cone
