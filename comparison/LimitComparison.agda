{-# OPTIONS --without-K --two-level #-}

-- The comparison of limits for the tower obtained from the axiom.
module LimitComparison where

open import Main using (Level; lsuc; AcyclicSetCovers; ext; _≃_; fst; _≡_)
open import HoTT.Equivalence using (equiv)
open import Construction.Supply using (small)
open import Target using (height)
open import AxiomComparison using (module Compared)
open import Limit using (module FromFinite)
open import 2LTT_C.Semisimplicial.Untruncated using (SST-holim; proj-holim)
open import 2LTT_C.Cofibration.isCofibrant using (isCofibrant)
open import 2LTT_C.Exotypes.Naturals using (ℕᵉ; succᵉ)

module _ (i : Level) (one : AcyclicSetCovers i) (cof : isCofibrant ℕᵉ (lsuc i)) where
  open Compared i one using (module Inner; comparison; classifier)
  private
    module L = FromFinite i (small i ext) ext Inner.operation cof

  limit : Inner.SST ≃ SST-holim i cof
  limit = equiv (L.limit comparison)

  projection : (k : ℕᵉ) (X : Inner.SST) →
               proj-holim i cof (succᵉ k) (fst limit X) ≡ fst (classifier k) (fst X (height k))
  projection = L.projection comparison
