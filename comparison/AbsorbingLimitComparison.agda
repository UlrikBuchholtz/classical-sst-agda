{-# OPTIONS --without-K --two-level #-}

-- The comparison of limits for the tower obtained from absorbing covers.
module AbsorbingLimitComparison where

open import Absorbing using (Level; AAC; least)
open import Agda.Primitive using (lsuc)
open import Bounded using (Closed)
open import HoTT.Extensionality using (ext; _≃_)
open import HoTT.Paths using (fst; _≡_)
open import HoTT.Equivalence using (equiv)
open import Target using (height)
open import AbsorbingComparison using (module FromAAC)
open import Limit using (module FromFinite)
open import 2LTT_C.Semisimplicial.Untruncated using (SST-holim; proj-holim)
open import 2LTT_C.Cofibration.isCofibrant using (isCofibrant)
open import 2LTT_C.Exotypes.Naturals using (ℕᵉ; succᵉ)

module _ (i : Level) (a : AAC i) (cof : isCofibrant ℕᵉ (lsuc i)) where
  open FromAAC i a using (module Inner; comparison; classifier)
  private
    module L = FromFinite i (Closed.names (least i)) ext Inner.operation cof

  limit : Inner.SST ≃ SST-holim i cof
  limit = equiv (L.limit comparison)

  projection : (k : ℕᵉ) (X : Inner.SST) →
               proj-holim i cof (succᵉ k) (fst limit X) ≡ fst (classifier k) (fst X (height k))
  projection = L.projection comparison
