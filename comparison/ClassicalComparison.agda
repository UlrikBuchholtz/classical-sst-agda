{-# OPTIONS --without-K --two-level #-}

-- Specialize to Main and expose the maps as equivalences with contractible
-- fibres. Extension still uses the inverse of the displayed boundary map.
module ClassicalComparison where

open import Main using (Level; ACtype; ACset; Covers; combine; module FromChoice;
                        ext; _≃_; fst; _,_; _≡_)
open import HoTT.Equivalence using (equiv; asIso; back)
open import Target using (height)
open import Comparison using (module Assemble)
open import 2LTT_C.Semisimplicial.Fibrancy using (ℕᵉ; succᵉ; SST; trunc)
import 2LTT_C.Types.Sigma as Ref

module Classical (i : Level) (ac : ACtype i) where
  module Inner = FromChoice i ac
  module Spec = Target.Target i ext ext ext ext ext ext Inner.operation
  module Proof = Assemble i ext ext ext ext ext ext ext Inner.operation

  comparison : Spec.Comparison
  comparison = Proof.comparison

  classifier : (k : ℕᵉ) → Inner.F (height k) ≃ SST i (succᵉ k)
  classifier k = equiv (Spec.Comparison.e comparison k)

  boundary : (k : ℕᵉ) (x : Inner.F (height k)) →
             Inner.M (height k) x ≃ Spec.B k (fst (classifier k) x)
  boundary k x = equiv (Spec.Comparison.matching comparison k x)

  extend : (k : ℕᵉ) (x : Inner.F (height k)) (D : Inner.M (height k) x → Set i) →
           fst (classifier (succᵉ k)) (x , D) ≡
           (fst (classifier k) x Ref., (λ b → D (back (asIso (boundary k x)) b)))
  extend = Spec.Comparison.extend comparison

  drop-square : (k : ℕᵉ) (z : Inner.F (height (succᵉ k))) →
    trunc i (succᵉ k) (fst (classifier (succᵉ k)) z) ≡
    fst (classifier k) (Inner.drop (height k) z)
  drop-square = Spec.Comparison.drop-square comparison

module ViaCovers (i : Level) (ac : ACset i) (sc : Covers i) =
  Classical i (combine ac sc)
