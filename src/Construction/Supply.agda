{-# OPTIONS --safe --without-K #-}

-- One parameter must accommodate the entire finite list of labels.
module Construction.Supply where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (zero)
open import HoTT.Sections using (path-iso)
open import HoTT.Sets using (IsSet)
open import HoTT.Equivalence using (Iso; iso; alongΣ)
open import Faces.Finite public using (Fin; Finite; _↪_; Injective)
open import Construction.Adequacy using (AdequateAt; module Retract)

record Supply {i : Level} (X : Set i) : Set (lsuc (lsuc i)) where
  field
    Θ : Set (lsuc i)
    N : Θ → Set i
    sets : (θ : Θ) → IsSet (N θ)
    h : (θ : Θ) → N θ → X

module AtSupply {i : Level} {X : Set i} (S : Supply X) where
  open Supply S

  Placed : (J : Set) → (J → X) → Set (lsuc i)
  Placed J x = Σ Θ λ θ → Σ (J ↪ N θ) λ a → (t : J) → h θ (fst a t) ≡ x t

  -- An enumeration is an input; its length may be zero.
  Enough : Set (lsuc i)
  Enough = (J : Set) → Finite J → (x : J → X) → AdequateAt i (Placed J x)

  -- Retain the whole function path of a placement in the move.
  Pinned : (J : Set) → (J → X) → Set (lsuc i)
  Pinned J x = Σ Θ λ θ → Σ (J ↪ N θ) λ a → (λ t → h θ (fst a t)) ≡ x

  pins : FunExt lzero i → (J : Set) (x : J → X) → Iso (Pinned J x) (Placed J x)
  pins ext J x = alongΣ λ θ → alongΣ λ a → path-iso ext

  -- At the empty list the parameter is a retract of the total.
  parameters : FunExt (lsuc i) i → Enough → AdequateAt i Θ
  parameters vu enough =
    Retract.adequate vu fst (λ θ → θ , ((λ ()) , (λ ())) , (λ ())) (λ θ → refl)
      (enough (Fin zero) (zero , iso (λ z → z) (λ z → z) (λ z → refl) (λ z → refl)) (λ ()))

-- This is structure, separate from any proof that choice supplies it.
Operation : (i : Level) → Set (lsuc (lsuc i))
Operation i = (X : Set i) → Σ (Supply X) AtSupply.Enough
