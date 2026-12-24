{-# OPTIONS --safe --without-K #-}

-- One parameter must accommodate the entire finite list of labels.
module Construction.Supply where

open import HoTT.Paths hiding (lift; cancel)
open import HoTT.Sections using (path-iso)
open import HoTT.Sets using (IsSet)
open import HoTT.Equivalence using (Iso; alongΣ)
open import Faces.Finite public using (Fin; Finite; _↪_; Injective)
open import Construction.Adequacy using (AdequateAt)

-- Every name has a tag. Different entries of a list must have names with
-- different tags, which is stronger than having different names.
record Supply {i : Level} (X : Set i) : Set (lsuc (lsuc i)) where
  field
    Θ : Set (lsuc i)
    N : Θ → Set i
    sets : (θ : Θ) → IsSet (N θ)
    h : (θ : Θ) → N θ → X
    K : Θ → Set i
    τ : (θ : Θ) → N θ → K θ

module AtSupply {i : Level} {X : Set i} (S : Supply X) where
  open Supply S

  Distinct : (J : Set) (θ : Θ) → (J → N θ) → Set i
  Distinct J θ a = Injective {J = J} (λ t → τ θ (a t))

  Placed : (J : Set) → (J → X) → Set (lsuc i)
  Placed J x = Σ Θ λ θ → Σ (Σ (J → N θ) (Distinct J θ)) λ a → (t : J) → h θ (fst a t) ≡ x t

  -- An enumeration is an input; its length may be zero.
  Enough : Set (lsuc i)
  Enough = (J : Set) → Finite J → (x : J → X) → AdequateAt i (Placed J x)

  -- Retain the whole function path of a placement in the move.
  Pinned : (J : Set) → (J → X) → Set (lsuc i)
  Pinned J x = Σ Θ λ θ → Σ (Σ (J → N θ) (Distinct J θ)) λ a → (λ t → h θ (fst a t)) ≡ x

  pins : FunExt lzero i → (J : Set) (x : J → X) → Iso (Pinned J x) (Placed J x)
  pins ext J x = alongΣ λ θ → alongΣ λ a → path-iso ext

-- The fillers of the simplices range over El : U → Set i. The construction
-- names only the fillers themselves and their sums over sets.
record Fillers (i : Level) : Set (lsuc (lsuc i)) where
  field
    U : Set (lsuc i)
    El : U → Set i
    Named : Set i → Set i
    filler : (X : U) → Named (El X)
    sums : {A : Set i} → IsSet A → (E : A → U) → Named (Σ A λ a → El (E a))

-- This is structure, separate from any proof that an axiom supplies it.
Operation : {i : Level} → Fillers i → Set (lsuc (lsuc i))
Operation {i} C = (X : Set i) → Fillers.Named C X → Σ (Supply X) AtSupply.Enough
