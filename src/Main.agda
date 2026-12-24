{-# OPTIONS --without-K #-}

-- Semi-simplicial types from acyclic set covers, at one fixed level.
--
--   FromAxiom           fillers in all small types, from the axiom;
--   FromTruncatedAxiom  fillers in m-truncated types for a variable m,
--                       from the axiom for m-truncated types only.
--
-- Both are instances of the same safe tower, including its conversion rules.
-- The axiom is stated in the module Axiom. It is data, not a proposition.
module Main where

open import Construction public using (Level; lsuc; ℕ; zero; suc; Σ; _,_; fst; snd;
                                       _≡_; refl; Fillers; Operation)
open import Construction using (module Tower)
open import Construction.Fillers public using (everything; truncated)
open import HoTT.Extensionality public using (ext; _≃_)
open import HoTT.Levels public using (Truncated)
open import Axiom public using (AcyclicSetCover; AcyclicSetCovers; TruncatedSetCovers)
open import Supply.FromAxiom using (named)
import Examples.LowDimensions as Low

module Sequence (i : Level) (C : Fillers i) (operation : Operation C) where
  open Tower i ext ext ext ext ext ext C operation public

  SST : Set (lsuc i)
  SST = Σ ((n : ℕ) → F n) λ X → (n : ℕ) → drop n (X (suc n)) ≡ X n

  module Boundaries = Low.Boundaries i ext ext ext ext ext ext C operation

module FromAxiom (i : Level) (one : AcyclicSetCovers i) where
  operation : Operation (everything i)
  operation Y _ = named (one Y)

  open Sequence i (everything i) operation public

module FromTruncatedAxiom (i : Level) (m : ℕ) (one : TruncatedSetCovers i m) where
  operation : Operation (truncated i m)
  operation Y t = named (one Y t)

  open Sequence i (truncated i m) operation public
