{-# OPTIONS --safe --without-K #-}

-- Iterate large states while forming classifiers only from small matching rows.
module Construction.Iteration where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Construction.Move using (module At)
open import Construction.Supply using (Operation)
open import HoTT.Sets using (IsSet)
open import Construction.Adequacy using (Adequate)
open import Construction.Vertex using (module Vertex; module Witness; module Initial)
open import Construction.Renewal using (module Renew)

module Iterate (i : Level) where
  record State (σ : Nat → Nat) : Set (lsuc (lsuc i)) where
    constructor state
    open At i σ
    field
      bank : Bank
      system : Raw.System bank
    open Raw.System system using (Θ; A)
    field
      names : (θ : Θ) (m : Nat) → IsSet (A θ m)
      vertices : Witness.Vertices i σ bank system
      adequate : (m : Nat) (x : Bank.L bank m) → Adequate (Raw.Fixed.Pl bank system m x)

  record Stage : Set (lsuc (lsuc i)) where
    constructor stage
    field
      σ : Nat → Nat
      classifier : Set (lsuc i)
      at : classifier → State σ

    matching : classifier → Set i
    matching x = At.Bank.L (State.bank (at x)) zero

  module Given (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i) (down : FunExt i lzero)
               (vu : FunExt (lsuc i) i) (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
               (supplies : Operation i) where
    module Start (X : Set i) where
      module I = Initial (fst (supplies X)) ext₀ ext down

      start : State suc
      start = state (Vertex.bank i X) I.system I.names-set I.vertices
                    (I.Given.adequate vu (snd (supplies X)))

    module Update (σ : Nat → Nat) (s : State σ)
                  (E : At.Bank.L (State.bank s) zero → Set i) where
      open State s
      open At.Raw.Fixed i σ bank system
      open Construct vu uv adequate
      module R = Renew i σ bank system ext₀ ext down E

      module With (v : Move) where
        open R.Given vertices names (λ θ → fst (supplies (R.S.Y θ))) v
        open Preserve vu vv adequate (λ θ → snd (supplies (R.S.Y θ)))

        assembled : State (λ m → σ (suc m))
        assembled = state b⁺ next names⁺ vertices⁺ adequate⁺

      advance : State (λ m → σ (suc m))
      advance = With.assembled (fst move-contr)

    -- Only the classifier and its small matching family enter the next classifier.
    extend : Stage → Stage
    extend q = stage (λ m → σ (suc m)) (Σ classifier λ x → matching x → Set i)
                     (λ p → Update.advance σ (at (fst p)) (snd p))
      where open Stage q

    run : Nat → Stage
    run zero = stage suc (Set i) Start.start
    run (suc n) = extend (run n)

    F : Nat → Set (lsuc i)
    F n = Stage.classifier (run n)

    M : (n : Nat) → F n → Set i
    M n = Stage.matching (run n)

    extension : (n : Nat) → F (suc n) ≡ (Σ (F n) λ x → M n x → Set i)
    extension n = refl

    drop : (n : Nat) → F (suc n) → F n
    drop n = fst
