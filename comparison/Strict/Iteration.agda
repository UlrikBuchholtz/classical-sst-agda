{-# OPTIONS --without-K --two-level #-}

-- At every outer height, carry a strict presentation of the entire inner state.
module Strict.Iteration where

open import Agda.Primitive using (Level; lzero; lsuc; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (_,_; _≡_; refl; _∙_; FunExt; tr; inv)
open import Construction.Move using (module At)
open import Construction.Fillers using (Operation; everything)
open import Construction.Iteration using (module Iterate)
open import Strict.Placed using (Presentation; module Renew)
open import Target using (height)
open import 2LTT_C.Exotypes.Exo_Equality using (reflᵉ)
open import 2LTT_C.Exotypes.Naturals using (ℕᵉ; zeroᵉ; succᵉ)

module Outer (i : Level) (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
             (down : FunExt i lzero) (uu : FunExt i i) (vu : FunExt (lsuc i) i)
             (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
             (supplies : Operation (everything i)) where
  open Iterate i using (State; Stage)
  module Run = Iterate.Given i ext₀ ext down vu uv vv (everything i) supplies

  record Compared {σ : Nat → Nat} (s : State σ) : SSet (lsuc (lsuc i)) where
    constructor compared
    field
      aux : Presentation i σ
      agrees : Presentation.placed aux ≡ s

  module Start (X : Set i) where
    open Run.Start X using (start; module I)
    module N = At.Raw.System I.system

    seed : Presentation i suc
    seed = record
      { b = State.bank start
      ; raw = λ _ _ _ _ _ _ → reflᵉ
      ; Θ = N.Θ
      ; banks = λ θ → record { L = N.A θ ; F = N.f θ }
      ; named = λ _ _ _ _ _ _ _ → reflᵉ
      ; α = N.α
      ; comm = λ _ _ _ → reflᵉ
      ; sets = I.names-set
      ; adequate = State.adequate start
      }

    initial : Compared start
    initial = compared seed refl

  Family : {σ : Nat → Nat} → State σ → Set (lsuc i)
  Family s = At.Bank.L (State.bank s) zero → Set i

  -- Only the inner state and the input family vary in this motive.
  -- Abstract the update so checking the reflexive case keeps it folded.
  advance-path : {σ : Nat → Nat}
                 (update : (s : State σ) → Family s → State (λ m → σ (suc m)))
                 {s t : State σ} (p : s ≡ t) (E : Family t) →
                 update s (tr Family (inv p) E) ≡ update t E
  advance-path update refl E = refl

  step : {σ : Nat → Nat} {s : State σ} → Compared s → (E : Family s) →
         Compared (Run.Update.advance σ s E)
  step {σ} (compared a p) E = compared R.next (R.compare ∙ advance-path (Run.Update.advance σ) p E)
    where
      module R = Renew i ext₀ ext down uu vu uv vv supplies σ a (tr Family (inv p) E)

  iterate : (k : ℕᵉ) (x : Run.F (height k)) →
            Compared (Stage.at (Run.run (height k)) x)
  iterate zeroᵉ x = Start.initial x
  iterate (succᵉ k) (x , E) =
    step {Stage.σ (Run.run (height k))} {Stage.at (Run.run (height k)) x}
         (iterate k x) E
