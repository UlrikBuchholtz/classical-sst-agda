{-# OPTIONS --without-K --two-level #-}

-- Retain all the state data when returning from a strict move to the centre.
module Strict.Placed where

open import Agda.Primitive using (Level; lzero; lsuc; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (fst; snd; _≡_; refl; FunExt; _∙_; inv)
open import Faces.Columns using (Tag)
open import Construction.Adequacy using (Adequate)
open import Construction.Move using (module At)
open import HoTT.Sets using (IsSet)
open import HoTT.Equivalence using (Fibre)
open import Construction.Vertex using (module Witness)
open import Construction.Supply using (Supply; Operation)
open import Construction.Iteration using (module Iterate)
open import Strict.Replacement using (module Using)
open import Strict.Update using (Strict)
open import Strict.Lift using (module Lift)
open import 2LTT_C.Primitive using (c)
open import 2LTT_C.Exotypes.Exo_Equality using (_=ᵉ_)

record Presentation (i : Level) (σ : Nat → Nat) : SSet (lsuc (lsuc i)) where
  open Iterate i using (State; state)
  field
    b : At.Bank i σ
    raw : Strict σ b
    Θ : Set (lsuc i)
    banks : Θ → At.Bank i σ
    named : (θ : Θ) → Strict σ (banks θ)
    α : (θ : Θ) {m : Nat} → At.Bank.L (banks θ) m → At.Bank.L b m
    comm : (θ : Θ) {d m : Nat} (s : Tag (σ d) (σ m)) (a : At.Bank.L (banks θ) m) →
           c (α θ (At.Bank.F (banks θ) {d} {m} s a)) =ᵉ c (At.Bank.F b {d} {m} s (α θ a))

  module Aux = Lift i σ b raw Θ banks named α comm
  -- Whole.n is independent of the family supplied to Lift.
  module Base = Aux.Whole (λ _ → At.Bank.L b zero)
  field
    sets : (θ : Θ) (m : Nat) → IsSet (At.Bank.L (banks θ) m)
    vertices : Witness.Vertices i σ b Base.n
    adequate : (m : Nat) (x : At.Bank.L b m) → Adequate (At.Raw.Fixed.Pl i σ b Base.n m x)

  placed : State σ
  placed = state b Base.n sets vertices adequate

module Renew (i : Level) (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
             (down : FunExt i lzero) (uu : FunExt i i) (vu : FunExt (lsuc i) i)
             (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
             (supplies : Operation i) (σ : Nat → Nat) (p : Presentation i σ)
             (E : At.Bank.L (Presentation.b p) zero → Set i) where
  open Presentation p
  module Run = Iterate.Given i ext₀ ext down vu uv vv supplies
  module C = Using i ext₀ ext down uu vu uv vv supplies
  module U = Run.Update σ placed E
  open Aux.Whole E using (move; module Actual)
  module R = U.R.Given vertices sets (λ θ → fst (supplies (U.R.S.Y θ))) move
  module T = C.AtStep.To σ placed E move

  -- Use the actual projection fibres and dependent labels from Construction.Step.
  module AtPair (θ : Θ) (w : Supply.Θ (fst (supplies (U.R.S.Y θ)))) where
    open R.Q.AtChoice θ w using (g; ε)
    module F = Aux.For E θ (Fibre g) ε
    module A = Actual θ (Fibre g) ε

  module S = Iterate.State (U.With.assembled move)
  module V = Witness.Vertices S.vertices
  module Z = At.Raw.System S.system

  next : Presentation i (λ m → σ (suc m))
  next .Presentation.b = S.bank
  next .Presentation.raw = Aux.raw⁺ E
  next .Presentation.Θ = Z.Θ
  next .Presentation.banks z = AtPair.F.names⁺ (fst z) (snd z)
  next .Presentation.named z = AtPair.F.named⁺ (fst z) (snd z)
  next .Presentation.α = Z.α
  next .Presentation.comm z = AtPair.F.comm⁺ (fst z) (snd z) ext
  next .Presentation.sets = S.names
  next .Presentation.vertices .Witness.Vertices.V = V.V
  next .Presentation.vertices .Witness.Vertices.setV = V.setV
  next .Presentation.vertices .Witness.Vertices.list = V.list
  next .Presentation.vertices .Witness.Vertices.via = V.via
  next .Presentation.adequate = S.adequate

  module N = At.Raw.System (Presentation.Base.n next)

  r : T.Comparison
  r = λ z d m → N.ρ z {d} {m}

  k : T.Composition
  k = λ z n d m → N.c z {n} {d} {m}

  t : T.Tetrahedron k
  t = λ z n j d m → N.tet z {n} {j} {d} {m}

  ρ-path : T.agrees r
  ρ-path = λ z d m → AtPair.A.ρ⁺-agrees (fst z) (snd z) ext {d} {m}

  retained : T.replace r k t ≡ Presentation.placed next
  retained = refl

  opaque
    compare : Presentation.placed next ≡ U.advance
    compare = inv retained ∙ inv (T.Result.compare-advance r k t ρ-path)
