{-# OPTIONS --without-K --two-level #-}

-- Retain all the state data when returning from a strict move to the centre.
module Strict.Placed where

open import Agda.Primitive using (Level; lzero; lsuc; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (_,_; fst; snd; _≡_; refl; FunExt; _∙_; inv)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Adequacy using (Adequate)
open import Construction.Move using (module At)
open import HoTT.Sets using (IsSet)
open import HoTT.Equivalence using (Fibre)
open import Construction.Supply using (Supply)
open import Construction.Fillers using (Operation; everything)
open import Construction.Iteration using (module Iterate)
open import Strict.Replacement using (module Using)
open import Strict.Update using (Strict)
open import Strict.Lift using (module Lift)
open import Strict.Names using (module Kept; turn; along)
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
    adequate : (m : Nat) (x : At.Bank.L b m) → Adequate (At.Raw.Fixed.Pl i σ b Base.n m x)

  placed : State σ
  placed = state b Base.n sets adequate

module Renew (i : Level) (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
             (down : FunExt i lzero) (uu : FunExt i i) (vu : FunExt (lsuc i) i)
             (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
             (supplies : Operation (everything i)) (σ : Nat → Nat) (p : Presentation i σ)
             (E : At.Bank.L (Presentation.b p) zero → Set i) where
  open Presentation p
  module Run = Iterate.Given i ext₀ ext down vu uv vv (everything i) supplies
  module C = Using i ext₀ ext down uu vu uv vv supplies
  module U = Run.Update σ placed E
  open Aux.Whole E using (move; module Actual)
  module R = U.R.Given sets (λ θ → fst (U.fresh θ)) move
  module T = C.AtStep.To σ placed E move

  -- Use the actual projection fibres and dependent labels from Construction.Step.
  module AtPair (θ : Θ) (w : Supply.Θ (fst (U.fresh θ))) where
    open R.Q.AtChoice θ w using (g; ε)
    module F = Aux.For E θ (Fibre g) ε
    module A = Actual θ (Fibre g) ε

  module S = Iterate.State (U.With.assembled move)
  module Z = At.Raw.System S.system

  kept : (z : Z.Θ) → At.Bank i (λ m → σ (suc m))
  kept z = record { L = Z.A z ; F = Z.f z }

  -- The proofs that the tags of the slots differ also restrict strictly.
  module Keep (z : Z.Θ) where
    open AtPair (fst z) (snd z) using (module F)
    open R.Q.AtChoice (fst z) (snd z) using (g)
    module K (k : Nat) = Kept ext₀ ext down (R.tag z {k})

    law : Strict (λ m → σ (suc m)) (kept z)
    law m d k s t (a , u) =
      let e = F.named⁺ m d k s t a
          b = At.Bank.F (banks (fst z)) {suc d} {suc m} s (fst a)
      in K.pair k e _ _ λ n l x y q → along (u n (s ∘ t ∘ l) x y)
        (turn g (Supply.τ (fst (U.fresh (fst z))) (snd z))
          (named (fst z) (suc m) (suc k) zero (s ∘ t) (l ∘ x) (fst a))
          (named (fst z) (suc m) (suc d) zero s (t ∘ l ∘ x) (fst a))
          (named (fst z) (suc d) (suc k) zero t (l ∘ x) b) (snd a (s ∘ t ∘ l ∘ x))
          (named (fst z) (suc m) (suc k) zero (s ∘ t) (l ∘ y) (fst a))
          (named (fst z) (suc m) (suc d) zero s (t ∘ l ∘ y) (fst a))
          (named (fst z) (suc d) (suc k) zero t (l ∘ y) b) (snd a (s ∘ t ∘ l ∘ y))
          (K.at k e (l ∘ x)) (K.at k e (l ∘ y)) q)

  next : Presentation i (λ m → σ (suc m))
  next .Presentation.b = S.bank
  next .Presentation.raw = Aux.raw⁺ E
  next .Presentation.Θ = Z.Θ
  next .Presentation.banks z = kept z
  next .Presentation.named z = Keep.law z
  next .Presentation.α = Z.α
  next .Presentation.comm z s a = AtPair.F.comm⁺ (fst z) (snd z) ext s (fst a)
  next .Presentation.sets = S.names
  next .Presentation.adequate = S.adequate

  module N = At.Raw.System (Presentation.Base.n next)

  r : T.Comparison
  r = λ z d m → N.ρ z {d} {m}

  k : T.Composition
  k = λ z n d m → N.c z {n} {d} {m}

  t : T.Tetrahedron k
  t = λ z n j d m → N.tet z {n} {j} {d} {m}

  ρ-path : T.agrees r
  ρ-path = λ z d m s a → AtPair.A.ρ⁺-agrees (fst z) (snd z) ext {d} {m} s (fst a)

  retained : T.replace r k t ≡ Presentation.placed next
  retained = refl

  opaque
    compare : Presentation.placed next ≡ U.advance
    compare = inv retained ∙ inv (T.Result.compare-advance r k t ρ-path)
