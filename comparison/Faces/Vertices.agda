{-# OPTIONS --without-K --two-level #-}

-- Start the row induction at the actual vertex bank of the tower.
module Faces.Vertices where

open import Agda.Primitive using (Level; lzero; lsuc)
open import Agda.Builtin.Nat using (suc)
open import HoTT.Paths using (Σ; _,_; snd; refl; FunExt)
open import HoTT.Equivalence using (Iso; iso; _then_)
open import Construction.Move using (module At)
open import Construction.Vertex using (module Vertex)
open import Construction.Fillers using (Operation; everything)
open import Strict.Iteration using (module Outer)
open import Strict.Update using (Strict)
open import Strict.Placed using (module Presentation)
open import Faces.Shifted using (module Compare; module Step; module Iterated)
open import 2LTT_C.Semisimplicial.Fibrancy using
  (zeroᵉ; succᵉ; SSTᵉ; starᵉ; _,ᵉ_; reflᵉ)
open import 2LTT_C.Types.Unit using (⊤; star)

-- The empty diagram reads the unit at every size. Its update by a
-- constant family has one extra unit coordinate before the vertex labels.
module Initial {i : Level} (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
               (X : Set i) where
  blank : At.Bank i (λ m → m)
  blank = record { L = λ _ → ⊤ ; F = λ _ _ → star }

  diagram : SSTᵉ i (succᵉ zeroᵉ)
  diagram = starᵉ ,ᵉ (λ _ → X)

  insert : {Y : Set i} → Iso Y (Σ (⊤ {i}) (λ _ → Y))
  insert = iso (λ y → star , y) snd (λ _ → refl) (λ _ → refl)

  empty : Compare.Rows zeroᵉ starᵉ (λ m → m) blank
  empty .Compare.Rows.row = λ _ _ _ → iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  empty .Compare.Rows.square = λ _ _ _ _ _ _ _ _ → reflᵉ

  constant : Strict (λ m → m) blank
  constant = λ _ _ _ _ _ _ → reflᵉ

  module First = Step ext₀ ext zeroᵉ starᵉ (λ m → m) blank constant (λ _ → X) reflᵉ empty

  vertices : Compare.Rows (succᵉ zeroᵉ) diagram suc (Vertex.bank i X)
  vertices .Compare.Rows.row m v q = insert then Compare.Rows.row First.next m v q
  -- Inserting star commutes by conversion with restriction by the cast tag.
  vertices .Compare.Rows.square m j v w q r f x =
    Compare.Rows.square First.next m j v w q r f (star , x)

-- Check against the exact bank in the input to Iterated.Advance at zero.
module Start (i : Level) (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
             (down : FunExt i lzero) (uu : FunExt i i) (vu : FunExt (lsuc i) i)
             (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
             (supplies : Operation (everything i)) where
  open Outer i ext₀ ext down uu vu uv vv supplies
  open Iterated i ext₀ ext down uu vu uv vv supplies using (sizes)

  seed-rows : (X : Set i) → Compare.Rows (succᵉ zeroᵉ) (Initial.diagram ext₀ ext X)
                (sizes zeroᵉ) (Presentation.b (Compared.aux (iterate zeroᵉ X)))
  seed-rows = Initial.vertices ext₀ ext
