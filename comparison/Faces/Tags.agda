{-# OPTIONS --without-K --two-level #-}

-- Read the last reference vertex as the head column, preserving composition.
module Faces.Tags where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (_,_; fst; snd)
open import Faces.Columns using (Tag; tag; id; _∘_; Test; Column; Bits; Row)
open Tag using (bits; tests)
open import Target using (height)
open import 2LTT_C.Primitive using (c; ic)
open import 2LTT_C.Exotypes.Exo_Equality using (_=ᵉ_; reflᵉ; exo-ap)
open import 2LTT_C.Exotypes.Naturals using (ℕᵉ; zeroᵉ; succᵉ)
open import 2LTT_C.Semisimplicial.Face using (Face; skip; take; _⊙_; idF)

private
  variable
    p q t : Nat
    l m v : ℕᵉ

  -- When take adds a column, restrict its tests against every old one.
  record Selection (p t : Nat) : Set where
    constructor select
    field
      index : Tag p t
      rows : (R : Test) (b : Column) (x : Nat → Bits t) →
             Row t R b x → Row p R b (λ a → bits index (x a))
  open Selection

  -- Read both lists from the library's last vertex towards its first.
  omit : Selection p t → Selection p (suc t)
  omit s = select
    (tag (λ x → bits (index s) (snd x))
         (λ R x h → tests (index s) R (λ a → snd (x a)) (snd (snd h))))
    (λ R b x h → rows s R b (λ a → snd (x a)) (snd h))

  keep : Selection p t → Selection (suc p) (suc t)
  keep s = select
    (tag (λ x → fst x , bits (index s) (snd x))
         (λ R x h → fst h ,
           rows s R (λ a → fst (x a)) (λ a → snd (x a)) (fst (snd h)) ,
           tests (index s) R (λ a → snd (x a)) (snd (snd h))))
    (λ R b x h → fst h , rows s R b (λ a → snd (x a)) (snd h))

  single : Selection zero (suc t)
  single = select (tag fst (λ R x h → fst h)) (λ R b x h → fst h)

  unit : Selection t t
  unit = select id (λ R b x h → h)

  compose : Selection q t → Selection p q → Selection p t
  compose s r = select (index s ∘ index r)
    (λ R b x h → rows r R b (λ a → bits (index s) (x a)) (rows s R b x h))

  choose : Face (succᵉ v) (succᵉ m) → Selection (height m) (height v)
  choose {succᵉ v} (skip f) = omit (choose f)
  choose {zeroᵉ} {zeroᵉ} (take f) = unit
  choose {succᵉ v} {zeroᵉ} (take f) = single
  choose {succᵉ v} {succᵉ m} (take f) = keep (choose f)

  choose-id : (v : ℕᵉ) → c (choose (idF (succᵉ v))) =ᵉ c unit
  choose-id zeroᵉ = reflᵉ
  choose-id (succᵉ v) = exo-ap (λ z → c (keep (ic z))) (choose-id v)

  choose-⊙ : (f : Face (succᵉ v) (succᵉ m)) (g : Face (succᵉ m) (succᵉ l)) →
             c (choose (f ⊙ g)) =ᵉ c (compose (choose f) (choose g))
  choose-⊙ {succᵉ v} (skip f) g = exo-ap (λ z → c (omit (ic z))) (choose-⊙ f g)
  choose-⊙ {succᵉ v} {succᵉ m} (take f) (skip g) =
    exo-ap (λ z → c (omit (ic z))) (choose-⊙ f g)
  choose-⊙ {zeroᵉ} {zeroᵉ} {zeroᵉ} (take f) (take g) = reflᵉ
  choose-⊙ {succᵉ v} {zeroᵉ} {zeroᵉ} (take f) (take g) = reflᵉ
  choose-⊙ {succᵉ v} {succᵉ m} {zeroᵉ} (take f) (take g) = reflᵉ
  choose-⊙ {succᵉ v} {succᵉ m} {succᵉ l} (take f) (take g) =
    exo-ap (λ z → c (keep (ic z))) (choose-⊙ f g)

faceTag : Face (succᵉ v) (succᵉ m) → Tag (height m) (height v)
faceTag f = index (choose f)

faceTag-id : (v : ℕᵉ) → c (faceTag (idF (succᵉ v))) =ᵉ c id
faceTag-id v = exo-ap (λ z → c (index (ic z))) (choose-id v)

faceTag-⊙ : (f : Face (succᵉ v) (succᵉ m)) (g : Face (succᵉ m) (succᵉ l)) →
            c (faceTag (f ⊙ g)) =ᵉ c (faceTag f ∘ faceTag g)
faceTag-⊙ f g = exo-ap (λ z → c (index (ic z))) (choose-⊙ f g)

-- Read the reference decisions from the outside in. The three tags,
-- including their tests, agree with the ordinary triangle calculation.
module Triangle where
  open import 2LTT_C.Semisimplicial.Face using (done)
  open import Examples.LowDimensions using (edge)
  open import Faces.Finite using (first; next)

  edge01 : c (faceTag (take (take (skip done)))) =ᵉ c (edge first)
  edge01 = reflᵉ

  edge02 : c (faceTag (take (skip (take done)))) =ᵉ c (edge (next first))
  edge02 = reflᵉ

  edge12 : c (faceTag (skip (take (take done)))) =ᵉ c (edge (next (next first)))
  edge12 = reflᵉ
