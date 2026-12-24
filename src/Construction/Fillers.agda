{-# OPTIONS --safe --without-K #-}

-- The two classes of fillers: all small types, and the m-truncated ones.
module Construction.Fillers where

open import HoTT.Paths
open import HoTT.Levels using (Truncated; set-level; sum-level)
open import Construction.Supply public using (Fillers; Operation)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

-- There is no condition on the types to be named.
record Any (i : Level) : Set i where
  constructor any

everything : (i : Level) → Fillers i
everything i = record
  { U = Set i ; El = λ X → X ; Named = λ _ → Any i ; filler = λ _ → any ; sums = λ _ _ → any }

-- Sets are m-truncated, so sums of fillers over sets are too.
truncated : (i : Level) → ℕ → Fillers i
truncated i m = record
  { U = Σ (Set i) (Truncated m) ; El = fst ; Named = Truncated m ; filler = snd
  ; sums = λ s E → sum-level m _ (set-level m s) (λ a → snd (E a)) }
