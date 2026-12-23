{-# OPTIONS --without-K #-}

-- Sum complete supplies over an acyclic parameter. The name and label
-- paths stay small; the total parameter lives one level up.
module Supply.PlacementSum where

open import HoTT.Acyclic using (Acyclic)
open import Supply.Marks
open import Supply.Adequacy using (acyclic-retract; acyclic-sum)
open import Supply.PlacementDeletion using (Complete; module Cover)
open import Supply.MarkedColimit using (module Tail)
open import Construction.Supply using (Supply; module AtSupply)

module Sum {i : Level} {Y : Set i} (P : Set i) (S : P → Supply Y) where
  supply : Supply Y
  supply = record
    { Θ = Σ P (λ p → Supply.Θ (S p))
    ; N = λ z → Supply.N (S (fst z)) (snd z)
    ; sets = λ z → Supply.sets (S (fst z)) (snd z)
    ; h = λ z → Supply.h (S (fst z)) (snd z) }

  reassociate : (J : Set) (x : J → Y) →
    Iso (AtSupply.Placed supply J x) (Σ P (λ p → AtSupply.Placed (S p) J x))
  reassociate J x = iso (λ { ((p , t) , m) → p , t , m })
    (λ { (p , t , m) → (p , t) , m }) (λ _ → refl) (λ _ → refl)

  complete : Acyclic P → (∀ p → Complete (S p)) → Complete supply
  complete base fibres J e x = acyclic-retract (to a) (back a) (left a)
    (acyclic-sum base (λ p → fibres p J e x))
    where
    a = reassociate J x

module Family {i : Level} {Y : Set i} (dec : DecideSets i) (P : Set i)
              (D : P → Labels.Lab Y) (onto : ∀ p → Surjective (Labels.label Y (D p))) where
  open Sum P (λ p → Tail.supply (D p)) public using (supply; reassociate)

  resolved : Acyclic P → Complete supply
  resolved base = Sum.complete P (λ p → Tail.supply (D p)) base (λ p → Cover.placements dec (D p) (onto p))
