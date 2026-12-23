{-# OPTIONS --without-K #-}

-- The two uses of type-valued choice are mere representatives and
-- mere paths between representative systems.
module Classical.ChoiceSupply where

open import Classical.Choice
open import HoTT.Logic
open import HoTT.Components using (module Components; components-set)
open import HoTT.Acyclic using (Acyclic)
open import Supply.ListCovers using (module Resolve)
open import Supply.PlacementSum using (module Family)
open import Supply.Adequacy using (adequate)
open import Construction.Supply using (Operation)

module FromChoice (i : Level) (ac : ACtype i) where
  decide : DecideSets i
  decide = decide-sets (restrict ac)

  module For (X : Set i) where
    open Components X
    open Resolve X

    representatives : ∥ Sections ∥
    representatives = ac T components-set Part inhabited

    together : (f g : Sections) → ∥ f ≡ g ∥
    together f g = map (fe {f = f} {g = g})
      (ac T components-set (λ t → f t ≡ g t) (λ t → connected t (f t) (g t)))

    base : Acyclic parameter
    base = acyclic-lists representatives together

    module Total = Family decide parameter At.cover At.onto

  operation : Operation i
  operation X = For.Total.supply X , λ J e y → adequate (For.Total.resolved X (For.base X) J e y)
