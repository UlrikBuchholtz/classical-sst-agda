{-# OPTIONS --without-K #-}

-- A list of sections names every component. Its indexing set is merely
-- inhabited; constructing the labelled set never requires a section.
module Supply.ListCovers where

open import HoTT.Logic
open import HoTT.Sequential
open import HoTT.Components using (module Components; components-set; η)
open import Supply.ListParameter
open import Supply.ListEvaluation
open import Supply.Labels

module Carriers {i : Level} (Y : Set i) where
  open Labels Y
  open Lists Y
  open OnLists Y
  Good = λ A → ∥ carrier A ∥

  module Extend (Z : Set i) (a : Family Z) (h : ∀ z → Good (fst a z)) where
    open Step Z
    open Evaluate.Extend Y Z (fst a) (snd a)

    triple : ∀ u → Good (copies (sum u))
    triple (x , y , z) = map (λ u → zero , inl u) (h x)

    renew : ∀ t → Good (next t)
    renew = back (Q.Dep.up (λ t → Good (next t)))
      ((λ u → tr Good (inv (ap copies (at-triple u))) (triple u)) , λ _ → squash _ _)

  at-stage : ∀ n z → Good (fst (stages n) z)
  at-stage zero z = ∣ (zero , ⋆) ∣
  at-stage (suc n) = Extend.renew (stage n) (stages n) (at-stage n)

  at-list : ∀ p → Good (evaluate p)
  at-list = back (Seq.dependent sequence (λ p → Good (evaluate p)))
    ((λ n z → tr Good (inv (Seq.generator sequence cocone n z)) (at-stage n z)) ,
     λ _ _ → squash _ _)

module Resolve {i : Level} (X : Set i) where
  open Components X
  Sections = (t : T) → Part t
  open Lists Sections public using (parameter; acyclic-lists)
  open OnLists Sections
  open Carriers Sections
  open Labels Sections

  module At (p : parameter) where
    A = evaluate p
    domain = Σ (carrier A) λ _ → T

    name : domain → X
    name d = fst (label A (fst d) (snd d))

    onto : Surjective name
    onto x = descend squash
      (λ j → map (λ q → (j , η x) , ap fst q) (connected (η x) (label A j (η x)) (x , refl)))
      (at-list p)

    cover : Labels.Lab X
    cover = (domain , name) , product-set (snd A) components-set
