{-# OPTIONS --without-K #-}

-- For a surjective labelled set the total placements of a finite list
-- are acyclic. Finite insertion is the levelwise inverse of deletion;
-- only deletion needs a transition square.
module Supply.PlacementDeletion where

open import Supply.Marks
open import Supply.Deletion using (indices; module Delete)
open import Supply.MarkedColimit using (module Tail)
open import Supply.MarkedTail using (module Direct)
open import Supply.Adequacy using (acyclic-retract)
open import HoTT.Invariance using (module Change)
open import HoTT.Acyclic using (Acyclic)
open import Construction.Supply using (Supply; module AtSupply)

Complete : ∀ {i} {Y : Set i} → Supply Y → Set (lsuc i)
Complete {Y = Y} S = (J : Set) → Finite J → (y : J → Y) → Acyclic (AtSupply.Placed S J y)

module Cover {i : Level} {Y : Set i} (dec : DecideSets i)
             (D : Labels.Lab Y) (onto : Surjective (Labels.label Y D)) where
  open Labels Y hiding (insert)
  open Blocks D
  open Tail D using (supply)
  open Marking Y

  module Marks {J : Set} (e : Finite J) (y : J → Y) where
    open Direct D y
    open Delete.Stage.For Y D dec onto e y
    open Insert y (indices e)

    delete : ∀ n → direct n → C n
    delete n (A , m) = Cut.complement y (fst A) m , delete-member n A m

    insert : ∀ n → C n → direct n
    insert n A = (add (fst A) , member n A) , marked (fst A)

    private
      over-mark : ∀ n {A Z : C n} {u : Mark y (fst A)} {v : Mark y (fst Z)}
                  (p : fst A ≡ fst Z) → tr (Mark y) p u ≡ v →
                  _≡_ {A = direct n} (A , u) (Z , v)
      over-mark n {A , a} {.A , b} {u} refl refl = ap (λ h → (A , h) , u) (squash a b)

    delete-insert : ∀ n A → delete n (insert n A) ≡ A
    delete-insert n A = over n (DeleteInsert.delete-insert y (indices e) (fst A))

    insert-delete : ∀ n z → insert n (delete n z) ≡ z
    insert-delete n (A , m) = over-mark n
      {fst (insert n (delete n (A , m)))} {A} {marked K.complement} {m}
      (fst S.restore) S.inverse
      where
      module K = Cut y (fst A) m
      module S = K.Split (indices e) (K.decide e (dec _ (snd (fst A))))

    levels : ∀ n → Iso (direct n) (C n)
    levels n = iso (delete n) (insert n) (insert-delete n) (delete-insert n)

    square′ : ∀ n z → move n (to (levels n) z) ≡ to (levels (suc n)) (advance n z)
    square′ n z = over (suc n) (inv (deletion-square n z))

    module Deletion = Change diagram′ sequence levels square′
    open FiniteMarks e using (comparison)

    acyclic : Acyclic (AtSupply.Placed supply J y)
    acyclic = acyclic-retract (back comparison) (to comparison) (right comparison)
      (acyclic-retract (to d) (back d) (left d) acyclic-blocks)
      where d = asIso Deletion.comparison

  placements : Complete supply
  placements = λ J e y → Marks.acyclic e y
