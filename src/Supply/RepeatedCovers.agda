{-# OPTIONS --without-K #-}

-- Labelled sets consisting of countably many copies of a cover. The covers
-- are indexed by a connected type P, and none of them is chosen.
module Supply.RepeatedCovers where

open import Supply.Marks
open import Supply.Numbers using (decide-ℕ)
open import Supply.Deletion using (indices; rank; rank-injective; module Delete)
open import Supply.Repetition using (telescope; precompose; Repetition; module Swindle; module Connected)
open import HoTT.Sequential using (module Seq)
open import HoTT.Acyclic using (Acyclic)
open import HoTT.Univalence using (equiv-ind)

-- A set of names with decidable equality which hits every label.
record Cover (i : Level) {j : Level} (Y : Set j) : Set (lsuc i ⊔ j) where
  field
    names : Labels.Lab i Y
    decide : Discrete (Labels.carrier i Y names)
    onto : Surjective (Labels.label i Y names)

private
  tuple : ∀ {i} (n : ℕ) (F : Fin n → Set i) → (∀ j → ∥ F j ∥) → ∥ ((j : Fin n) → F j) ∥
  tuple zero F f = ∣ (λ ()) ∣
  tuple (suc n) F f = map₂ (λ x xs → λ { first → x ; (next j) → xs j })
    (f first) (tuple n (λ j → F (next j)) (λ j → f (next j)))

module Repeat {i j k : Level} {Y : Set j} {P : Set k} (D : P → Cover i Y)
              (inhabited : ∥ P ∥) (connected : (p q : P) → ∥ p ≡ q ∥) where
  open Labels i Y hiding (insert)
  open Marking i Y
  open Delete i Y using (Stable; delete-finite; module Row)

  private
    B : P → Lab
    B p = copies (Cover.names (D p))

  In : Lab → Set (lsuc i ⊔ j ⊔ k)
  In A = ∥ Σ P (λ p → B p ≡ A) ∥

  -- The connected type of all labelled sets merely equal to some B p.
  T : Set (lsuc i ⊔ j ⊔ k)
  T = Σ Lab In

  equal : {x z : T} → fst x ≡ fst z → x ≡ z
  equal = subtype (λ _ → squash)

  together : ∀ {A Z} → In A → In Z → ∥ A ≡ Z ∥
  together a z = descend squash (λ { (p , r) → descend squash (λ { (q , s) →
    map (λ e → inv r ∙ ap B e ∙ s) (connected p q) }) z }) a

  paths : (x z : T) → ∥ x ≡ z ∥
  paths x z = map equal (together (snd x) (snd z))

  along : ∀ {A Z} → ∥ A ≡ Z ∥ → In A → In Z
  along p a = descend squash (λ q → tr In q a) p

  opaque
    in-copies : ∀ {A} → In A → In (copies A)
    in-copies = map λ { (p , r) → p , inv (flatten (Cover.names (D p))) ∙ ap copies r }

    in-sum : ∀ {A Z} → In A → In Z → In (copies A ⊕ copies Z)
    in-sum {A} a z = along (map
      (λ q → inv (interleave A) ∙ ap (λ W → copies A ⊕ copies W) q) (together a z)) (in-copies a)

    in-triple : ∀ {A Z W} → In A → In Z → In W → In (copies A ⊕ (copies Z ⊕ copies W))
    in-triple {A} {Z} a z w = along (map
      (λ q → ap (copies A ⊕_) (inv (interleave Z) ∙ ap (λ V → copies Z ⊕ copies V) q))
      (together z w)) (in-sum a z)

  move : T → T
  move (A , a) = copies A , in-copies a

  repetition : Repetition move
  repetition = record
    { K = λ { (A , a) (Z , z) → (copies A ⊕ copies Z) , in-sum a z }
    ; H = λ { (A , a) (Z , z) (W , w) → (copies A ⊕ (copies Z ⊕ copies W)) , in-triple a z w }
    ; diagonal = λ { (A , a) → equal (interleave A) }
    ; swap = λ { (A , a) (Z , z) → equal (exchange (copies A) (copies Z)) }
    ; first = λ { (A , a) (Z , z) → equal (ap (copies A ⊕_) (interleave Z)) }
    ; second = λ { (A , a) (Z , z) → equal
        (ap (copies Z ⊕_) (exchange (copies A) (copies Z)) ∙
         inv (associate (copies Z) (copies Z) (copies A)) ∙
         ap (_⊕ copies A) (interleave Z) ∙ exchange (copies Z) (copies A)) }
    ; both = λ { (A , a) (Z , z) → equal
        (inv (associate (copies A) (copies A) (copies Z)) ∙ ap (_⊕ copies Z) (interleave A)) } }

  parameter : Set (lsuc i ⊔ j ⊔ k)
  parameter = Seq.Colim (telescope move)

  parameter-inhabited : ∥ parameter ∥
  parameter-inhabited = Connected.merely move (map (λ p → B p , ∣ (p , refl) ∣) inhabited) paths

  parameter-connected : (y z : parameter) → ∥ y ≡ z ∥
  parameter-connected = Connected.mere-paths move (map (λ p → B p , ∣ (p , refl) ∣) inhabited) paths

  acyclic-after : (f : T → T) → Acyclic (Seq.Colim (telescope (λ x → move (f x))))
  acyclic-after f = Swindle.acyclic (λ x → move (f x)) (precompose f repetition)
    (map (λ p → B p , ∣ (p , refl) ∣) inhabited) paths

  module _ (p : P) where
    open Cover (D p)

    decide-copies : Discrete (carrier (B p))
    decide-copies = discrete-pair decide-ℕ decide

    stable : Stable (B p)
    stable a = Row.delete-one names decide (fst a) (snd a)

    -- Different copies allow repeated labels in the list.
    marks : {J : Set} → Finite J → (y : J → Y) → ∥ Mark y (B p) ∥
    marks (n , e) = equiv-ind (λ J _ → (y : J → Y) → ∥ Mark y (B p) ∥) pins (equiv e)
      where
      pins : (y : Fin n → Y) → ∥ Mark y (B p) ∥
      pins y = map (λ z → ((λ j → rank j , fst (z j)) , λ j l q → rank-injective j l (ap fst q)) ,
                          λ j → snd (z j))
        (tuple n (λ j → Fibre (label names) (y j)) (λ j → onto (y j)))

  opaque
    decide-in : ∀ {A} → In A → Discrete (carrier A)
    decide-in {A} = descend (discrete-prop (snd A))
      λ { (p , r) → tr (λ Z → Discrete (carrier Z)) r (decide-copies p) }

  -- Inserting a finite list of marks is an equivalence on T.
  module Marks {J : Set} (e : Finite J) (y : J → Y) where
    open Insert y (indices e) public using (add; marked)

    Marked : Set (lsuc i ⊔ j ⊔ k)
    Marked = Σ T λ x → Mark y (fst x)

    private
      restore : ∀ p → Mark y (B p) → add (B p) ≡ B p
      restore p m = ap add (delete-finite e (B p) (stable p) y m) ∙ fst S.restore
        where
        module C = Cut y (B p) m
        module S = C.Split (indices e) (C.decide e (decide-copies p))

    opaque
      in-add : ∀ {A} → In A → In (add A)
      in-add = descend squash λ { (p , r) →
        map (λ m → p , inv (restore p m) ∙ ap add r) (marks p e y) }

      in-cut : ∀ {A} (m : Mark y A) → In A → In (Cut.complement y A m)
      in-cut {A} m = map λ { (p , r) → p , r ∙ delete-finite e A (tr Stable r (stable p)) y m }

    plus : T → T
    plus (A , a) = add A , in-add a

    insert : T → Marked
    insert x = plus x , marked (fst x)

    delete : Marked → T
    delete ((A , a) , m) = Cut.complement y A m , in-cut m a

    over : {x z : T} {u : Mark y (fst x)} {v : Mark y (fst z)}
           (p : fst x ≡ fst z) → tr (Mark y) p u ≡ v → _≡_ {A = Marked} (x , u) (z , v)
    over {A , a} {.A , b} {u} refl refl = ap (λ h → (A , h) , u) (squash a b)

    opaque
      delete-insert : ∀ x → delete (insert x) ≡ x
      delete-insert (A , a) = equal (DeleteInsert.delete-insert y (indices e) A)

      insert-delete : ∀ z → insert (delete z) ≡ z
      insert-delete ((A , a) , m) = over (fst S.restore) S.inverse
        where
        module C = Cut y A m
        module S = C.Split (indices e) (C.decide e (decide-in a))

    insertion : Iso T Marked
    insertion = iso insert delete delete-insert insert-delete

    -- The marks go to copy number zero.
    zeroth : ∀ A → Mark y A → Mark y (copies A)
    zeroth A ((a , u) , p) = ((λ j → zero , a j) , λ r s q → u r s (ap snd q)) , p

    advance : Marked → Marked
    advance (x , m) = move x , zeroth (fst x) m

    -- ℕ × (A + J) without the zeroth copy of J is again ℕ × (A + J).
    private
      module Square (A : Lab) where
        Z = copies (add A)

        renumber : Iso (carrier (add Z)) (carrier Z)
        renumber = iso
          (λ { (inl (n , inl a)) → n , inl a ; (inl (n , inr j)) → suc n , inr j ; (inr j) → zero , inr j })
          (λ { (n , inl a) → inl (n , inl a) ; (zero , inr j) → inr j ; (suc n , inr j) → inl (n , inr j) })
          (λ { (inl (n , inl a)) → refl ; (inl (n , inr j)) → refl ; (inr j) → refl })
          (λ { (n , inl a) → refl ; (zero , inr j) → refl ; (suc n , inr j) → refl })

        labels : ∀ u → label (add Z) u ≡ label Z (to renumber u)
        labels (inl (n , inl a)) = refl
        labels (inl (n , inr j)) = refl
        labels (inr j) = refl

        split : Shift (add Z) Z (equiv renumber) labels
        split = shift (add Z) Z renumber labels

    opaque
      -- Under insertion the marked transition is A ↦ ℕ × (A + J).
      square : ∀ x → insert (move (plus x)) ≡ advance (insert x)
      square (A , a) =
        let open Square A
            r = snd split y (marked Z)
        in over (fst split) (snd r ∙ inv (proof y Z (zeroth (add A) (marked A)) (fst r)))
