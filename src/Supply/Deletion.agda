{-# OPTIONS --without-K #-}

-- Removing finitely many distinct names preserves the component of a
-- countable block. Only the row of the deleted name is renumbered.
module Supply.Deletion where

open import Supply.Marks
open import HoTT.Univalence using (equiv-ind)
open import HoTT.Counting using (set-ℕ)
open import Agda.Builtin.Unit using (⊤; tt)

private
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n

  skip lower : ℕ → ℕ → ℕ
  skip zero n = suc n
  skip (suc k) zero = zero
  skip (suc k) (suc n) = suc (skip k n)
  lower zero n = pred n
  lower (suc k) zero = zero
  lower (suc k) (suc n) = suc (lower k n)

  misses : ∀ k n → ¬ (k ≡ skip k n)
  misses zero n = λ ()
  misses (suc k) zero = λ ()
  misses (suc k) (suc n) = λ p → misses k n (ap pred p)

  undo : ∀ k n → lower k (skip k n) ≡ n
  undo zero n = refl
  undo (suc k) zero = refl
  undo (suc k) (suc n) = ap suc (undo k n)

  restore : ∀ k n → ¬ (k ≡ n) → skip k (lower k n) ≡ n
  restore zero zero h = absurd (h refl)
  restore zero (suc n) h = refl
  restore (suc k) zero h = refl
  restore (suc k) (suc n) h = ap suc (restore k n (λ p → h (ap suc p)))

  rank : ∀ {n} → Fin n → ℕ
  rank first = zero
  rank (next j) = suc (rank j)

  distinct : ∀ {n} → Injective (rank {n})
  distinct first first p = refl
  distinct first (next k) ()
  distinct (next j) first ()
  distinct (next j) (next k) p = ap next (distinct j k (ap pred p))

  tuple : ∀ {i} (n : ℕ) (F : Fin n → Set i) → (∀ j → ∥ F j ∥) →
          ∥ ((j : Fin n) → F j) ∥
  tuple zero F f = ∣ (λ ()) ∣
  tuple (suc n) F f = map₂ (λ x xs → λ { first → x ; (next j) → xs j })
    (f first) (tuple n (λ j → F (next j)) (λ j → f (next j)))

indices : {J : Set} → Finite J → IsSet J
indices (n , e) = equiv-ind (λ J _ → IsSet J) (injective-set (rank {n}) set-ℕ distinct) (equiv e)

module Delete {i : Level} (Y : Set i) where
  open Labels Y
  open Marking Y

  module Single (A : Lab) (x : carrier A) where
    mark : Mark {⊤} (λ _ → label A x) A
    mark = ((λ _ → x) , (λ _ _ _ → refl)) , λ _ → refl
    open Cut (λ _ → label A x) A mark public using (complement; same; Hit)

  Stable : Lab → Set (lsuc i)
  Stable A = (a : carrier A) → A ≡ Single.complement A a

  module Row (D : Lab) (eq : Discrete (carrier D)) (k : ℕ) (x : carrier D) where
    open Single (copies D) (k , x)

    index down : ∀ z → Dec (x ≡ z) → ℕ → ℕ
    index z (inl _) = skip k
    index z (inr _) = λ n → n
    down z (inl _) = lower k
    down z (inr _) = λ n → n

    avoid : ∀ z d n → ¬ (Hit (index z d n , z))
    avoid z (inl _) n = λ u → misses k n (ap fst (snd u))
    avoid z (inr h) n = λ u → h (ap snd (snd u))

    retract : ∀ z d n → down z d (index z d n) ≡ n
    retract z (inl _) n = undo k n
    retract z (inr _) n = refl

    section : ∀ z d n → ¬ (Hit (n , z)) → index z d (down z d n) ≡ n
    section z (inl p) n h = restore k n (λ q → h (tt , (ap (λ j → j , x) q ∙ ap (λ t → n , t) p)))
    section z (inr _) n h = refl

    forward : carrier (copies D) → carrier complement
    forward (n , z) = (index z (eq x z) n , z) , avoid z (eq x z) n

    backward : carrier complement → carrier (copies D)
    backward ((n , z) , _) = down z (eq x z) n , z

    delete-one : copies D ≡ complement
    delete-one = labelled (copies D) complement (iso forward backward
      (λ { (n , z) → ap (λ j → j , z) (retract z (eq x z) n) })
      (λ { ((n , z) , h) → same (ap (λ j → j , z) (section z (eq x z) n h)) })) (λ _ → refl)

  private
    cancel-next : ∀ {n} {j k : Fin n} → next j ≡ next k → j ≡ k
    cancel-next refl = refl

    apart : ∀ {n} (j : Fin n) → ¬ (first ≡ next j)
    apart j ()

  module Split {n : ℕ} (A : Lab) (y : Fin (suc n) → Y) (m : Mark y A) where
    module All = Cut y A m
    module Head = Single A (All.a first)

    rest : Mark (λ j → y (next j)) Head.complement
    rest =
      ((λ j → All.a (next j) , (λ h → apart j (All.inj first (next j) (snd h)))) ,
       (λ j k p → cancel-next (All.inj (next j) (next k) (ap fst p)))) ,
      λ j → snd m (next j)

    module Tail = Cut (λ j → y (next j)) Head.complement rest

    forward : carrier Tail.complement → carrier All.complement
    forward ((x , h) , k) = x , λ { (first , p) → h (tt , p) ; (next j , p) → k (j , Head.same p) }

    backward : carrier All.complement → carrier Tail.complement
    backward (x , h) = (x , (λ p → h (first , snd p))) , λ u → h (next (fst u) , ap fst (snd u))

    together : Tail.complement ≡ All.complement
    together = labelled Tail.complement All.complement
      (iso forward backward (λ _ → Tail.same (Head.same refl)) (λ _ → All.same refl)) (λ _ → refl)

  delete-list : ∀ n (A : Lab) → Stable A → (y : Fin n → Y) (m : Mark y A) →
                A ≡ Cut.complement y A m
  delete-list zero A s y m = inv (labelled (Cut.complement y A m) A
    (iso fst (λ x → x , λ { (() , _) }) (λ _ → Cut.same y A m refl) (λ _ → refl)) (λ _ → refl))
  delete-list (suc n) A s y m =
    p ∙ delete-list n T.Head.complement (tr Stable p s) (λ j → y (next j)) T.rest ∙ T.together
    where
    module T = Split A y m
    p = s (T.All.a first)

  delete-finite : {J : Set} → Finite J → (A : Lab) → Stable A →
                  (y : J → Y) (m : Mark y A) → A ≡ Cut.complement y A m
  delete-finite (n , e) A s = equiv-ind
    (λ J _ → (y : J → Y) (m : Mark y A) → A ≡ Cut.complement y A m)
    (delete-list n A s) (equiv e)

  module Stage (D : Lab) (dec : DecideSets i) (onto : Surjective (label D)) where
    open Blocks D
    stable : Stable B
    stable = λ a → Row.delete-one D (dec _ (snd D)) (fst a) (snd a)

    -- Distinct copy indices allow duplicate labels in the input.
    pins : ∀ n (y : Fin n → Y) → ∥ Mark y B ∥
    pins n y = map
      (λ z → ((λ j → rank j , fst (z j)) , (λ j k p → distinct j k (ap fst p))) ,
             (λ j → snd (z j)))
      (tuple n (λ j → Fibre (label D) (y j)) (λ j → onto (y j)))

    module For {J : Set} (e : Finite J) (y : J → Y) where
      open Insert y (indices e)
      marks : ∥ Mark y B ∥
      marks = equiv-ind (λ J _ → (f : J → Y) → ∥ Mark f B ∥) (pins (fst e)) (equiv (snd e)) y

      delete-member : ∀ n (A : C n) (m : Mark y (fst A)) →
                      ∥ block n ≡ Cut.complement y (fst A) m ∥
      delete-member n A m = map
        (λ p → p ∙ delete-finite e (fst A) (tr Stable (inv (collapse n) ∙ p) stable) y m)
        (snd A)

      restore-block : Mark y B → add B ≡ B
      restore-block m = ap add (delete-finite e B stable y m) ∙ fst S.restore
        where
        module K = Cut y B m
        module S = K.Split (indices e) (K.decide e (dec _ (snd B)))

      member : (n : ℕ) (A : C n) → ∥ block n ≡ add (fst A) ∥
      member n A = map₂
        (λ m p → collapse n ∙ inv (restore-block m) ∙ ap add (inv (collapse n) ∙ p))
        marks (snd A)
