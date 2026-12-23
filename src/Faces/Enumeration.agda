{-# OPTIONS --safe --without-K #-}

-- Enumerate the increasing selections by filtering finite function spaces.
module Faces.Enumeration where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; false; true)
open import HoTT.Equivalence using (Iso; iso) renaming (_then_ to thenIso)
open import Faces.Columns using (_×_; Tag)
open import Faces.Finite using (Fin; first; next; Finite)
open import Faces.Tests using (All; all; _∧_; both; split)
open All
open import Faces.Classification using (_≺_; Increasing; module Classification)

private
  variable
    m n p t : Nat
    A B : Set

private
  -- Decide strict increase by running the finite pair test.
  fins : (n : Nat) → All (Fin n)
  fins zero = all (λ _ → true) (λ _ _ → refl) (λ _ _ ())
  fins (suc n) = all
    (λ f → f first ∧ run (fins n) (λ i → f (next i)))
    (λ f h → both (h first) (intro (fins n) (λ i → f (next i)) (λ i → h (next i))))
    (λ f q → λ { first → fst (split _ _ q)
               ; (next i) → elim (fins n) (λ j → f (next j)) (snd (split _ _ q)) i })

  implies : Bool → Bool → Bool
  implies false b = true
  implies true b = b

  inc-test : (f : Fin m → Fin n) → Fin m → Fin m → Bool
  inc-test f i j = implies (i ≺ j) (f i ≺ f j)

-- Enumeration of the left summand runs before the right summand.
module Sums where
  data _∔_ (A B : Set) : Set where
    inl : A → A ∔ B
    inr : B → A ∔ B

  along : Finite A → Iso A B → Finite B
  along (n , e) d = n , thenIso e d

  initial : (k : Nat) → (Fin k ∔ B) → Fin (suc k) ∔ B
  initial k (inl i) = inl (next i)
  initial k (inr y) = inr y

  add-first : (k : Nat) → Finite (Fin k ∔ B) → Finite (Fin (suc k) ∔ B)
  add-first {B} k (n , e) = suc n , iso up down η ε
    where
    open Iso e
    up : Fin (suc n) → Fin (suc k) ∔ B
    up first = inl first
    up (next i) = initial k (to i)
    down : Fin (suc k) ∔ B → Fin (suc n)
    down (inl first) = first
    down (inl (next i)) = next (back (inl i))
    down (inr y) = next (back (inr y))
    down-step : (z : Fin k ∔ B) → down (initial k z) ≡ next (back z)
    down-step (inl i) = refl
    down-step (inr y) = refl
    η : (i : Fin (suc n)) → down (up i) ≡ i
    η first = refl
    η (next i) = down-step (to i) ∙ ap next (left i)
    ε : (z : Fin (suc k) ∔ B) → up (down z) ≡ z
    ε (inl first) = refl
    ε (inl (next i)) = ap (initial k) (right (inl i))
    ε (inr y) = ap (initial k) (right (inr y))

  adjoin : (k : Nat) → Finite B → Finite (Fin k ∔ B)
  adjoin zero e = along e (iso inr (λ { (inl ()) ; (inr y) → y })
                                   (λ _ → refl) (λ { (inl ()) ; (inr y) → refl }))
  adjoin (suc k) e = add-first k (adjoin k e)

  finite-sum : Finite A → Finite B → Finite (A ∔ B)
  finite-sum {A} {B} (n , e) d = along (adjoin n d)
    (iso out inn (λ { (inl i) → ap inl (left i) ; (inr y) → refl })
                 (λ { (inl x) → ap inl (right x) ; (inr y) → refl }))
    where
    open Iso e
    out : Fin n ∔ B → A ∔ B
    out (inl i) = inl (to i)
    out (inr y) = inr y
    inn : A ∔ B → Fin n ∔ B
    inn (inl x) = inl (back x)
    inn (inr y) = inr y

private
  open Sums

  finite-Σ : (n : Nat) (D : Fin n → Set) → ((i : Fin n) → Finite (D i)) →
             Finite (Σ (Fin n) D)
  finite-Σ zero D d = zero , iso (λ ()) (λ { (() , _) }) (λ ()) (λ { (() , _) })
  finite-Σ (suc n) D d = along
    (finite-sum (d first) (finite-Σ n (λ i → D (next i)) (λ i → d (next i))))
    (iso join cut (λ { (inl x) → refl ; (inr y) → refl })
                  (λ { (first , x) → refl ; (next i , y) → refl }))
    where
    Rest : Set
    Rest = Σ (Fin n) (λ i → D (next i))
    join : D first ∔ Rest → Σ (Fin (suc n)) D
    join (inl x) = first , x
    join (inr y) = next (fst y) , snd y
    cut : Σ (Fin (suc n)) D → D first ∔ Rest
    cut (first , x) = inl x
    cut (next i , y) = inr (i , y)

  singleton : (x : A) → ((y : A) → x ≡ y) → Finite A
  singleton x s = 1 , iso (λ _ → x) (λ _ → first) (λ { first → refl }) s

  functions : FunExt lzero lzero → (m n : Nat) → Finite (Fin m → Fin n)
  functions ext zero n = singleton (λ ()) (λ h → funext ext (λ ()))
  functions ext (suc m) n = along
    (finite-Σ n (λ _ → Fin m → Fin n) (λ _ → functions ext m n))
    (iso cons uncons (λ _ → refl) (λ f → funext ext (λ { first → refl ; (next i) → refl })))
    where
    cons : Fin n × (Fin m → Fin n) → Fin (suc m) → Fin n
    cons z first = fst z
    cons z (next i) = snd z i
    uncons : (Fin (suc m) → Fin n) → Fin n × (Fin m → Fin n)
    uncons f = f first , λ i → f (next i)

  -- Filtering: the test may reject every entry.
  absurd : false ≡ true → A
  absurd ()

  decide : {P : Set} → (b : Bool) → (P → b ≡ true) → (b ≡ true → P) →
           ((x y : P) → x ≡ y) → Finite P
  decide false yes no u = zero , iso (λ ()) (λ x → absurd (yes x)) (λ ()) (λ x → absurd (yes x))
  decide true yes no u = singleton (no refl) (u (no refl))

  imp-in : (a b : Bool) → (a ≡ true → b ≡ true) → implies a b ≡ true
  imp-in false b h = refl
  imp-in true b h = h refl

  imp-out : (a b : Bool) → implies a b ≡ true → a ≡ true → b ≡ true
  imp-out false b h ()
  imp-out true b h q = h

  test-inc : FunExt lzero lzero → (f : Fin m → Fin n) → Finite (Increasing f)
  test-inc {m} ext f = decide check forward reverse (Classification.inc-prop ext f)
    where
    ok : Fin m → Bool
    ok i = run (fins m) (inc-test f i)
    check : Bool
    check = run (fins m) ok
    forward : Increasing f → check ≡ true
    forward h = intro (fins m) ok (λ i → intro (fins m) (inc-test f i)
      (λ j → imp-in (i ≺ j) (f i ≺ f j) (h i j)))
    reverse : check ≡ true → Increasing f
    reverse q i j = imp-out (i ≺ j) (f i ≺ f j)
      (elim (fins m) (inc-test f i) (elim (fins m) ok q i) j)

  sub-path : {P : A → Set} → ((x : A) (u v : P x) → u ≡ v) →
             (a b : Σ A P) → fst a ≡ fst b → a ≡ b
  sub-path uniqueP (x , u) (.x , v) refl = ap (λ z → x , z) (uniqueP x u v)

  filter : (P : A → Set) → ((x : A) (u v : P x) → u ≡ v) →
           ((x : A) → Finite (P x)) → Finite A → Finite (Σ A P)
  filter {A} P uniq d (n , e) = along (finite-Σ n Q (λ i → d (to i))) (iso out inn η ε)
    where
    open Iso e
    Q : Fin n → Set
    Q i = P (to i)
    out : Σ (Fin n) Q → Σ A P
    out (i , u) = to i , u
    inn : Σ A P → Σ (Fin n) Q
    inn (x , u) = back x , tr P (inv (right x)) u
    η : (z : Σ (Fin n) Q) → inn (out z) ≡ z
    η z = sub-path (λ i → uniq (to i)) (inn (out z)) z (left (fst z))
    ε : (z : Σ A P) → out (inn z) ≡ z
    ε z = sub-path uniq (out (inn z)) z (right (fst z))

finite : FunExt lzero lzero → (p t : Nat) → Finite (Tag p t)
finite ext p t = along
  (filter Increasing (Classification.inc-prop ext) (test-inc ext)
          (functions ext (suc p) (suc t)))
  (Classification.selections ext p t)
