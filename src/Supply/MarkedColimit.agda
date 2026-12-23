{-# OPTIONS --without-K #-}

-- A block plus its unused tail gives the names at each stage.
-- Slide one summand at a time, transporting all pins along that path.
module Supply.MarkedColimit where

open import Supply.Marks
open import Construction.Supply using (Supply; module AtSupply)
open import HoTT.Pullback using (module Pullback; module Seq; Sequence)
open import Agda.Builtin.Unit using (⊤; tt)
open import Supply.Eventual using (module Eventual)

module Tail {i : Level} {Y : Set i} (D : Labels.Lab Y) where
  open Labels Y
  open Blocks D
  open Marking Y
  pool : Lab → Lab
  pool A = A ⊕ copies B

  slide : ∀ A → Iso (carrier (pool A)) (carrier (pool (A ⊕ B)))
  slide A = iso
    (λ { (inl x) → inl (inl x)
       ; (inr (zero , b)) → inl (inr b)
       ; (inr (suc n , b)) → inr (n , b) })
    (λ { (inl (inl x)) → inl x
       ; (inl (inr b)) → inr (zero , b)
       ; (inr (n , b)) → inr (suc n , b) })
    (λ { (inl x) → refl ; (inr (zero , b)) → refl ; (inr (suc n , b)) → refl })
    (λ { (inl (inl x)) → refl ; (inl (inr b)) → refl ; (inr z) → refl })

  labels : ∀ A a → label (pool A) a ≡ label (pool (A ⊕ B)) (to (slide A) a)
  labels A = λ { (inl x) → refl ; (inr (zero , b)) → refl ; (inr (suc n , b)) → refl }

  opaque
    marked : ∀ A → Shift (pool A) (pool (A ⊕ B)) (equiv (slide A)) (labels A)
    marked A = shift (pool A) (pool (A ⊕ B)) (slide A) (labels A)

  cocone : Seq.Cone sequence Lab
  cocone = (λ n x → pool (fst x)) , λ n x → fst (marked (fst x))

  names = Seq.rec sequence cocone

  supply : Supply Y
  supply = record
    { Θ = Seq.Colim sequence
    ; N = λ x → carrier (names x)
    ; sets = λ x → snd (names x)
    ; h = λ x → label (names x) }

private
  _≤_ : ℕ → ℕ → Set
  zero ≤ n = ⊤
  suc m ≤ zero = ⊥
  suc m ≤ suc n = m ≤ n

  prop : ∀ m n → IsProp (m ≤ n)
  prop zero n = λ _ _ → refl
  prop (suc m) zero = λ ()
  prop (suc m) (suc n) = prop m n

  max : ℕ → ℕ → ℕ
  max zero n = n
  max (suc m) zero = suc m
  max (suc m) (suc n) = suc (max m n)

  split : ∀ m n k → max m n ≤ k → Σ (m ≤ k) (λ _ → n ≤ k)
  split zero n k h = tt , h
  split (suc m) zero k h = h , tt
  split (suc m) (suc n) zero h = absurd h
  split (suc m) (suc n) (suc k) h = split m n k h

  self : ∀ n → n ≤ n
  self zero = tt
  self (suc n) = self n

  maximum : ∀ n → (Fin n → ℕ) → ℕ
  maximum zero f = zero
  maximum (suc n) f = max (f first) (maximum n (λ j → f (next j)))

  bounded : ∀ n (f : Fin n → ℕ) k → maximum n f ≤ k → ∀ j → f j ≤ k
  bounded (suc n) f k p first = fst (split (f first) (maximum n (λ j → f (next j))) k p)
  bounded (suc n) f k p (next j) = bounded n (λ j → f (next j)) k
    (snd (split (f first) (maximum n (λ j → f (next j))) k p)) j

  bound : {J : Set} → Finite J → (f : J → ℕ) → Σ ℕ (λ k → ∀ j → f j ≤ k)
  bound (n , e) f = k , λ j → tr (λ l → f l ≤ k) (right e j) (bounded n g k (self k) (back e j))
    where
    g = λ j → f (to e j)
    k = maximum n g

  later-zero : ∀ n → n ≤ zero → n ≤ 1
  later-zero zero h = tt
  later-zero (suc n) ()

module Placing {i : Level} {Y : Set i} (D : Labels.Lab Y) {J : Set} (y : J → Y) where
  open Labels Y
  open Blocks D
  open Marking Y
  open Tail D
  module P = Pullback sequence (Mark y)
  diagram = P.diagram cocone
  stage = fst diagram
  step = snd diagram

  placements : Iso (Seq.Colim diagram) (AtSupply.Placed supply J y)
  placements = asIso (P.compare cocone)

  time : ∀ A → carrier (pool A) → ℕ
  time A (inl _) = zero
  time A (inr (k , _)) = suc k

  decrease : ∀ A a k → time A a ≤ suc k → time (A ⊕ B) (to (slide A) a) ≤ k
  decrease A (inl a) k h = h
  decrease A (inr (zero , b)) k h = h
  decrease A (inr (suc n , b)) k h = h

  extract : ∀ A a → time A a ≤ zero → Σ (carrier A) (λ u → inl u ≡ a)
  extract A (inl a) h = a , refl
  extract A (inr (k , b)) h = absurd h

  within : ∀ A → Mark y (pool A) → ℕ → Set
  within A m k = (j : J) → time A (fst (fst m) j) ≤ k

  consume : ∀ A m k → within A m (suc k) →
    within (A ⊕ B) (tr (Mark y) (fst (marked A)) m) k
  consume A m k h = tr (λ u → within (A ⊕ B) u k) (inv (snd (snd (marked A) y m)))
    (λ j → decrease A (fst (fst m) j) k (h j))

  record Here (n : ℕ) (x : stage n) : Set (lsuc i) where
    constructor here
    field ready : within (fst (fst x)) (snd x) zero

  inside : ∀ n x → Here n x → (j : J) →
    Σ (carrier (fst (fst x))) (λ a → inl a ≡ fst (fst (snd x)) j)
  inside n x (here h) j = extract (fst (fst x)) (fst (fst (snd x)) j) (h j)

  persist : ∀ n x → Here n x → Here (suc n) (step n x)
  persist n x (here h) = here (consume (fst (fst x)) (snd x) zero
    (λ j → later-zero (time (fst (fst x)) (fst (fst (snd x)) j)) (h j)))

  unique : ∀ n x → IsProp (Here n x)
  unique n x (here h) (here q) = ap here
    (fe λ j → prop (time (fst (fst x)) (fst (fst (snd x)) j)) zero (h j) (q j))

  module O = Eventual diagram Here persist unique

  run : ∀ k n (x : stage n) → within (fst (fst x)) (snd x) k → O.Later n x
  run zero n x h = O.now (here h)
  run (suc k) n x h = O.wait (run k (suc n) (step n x) (consume (fst (fst x)) (snd x) k h))

  later : Finite J → ∀ n x → O.Later n x
  later e n x = run (fst w) n x (snd w)
    where
    w = bound e (λ j → time (fst (fst x)) (fst (fst (snd x)) j))
