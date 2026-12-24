{-# OPTIONS --without-K #-}

-- Decidable equality of natural numbers, and common bounds of finite lists.
module Supply.Numbers where

open import HoTT.Logic
open import HoTT.Runs using (ℕ; zero; suc)
open import Faces.Finite using (Fin; first; next; Finite)
open import Agda.Builtin.Unit using (⊤; tt)

decide-ℕ : Discrete ℕ
decide-ℕ zero zero = inl refl
decide-ℕ zero (suc n) = inr λ ()
decide-ℕ (suc m) zero = inr λ ()
decide-ℕ (suc m) (suc n) with decide-ℕ m n
... | inl p = inl (ap suc p)
... | inr q = inr λ { refl → q refl }

infix 4 _≤_
_≤_ : ℕ → ℕ → Set
zero ≤ n = ⊤
suc m ≤ zero = ⊥
suc m ≤ suc n = m ≤ n

≤-prop : ∀ m n → IsProp (m ≤ n)
≤-prop zero n = λ _ _ → refl
≤-prop (suc m) zero = λ ()
≤-prop (suc m) (suc n) = ≤-prop m n

≤-later : ∀ n → n ≤ zero → n ≤ 1
≤-later zero h = tt
≤-later (suc n) ()

private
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
