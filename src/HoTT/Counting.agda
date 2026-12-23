{-# OPTIONS --safe --without-K #-}

-- The index arithmetic of countably many copies. Enumerate a disjoint
-- sum by alternation, and a product by walking successive diagonals.
module HoTT.Counting where

open import HoTT.Coproduct
open import HoTT.Sets using (IsSet)
open import HoTT.Runs public using (ℕ; zero; suc)
open import HoTT.Runs using (end; end-zero)

private
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n

  norm : {m n : ℕ} → m ≡ n → m ≡ n
  norm {zero} {zero} p = refl
  norm {suc m} {suc n} p = ap suc (ap pred p)

  compute : {m n : ℕ} (p : m ≡ n) → norm p ≡ p
  compute {zero} refl = refl
  compute {suc m} refl = refl

set-ℕ : IsSet ℕ
set-ℕ {zero} refl q = compute q
set-ℕ {suc m} refl q = ap (ap suc) (set-ℕ {m} refl (ap pred q)) ∙ compute q

private
  module Count (A : Set) (start : A) (next prev : A → A)
               (undo : ∀ x → prev (next x) ≡ x)
               (fresh : ∀ x {Z : Set} → start ≡ next x → Z) where
    at : ℕ → A
    at zero = start
    at (suc n) = next (at n)

    injective : ∀ m n → at m ≡ at n → m ≡ n
    injective zero zero p = refl
    injective zero (suc n) p = fresh (at n) p
    injective (suc m) zero p = fresh (at m) (inv p)
    injective (suc m) (suc n) p = ap suc (injective m n (inv (undo (at m)) ∙ ap prev p ∙ undo (at n)))

    advance : ∀ {x} → Fibre at x → Fibre at (next x)
    advance (n , p) = suc n , ap next p

    number : (∀ x → Fibre at x) → Iso A ℕ
    number onto = iso (λ x → fst (onto x)) at (λ x → snd (onto x))
                      (λ n → injective _ n (snd (onto (at n))))

  module Alternate where
    A = ℕ ⊎ ℕ
    next prev : A → A
    next (inl n) = inr n
    next (inr n) = inl (suc n)
    prev (inl n) = inr (pred n)
    prev (inr n) = inl n

    undo : ∀ x → prev (next x) ≡ x
    undo (inl n) = refl
    undo (inr n) = refl

    fresh : ∀ x {Z : Set} → inl zero ≡ next x → Z
    fresh (inl n) ()
    fresh (inr n) ()

    open Count A (inl zero) next prev undo fresh public

    even : ∀ n → Fibre at (inl n)
    even zero = zero , refl
    even (suc n) = advance (advance (even n))

  module Diagonals where
    A = Σ ℕ λ _ → ℕ
    next prev : A → A
    next (x , zero) = zero , suc x
    next (x , suc y) = suc x , y
    prev (zero , y) = pred y , zero
    prev (suc x , y) = x , suc y

    undo : ∀ x → prev (next x) ≡ x
    undo (x , zero) = refl
    undo (x , suc y) = refl

    fresh : ∀ x {Z : Set} → (zero , zero) ≡ next x → Z
    fresh (x , zero) ()
    fresh (x , suc y) ()

    open Count A (zero , zero) next prev undo fresh public

    row : ∀ x y → Fibre at (zero , end y x) → Fibre at (x , y)
    row zero y w = w
    row (suc x) y w = advance (row x (suc y) w)

    first : ∀ n → Fibre at (zero , n)
    first zero = zero , refl
    first (suc n) = advance (row n zero (tr (λ k → Fibre at (zero , k)) (inv (end-zero n)) (first n)))

alternate : Iso (ℕ ⊎ ℕ) ℕ
alternate = number λ { (inl n) → even n ; (inr n) → advance (even n) }
  where open Alternate

diagonals : Iso (Σ ℕ (λ _ → ℕ)) ℕ
diagonals = number λ { (x , y) → row x y (first (end y x)) }
  where open Diagonals
