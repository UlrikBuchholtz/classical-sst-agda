{-# OPTIONS --safe --without-K #-}

-- The public tower, for any types of fillers and an operation naming them.
-- The indices of a row are the dimensions still visible after n extensions,
-- starting at n + 1.
module Construction where

open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)
open import HoTT.Paths public
open import Faces.Columns public using (Tag; _∘_)
open import Construction.Supply public using (Supply; Fillers; Operation; module AtSupply)
open import Construction.Move using (module At)
open import Construction.Iteration using (module Iterate)

module Tower (i : Level)
             (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i) (down : FunExt i lzero)
             (vu : FunExt (lsuc i) i) (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
             (C : Fillers i) (op : Operation C) where
  open Fillers C
  open Iterate i
  open Given ext₀ ext down vu uv vv C op public using (F; M; drop; extension)
  open Given ext₀ ext down vu uv vv C op using (run)

  base : F zero ≡ U
  base = refl

  drop-law : (n : ℕ) → drop n ≡ fst
  drop-law n = refl

  grade : ℕ → ℕ → ℕ
  grade n = Stage.σ (run n)

  row : (n : ℕ) → F n → ℕ → Set i
  row n X = At.Bank.L (State.bank (Stage.at (run n) X))

  restrict : (n : ℕ) (X : F n) {d m : ℕ} →
             Tag (grade n d) (grade n m) → row n X m → row n X d
  restrict n X = At.Bank.F (State.bank (Stage.at (run n) X))

  matching : (n : ℕ) (X : F n) → M n X ≡ row n X zero
  matching n X = refl

  initial : (X : U) (m : ℕ) → row zero X m ≡ (Tag zero (suc m) → El X)
  initial X m = refl

  row-rule : (n : ℕ) (X : F n) (E : M n X → U) (m : ℕ) →
    row (suc n) (X , E) m ≡
    (Σ (row n X (suc m)) λ x →
      (t : Tag (grade n zero) (grade n (suc m))) → El (E (restrict n X t x)))
  row-rule n X E m = refl

  restriction-fst : (n : ℕ) (X : F n) (E : M n X → U) {d m : ℕ}
    (s : Tag (grade n (suc d)) (grade n (suc m))) (u : row (suc n) (X , E) m) →
    fst (restrict (suc n) (X , E) {d} {m} s u) ≡
    restrict n X {suc d} {suc m} s (fst u)
  restriction-fst n X E s u = refl
