{-# OPTIONS --safe --without-K #-}

-- Classify increasing maps by the successive decisions to take or skip.
module Faces.Order where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (true)
open import HoTT.Equivalence using (lzero; Σ; _,_; fst; snd; _≡_; refl; ap; _∙_;
                                    FunExt; funext; inv; Iso; iso)
open import Faces.Finite using (Fin; first; next)
open import Faces.Classification using (_≺_; Increasing; module Classification)

private
  variable
    m n : Nat

-- Here m and n are cardinalities. There is exactly one empty list,
-- even if the ambient list still contains vertices.
data Lex : Nat → Nat → Set where
  done : Lex zero n
  take : Lex m n → Lex (suc m) (suc n)
  skip : Lex (suc m) n → Lex (suc m) (suc n)

point : Lex m n → Fin m → Fin n
point (take l) first = first
point (take l) (next i) = next (point l i)
point (skip l) i = next (point l i)

strict : (l : Lex m n) → Increasing (point l)
strict (take l) first (next j) p = refl
strict (take l) (next i) (next j) p = strict l i j p
strict (skip l) i j p = strict l i j p

private
  cancel-next : {x y : Fin m} → next x ≡ next y → x ≡ y
  cancel-next refl = refl

  unique : (l r : Lex m n) → ((i : Fin m) → point l i ≡ point r i) → l ≡ r
  unique done done h = refl
  unique (take l) (take r) h = ap take (unique l r (λ i → cancel-next (h (next i))))
  unique (take l) (skip r) h with h first
  ... | ()
  unique (skip l) (take r) h with h first
  ... | ()
  unique (skip l) (skip r) h = ap skip (unique l r (λ i → cancel-next (h i)))

  Above : Fin (suc n) → Set
  Above {n} y = Σ (Fin n) λ v → next v ≡ y

  later : (x y : Fin (suc n)) → (x ≺ y) ≡ true → Above y
  later first first ()
  later (next x) first ()
  later x (next y) p = y , refl

  lower : (f : Fin m → Fin (suc n)) (a : (i : Fin m) → Above (f i)) →
          Increasing f → Increasing (λ i → fst (a i))
  lower f a inc i j p =
    ap (λ x → x ≺ next (fst (a j))) (snd (a i)) ∙ ap (λ y → f i ≺ y) (snd (a j)) ∙ inc i j p

  tail+ : (f : Fin (suc m) → Fin (suc n)) → Increasing f →
          (j : Fin m) → Above (f (next j))
  tail+ f inc j = later (f first) (f (next j)) (inc first (next j) refl)

  all+ : (f : Fin (suc m) → Fin (suc n)) → Increasing f → Above (f first) →
         (i : Fin (suc m)) → Above (f i)
  all+ f inc a first = a
  all+ f inc a (next i) = tail+ f inc i

  cover : (m n : Nat) (f : Fin m → Fin n) → Increasing f →
          Σ (Lex m n) λ l → (i : Fin m) → point l i ≡ f i
  cover zero n f inc = done , λ ()
  cover (suc m) zero f inc with f first
  ... | ()
  cover (suc m) (suc n) f inc with f first in q
  ... | first = take (fst rest) , λ { first → inv q
                                    ; (next j) → ap next (snd rest j) ∙ snd (tail+ f inc j) }
    where
    rest = cover m n (λ j → fst (tail+ f inc j))
                 (lower (λ j → f (next j)) (tail+ f inc) (λ i j → inc (next i) (next j)))
  ... | next k = skip (fst rest) , λ i → ap next (snd rest i) ∙ snd (a i)
    where
    a = all+ f inc (k , inv q)
    rest = cover (suc m) n (λ i → fst (a i)) (lower f a inc)

module Ordered (ext₀ : FunExt lzero lzero) where
  private
    lift : {f g : Fin m → Fin n} {h : Increasing f} {k : Increasing g} →
           f ≡ g → _≡_ {A = Σ (Fin m → Fin n) Increasing} (f , h) (g , k)
    lift {f = f} {h = h} {k = k} refl = ap (λ z → f , z) (Classification.inc-prop ext₀ f h k)

  lists : (m n : Nat) → Iso (Lex m n) (Σ (Fin m → Fin n) Increasing)
  lists m n = iso (λ l → point l , strict l)
                  (λ z → fst (cover m n (fst z) (snd z)))
                  (λ l → unique _ l (snd (cover m n (point l) (strict l))))
                  (λ z → lift (funext ext₀ (snd (cover m n (fst z) (snd z)))))
