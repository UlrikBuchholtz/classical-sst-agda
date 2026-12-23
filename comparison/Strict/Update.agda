{-# OPTIONS --without-K --two-level #-}

-- Strict composition for an extension of an externally strict bank.
module Strict.Update where

open import Agda.Primitive using (Level; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (Σ; _,_; tr)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Move using (module At)
import Construction.Update
open import 2LTT_C.Primitive using (C; c; ic)
open import 2LTT_C.Exotypes.Exo_Equality using (_=ᵉ_; reflᵉ; exo-ap)
open import 2LTT_C.Exotypes.Functions using (funextᵉ)
open import 2LTT_C.Types.Id_Type using (=ᵉ-to-Id)

private
  variable
    i : Level

-- An external invariant on the unmodified inner bank, for ALL rows.
-- The actual recursive program does not supply this as a field.
Strict : (σ : Nat → Nat) → At.Bank i σ → SSet i
Strict σ b = let open At.Bank b in
  (m d k : Nat) (s : Tag (σ d) (σ m)) (t : Tag (σ k) (σ d)) (x : L m) →
  c (F {k} {m} (s ∘ t) x) =ᵉ c (F {k} {d} t (F {d} {m} s x))

-- Only exo-equalities are matched here, including the third redundant
-- side of the triangle. This gives no UIP for arbitrary inner paths.
slot : {Y : Set i} (E : Y → Set i) {a b d : Y}
       (p : c a =ᵉ c d) (q : c a =ᵉ c b) (r : c b =ᵉ c d) (u : E a) →
       c (tr E (=ᵉ-to-Id p) u) =ᵉ
       c (tr E (=ᵉ-to-Id r) (tr E (=ᵉ-to-Id q) u))
slot E reflᵉ reflᵉ reflᵉ u = reflᵉ

pack : {X Y : Set i} {I : Set} (E : Y → Set i) (G : I → X → Y)
       {x y : X} (h : c x =ᵉ c y) (a b : I → Y)
       (p : ∀ j → c (a j) =ᵉ c (G j x)) (q : ∀ j → c (a j) =ᵉ c (b j))
       (r : ∀ j → c (b j) =ᵉ c (G j y)) (u : ∀ j → E (a j)) →
       _=ᵉ_ {A = C (Σ X λ z → (j : I) → E (G j z))}
         (c (x , λ j → tr E (=ᵉ-to-Id (p j)) (u j)))
         (c (y , λ j → tr E (=ᵉ-to-Id (r j)) (tr E (=ᵉ-to-Id (q j)) (u j))))
pack E G reflᵉ a b p q r u =
  exo-ap (λ v → c (_ , (λ j → ic (v (c j)))))
    (funextᵉ λ j → slot E (p (ic j)) (q (ic j)) (r (ic j)) (u (ic j)))

module Extend (i : Level) (σ : Nat → Nat) (b : At.Bank i σ) (law : Strict σ b)
              (E : At.Bank.L b zero → Set i) where
  open At i σ using (row)
  open At.Bank b

  -- The inner update consumes only the rows ending at the minimal size.
  table : At.Raw.Table i σ b
  table (row m d s l , x) = =ᵉ-to-Id (law m d zero s l x)

  open Construction.Update.Update.Extend i σ b E table using (b⁺)

  next : Strict (λ m → σ (suc m)) b⁺
  next m d k s t (x , y) =
    pack E (λ j → F {zero} {suc k} j)
      (law (suc m) (suc d) (suc k) s t x)
      (λ j → F {zero} {suc m} ((s ∘ t) ∘ j) x)
      (λ j → F {zero} {suc d} (t ∘ j) (F {suc d} {suc m} s x))
      (λ j → law (suc m) (suc k) zero (s ∘ t) j x)
      (λ j → law (suc m) (suc d) zero s (t ∘ j) x)
      (λ j → law (suc d) (suc k) zero t j (F {suc d} {suc m} s x))
      (λ j → y ((s ∘ t) ∘ j))
