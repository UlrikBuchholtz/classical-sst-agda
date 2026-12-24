{-# OPTIONS --without-K --two-level #-}

-- The reference starts empty; the inner tower starts with vertices.
module Target where

open import Agda.Primitive using (Level; lzero; lsuc; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (FunExt; _,_; _≡_; ap)
open import HoTT.Equivalence using (Iso)
open import Construction.Fillers using (Operation; everything)
open import Construction using (module Tower)
open import 2LTT_C.Primitive using (c)
open import 2LTT_C.Exotypes.Naturals using (ℕᵉ; zeroᵉ; succᵉ)
open import 2LTT_C.Exotypes.Sigma using (pr1ᵉ; pr2ᵉ)
import 2LTT_C.Types.Sigma as Ref
open import 2LTT_C.Semisimplicial.Fibrancy using (SST; SST-≅; Boundary; trunc)

-- The core uses the builtin Nat, not the library's inner ℕ.
height : ℕᵉ → Nat
height zeroᵉ = zero
height (succᵉ n) = suc (height n)

module Target (i : Level) (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
              (down : FunExt i lzero) (vu : FunExt (lsuc i) i)
              (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
              (supplies : Operation (everything i)) where
  open Tower i ext₀ ext down vu uv vv (everything i) supplies using (F; M; drop)

  -- SSTᵉ starts at the empty diagram. F starts at vertices.
  B : (n : ℕᵉ) → SST i (succᵉ n) → Set i
  B n x = Boundary i (succᵉ n) (pr1ᵉ (pr2ᵉ (SST-≅ i (succᵉ n))) (c x))

  -- Specification only. The same e occurs on both sides of each step.
  record Comparison : SSet (lsuc i) where
    field
      e : (n : ℕᵉ) → Iso (F (height n)) (SST i (succᵉ n))
      matching : (n : ℕᵉ) (x : F (height n)) →
        Iso (M (height n) x) (B n (Iso.to (e n) x))
      extend : (n : ℕᵉ) (x : F (height n)) (D : M (height n) x → Set i) →
        Iso.to (e (succᵉ n)) (x , D) ≡
        (Iso.to (e n) x Ref., (λ b → D (Iso.back (matching n x) b)))

    drop-square : (n : ℕᵉ) (z : F (height (succᵉ n))) →
      trunc i (succᵉ n) (Iso.to (e (succᵉ n)) z) ≡ Iso.to (e n) (drop (height n) z)
    drop-square n (x , D) = ap (trunc i (succᵉ n)) (extend n x D)
