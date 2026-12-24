{-# OPTIONS --without-K --two-level #-}

-- The proofs that tags differ restrict strictly along strict restrictions.
module Strict.Names where

open import Agda.Primitive using (Level; lzero)
open import Agda.Builtin.Nat using (Nat)
open import HoTT.Paths using (Σ; _,_; fst; FunExt; tr; ap; _≡_)
open import HoTT.Equivalence using (Fibre)
open import Faces.Columns using (Tag; _∘_)
open import Faces.Subselection using (module Stable; move)
open import Construction.Renewal using (name)
open import Strict.Lift using (tuple)
open import 2LTT_C.Primitive using (c; ic)
open import 2LTT_C.Exotypes.Exo_Equality using (_=ᵉ_; reflᵉ; exo-ap)
open import 2LTT_C.Types.Id_Type using (=ᵉ-to-Id)

private variable i : Level

module Kept {K : Set i} (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i) (down : FunExt i lzero)
            {A : Set i} {b p : Nat} (tag : A → Tag b p → K) where
  open Stable {K = K} ext₀ ext down using (Good)

  at : {x y : A} → c x =ᵉ c y → (t : Tag b p) → c (tag x t) =ᵉ c (tag y t)
  at e t = exo-ap (λ a → c (tag (ic a) t)) e

  -- It suffices to compare the proofs at each selection and each pair.
  pair : {x y : A} (e : c x =ᵉ c y) (u : Good (tag x)) (v : Good (tag y)) →
         (∀ k l r t q → c (u k l r t q) =ᵉ
           c (v k l r t (move (=ᵉ-to-Id (at e (l ∘ r))) (=ᵉ-to-Id (at e (l ∘ t))) q))) →
         _=ᵉ_ {A = _} (c {A = Σ A λ a → Good (tag a)} (x , u)) (c (y , v))
  pair reflᵉ u v h = exo-ap (λ w → c (_ , ic w))
    (tuple λ k → tuple λ l → tuple λ r → tuple λ t → tuple λ q → h k l r t q)

along : {j : Level} {A : Set i} {B : Set j} (f : A → B) {a b : A} →
        c a =ᵉ c b → c (f a) =ᵉ c (f b)
along f = exo-ap (λ a → c (f (ic a)))

-- As Strict.Update.slot, for the tags of two slots at once.
turn : {N Y K : Set i} (g : N → Y) (τ : N → K) {x y z w x′ y′ z′ w′ : Y}
       (p : c x =ᵉ c z) (q : c x =ᵉ c y) (r : c y =ᵉ c w) (u : Fibre g x)
       (p′ : c x′ =ᵉ c z′) (q′ : c x′ =ᵉ c y′) (r′ : c y′ =ᵉ c w′) (u′ : Fibre g x′)
       (e : c (τ (fst (tr (Fibre g) (=ᵉ-to-Id p) u))) =ᵉ
            c (τ (fst (tr (Fibre g) (=ᵉ-to-Id r) (tr (Fibre g) (=ᵉ-to-Id q) u)))))
       (e′ : c (τ (fst (tr (Fibre g) (=ᵉ-to-Id p′) u′))) =ᵉ
             c (τ (fst (tr (Fibre g) (=ᵉ-to-Id r′) (tr (Fibre g) (=ᵉ-to-Id q′) u′)))))
       (k : τ (fst (tr (Fibre g) (=ᵉ-to-Id p) u)) ≡ τ (fst (tr (Fibre g) (=ᵉ-to-Id p′) u′))) →
       c (move (ap τ (name g (=ᵉ-to-Id p) u)) (ap τ (name g (=ᵉ-to-Id p′) u′)) k) =ᵉ
       c (move (ap τ (name g (=ᵉ-to-Id q) u)) (ap τ (name g (=ᵉ-to-Id q′) u′))
           (move (ap τ (name g (=ᵉ-to-Id r) (tr (Fibre g) (=ᵉ-to-Id q) u)))
                 (ap τ (name g (=ᵉ-to-Id r′) (tr (Fibre g) (=ᵉ-to-Id q′) u′)))
             (move (=ᵉ-to-Id e) (=ᵉ-to-Id e′) k)))
turn g τ reflᵉ reflᵉ reflᵉ u reflᵉ reflᵉ reflᵉ u′ reflᵉ reflᵉ k = reflᵉ
