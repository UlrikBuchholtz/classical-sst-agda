{-# OPTIONS --safe --without-K #-}

-- Transport slots across the old name tetrahedron to compose restrictions.
module Construction.Composition where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Update using (module Adjoin; over-slots; over-slots-fst)

private
  variable
    i : Level

-- The fourth edge is determined by the square. All endpoints vary.
slide : {Y : Set i} (D : Y → Set i) {a b c d : Y}
        (p : a ≡ b) (q : b ≡ d) (r : a ≡ c) (s : c ≡ d) →
        p ∙ q ≡ r ∙ s → (z : D a) →
        tr D q (tr D p z) ≡ tr D s (tr D r z)
slide D refl refl refl s refl z = refl

module Compose {i : Level} (ext : FunExt lzero i) (σ : Nat → Nat) (A : Nat → Set i)
             (f : ∀ {d m} → Tag (σ d) (σ m) → A m → A d)
             (c : ∀ {k d m} (s : Tag (σ d) (σ m)) (l : Tag (σ k) (σ d)) (a : A m) →
                  f (s ∘ l) a ≡ f l (f s a))
             (tet : ∀ {n k d m} (s : Tag (σ d) (σ m)) (l : Tag (σ k) (σ d))
                    (t : Tag (σ n) (σ k)) (a : A m) →
                    c (s ∘ l) t a ∙ ap (f t) (c s l a) ≡ c s (l ∘ t) a ∙ c l t (f s a)) where

  module For (D : A zero → Set i) where
    open Adjoin σ A f (c {zero}) D public

    slot : ∀ {k d m} (s : Tag (σ (suc d)) (σ (suc m))) (l : Tag (σ (suc k)) (σ (suc d)))
           (u : A⁺ m) (t : Tag (σ zero) (σ (suc k))) →
           tr D (ap (f t) (c s l (fst u))) (snd (f⁺ (s ∘ l) u) t) ≡
           snd (f⁺ l (f⁺ s u)) t
    slot s l (a , z) t =
      slide D (c (s ∘ l) t a) (ap (f t) (c s l a)) (c s (l ∘ t) a) (c l t (f s a))
            (tet s l t a) (z (s ∘ l ∘ t))

    c⁺ : ∀ {k d m} (s : Tag (σ (suc d)) (σ (suc m))) (l : Tag (σ (suc k)) (σ (suc d)))
         (u : A⁺ m) → f⁺ (s ∘ l) u ≡ f⁺ l (f⁺ s u)
    c⁺ s l u = over-slots ext D f (c s l (fst u))
                 (snd (f⁺ (s ∘ l) u)) (snd (f⁺ l (f⁺ s u))) (slot s l u)

    c⁺-fst : ∀ {k d m} (s : Tag (σ (suc d)) (σ (suc m))) (l : Tag (σ (suc k)) (σ (suc d)))
             (u : A⁺ m) → ap fst (c⁺ s l u) ≡ c s l (fst u)
    c⁺-fst s l u = over-slots-fst ext D f (c s l (fst u))
                     (snd (f⁺ (s ∘ l) u)) (snd (f⁺ l (f⁺ s u))) (slot s l u)
