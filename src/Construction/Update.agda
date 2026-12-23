{-# OPTIONS --safe --without-K #-}

-- Adjoin a row and carry the actual comparison path across the move square.
module Construction.Update where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Move using (module At)

private
  variable
    i : Level

-- Keep both composites in the supplied square. No assumption on name paths.
slot : {A X : Set i} (α : A → X) (E : X → Set i) (D : A → Set i)
       (ε : (a : A) → D a → E (α a))
       {a b : A} {x y z : X} (c : a ≡ b)
       (short : α b ≡ x) (via : x ≡ y) (long : α a ≡ z) (C : z ≡ y) →
       long ∙ C ≡ ap α c ∙ short ∙ via → (u : D a) →
       tr E via (tr E short (ε b (tr D c u))) ≡
       tr E C (tr E long (ε a u))
slot α E D ε refl refl refl refl C refl u = refl

-- Pack pointwise tr along the chosen base path into a total path.
over-slots : {X Y : Set i} {I : Set} (ext : FunExt lzero i)
             (E : Y → Set i) (G : I → X → Y)
             {x y : X} (p : x ≡ y) (u : (t : I) → E (G t x)) (v : (t : I) → E (G t y)) →
             ((t : I) → tr E (ap (G t) p) (u t) ≡ v t) →
             _≡_ {A = Σ X (λ a → (t : I) → E (G t a))} (x , u) (y , v)
over-slots ext E G refl u v h = ap (λ z → _ , z) (funext ext h)

private
  fixed : {X : Set i} (B : X → Set i) (x : X) {u v : B x} (q : u ≡ v) →
          ap (fst {B = B}) (ap (λ z → x , z) q) ≡ refl
  fixed B x refl = refl

over-slots-fst : {X Y : Set i} {I : Set} (ext : FunExt lzero i)
                 (E : Y → Set i) (G : I → X → Y)
                 {x y : X} (p : x ≡ y) (u : (t : I) → E (G t x)) (v : (t : I) → E (G t y))
                 (h : (t : I) → tr E (ap (G t) p) (u t) ≡ v t) →
                 ap fst (over-slots ext E G p u v h) ≡ p
over-slots-fst ext E G refl u v h = fixed (λ a → ∀ t → E (G t a)) _ (funext ext h)

-- The restriction on names is independent of the raw bank and its move.
module Adjoin {i : Level} (σ : Nat → Nat) (A : Nat → Set i)
              (f : ∀ {d m} → Tag (σ d) (σ m) → A m → A d)
              (c : ∀ {d m} (s : Tag (σ d) (σ m)) (l : Tag (σ zero) (σ d)) (a : A m) →
                   f (s ∘ l) a ≡ f l (f s a))
              (D : A zero → Set i) where
  A⁺ : Nat → Set i
  A⁺ m = Σ (A (suc m)) λ a → (t : Tag (σ zero) (σ (suc m))) → D (f t a)

  f⁺ : ∀ {d m} → Tag (σ (suc d)) (σ (suc m)) → A⁺ m → A⁺ d
  f⁺ s u = f s (fst u) , λ l → tr D (c s l (fst u)) (snd u (s ∘ l))

module Update (i : Level) (σ : Nat → Nat) (b : At.Bank i σ) where
  open At i σ
  open Bank b
  open Raw b
  module Next = At i (λ m → σ (suc m))

  module Extend (E : L zero → Set i) (C : Table) where
    L⁺ : Nat → Set i
    L⁺ m = Σ (L (suc m)) λ x → (t : Tag (σ zero) (σ (suc m))) → E (F t x)

    F⁺ : ∀ {d m} → Tag (σ (suc d)) (σ (suc m)) → L⁺ m → L⁺ d
    F⁺ {d} {m} s u = F s (fst u) , λ l →
      tr E (C (row (suc m) (suc d) s l , fst u)) (snd u (s ∘ l))

    b⁺ : Next.Bank
    b⁺ = record { L = L⁺ ; F = F⁺ }

    -- Fix one name parameter and one new supply. Only the rows ending
    -- at the current support are needed to update the comparison.
    module Lift
      (A : Nat → Set i) (α : ∀ {m} → A m → L m)
      (f : ∀ {d m} → Tag (σ d) (σ m) → A m → A d)
      (ρ : ∀ {d m} (s : Tag (σ d) (σ m)) (a : A m) → α (f s a) ≡ F s (α a))
      (c : ∀ {d m} (s : Tag (σ d) (σ m)) (l : Tag (σ zero) (σ d)) (a : A m) →
           f (s ∘ l) a ≡ f l (f s a))
      (square : ∀ {d m} (s : Tag (σ d) (σ m)) (l : Tag (σ zero) (σ d)) (a : A m) →
                ρ (s ∘ l) a ∙ C (row m d s l , α a) ≡
                ap α (c s l a) ∙ ρ l (f s a) ∙ ap (F l) (ρ s a))
      (D : A zero → Set i) (ε : (a : A zero) → D a → E (α a)) where

      open Adjoin σ A f c D public

      α⁺ : ∀ {m} → A⁺ m → L⁺ m
      α⁺ u = α (fst u) , λ t → tr E (ρ t (fst u)) (ε (f t (fst u)) (snd u t))

      point : ∀ {d m} (s : Tag (σ (suc d)) (σ (suc m))) (u : A⁺ m)
              (l : Tag (σ zero) (σ (suc d))) →
              tr E (ap (F l) (ρ s (fst u))) (snd (α⁺ (f⁺ s u)) l) ≡
              snd (F⁺ s (α⁺ u)) l
      point {d} {m} s (a , z) l =
        slot α E D ε (c s l a) (ρ l (f s a)) (ap (F l) (ρ s a)) (ρ (s ∘ l) a)
             (C (row (suc m) (suc d) s l , α a)) (square s l a) (z (s ∘ l))

      ρ⁺ : FunExt lzero i → ∀ {d m} (s : Tag (σ (suc d)) (σ (suc m))) (u : A⁺ m) →
           α⁺ (f⁺ s u) ≡ F⁺ s (α⁺ u)
      ρ⁺ ext s u = over-slots ext E F (ρ s (fst u))
                     (snd (α⁺ (f⁺ s u))) (snd (F⁺ s (α⁺ u))) (point s u)

      ρ⁺-fst : (ext : FunExt lzero i) → ∀ {d m} (s : Tag (σ (suc d)) (σ (suc m)))
               (u : A⁺ m) → ap fst (ρ⁺ ext s u) ≡ ρ s (fst u)
      ρ⁺-fst ext s u = over-slots-fst ext E F (ρ s (fst u))
                         (snd (α⁺ (f⁺ s u))) (snd (F⁺ s (α⁺ u))) (point s u)
