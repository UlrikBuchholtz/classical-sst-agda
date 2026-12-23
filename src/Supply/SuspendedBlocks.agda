{-# OPTIONS --without-K #-}

-- The suspended-null variant of the block criterion. Transport along
-- the entire suspension cocone equation accounts for both pole paths.
module Supply.SuspendedBlocks where

open import Supply.Blocks
open import HoTT.Acyclic using (Acyclic; module Acyclicity; module Suspension)

module _ {i j : Level} {A : Set i} {B : Set j} (f : A → B) where
  private
    module U = Suspension A
    module V = Suspension B
    cone : U.Cone V.Susp
    cone = V.south , V.north , λ x → V.merid (f x)

  suspended : U.Susp → V.Susp
  suspended = back U.up cone

  private
    same : {x y : U.Susp} (z : V.Susp) (p : x ≡ y) → ap (λ _ → z) p ≡ refl
    same z refl = refl

  meridians : Null suspended → ∀ u v → V.merid (f u) ≡ V.merid (f v)
  meridians (z , h) u v = tr test equation (same z (U.merid u) ∙ inv (same z (U.merid v)))
    where
    test = λ (c : U.Cone V.Susp) → snd (snd c) u ≡ snd (snd c) v
    equation : U.restrict (λ _ → z) ≡ cone
    equation = ap U.restrict (inv (fe h)) ∙ right U.up cone

  read : ∀ {k} {Z : Set k} {x y : Z} → Null suspended →
         (g : B → x ≡ y) → ∀ u v → g (f u) ≡ g (f v)
  read {Z = Z} {x} {y} h g u v = tr test (right V.up c) (ap (ap (back V.up c)) (meridians h u v))
    where
    test = λ (c : V.Cone Z) → snd (snd c) (f u) ≡ snd (snd c) (f v)
    c : V.Cone Z
    c = y , x , g

module Positive {i : Level} (D : Sequence i) (extra : ℕ → ℕ) (a : fst D zero) where
  open Blocks D extra
  open Seq D

  module Given (null : ∀ n → Null (suspended (act (block n)))) where
    path-diagonal : ∀ {j} {Z : Set j} (x y : Z) → isEquiv (λ (p : x ≡ y) (_ : Colim) → p)
    path-diagonal x y = Diagonal.diagonal (x ≡ y) a (λ n g b x → read (act (block n)) (null n) g x b)

    acyclic-colimit : Acyclic Colim
    acyclic-colimit = Acyclicity.converse Colim
      (path-diagonal (Suspension.north Colim) (Suspension.south Colim))
