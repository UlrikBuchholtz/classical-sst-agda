{-# OPTIONS --safe --without-K #-}

-- Masks cancel on the left and are distinguished by their vertices.
module Faces.Subselection where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Faces.Columns using (Tag; _∘_)
open import Faces.Finite using (Fin; first; next; _↪_; Injective)
open import Faces.Classification using (Ix; _≺_; Increasing; read; module Classification)

private
  variable
    i : Level
    m n p d : Nat

  absurd : {A : Set} → false ≡ true → A
  absurd ()

  irreflexive : (x y : Fin n) → x ≡ y → (x ≺ y) ≡ false
  irreflexive first .first refl = refl
  irreflexive (next x) .(next x) refl = irreflexive x x refl

  compare : (x y : Fin n) → ((x ≺ y) ≡ true → false ≡ true) →
            ((y ≺ x) ≡ true → false ≡ true) → x ≡ y
  compare first first l r = refl
  compare first (next y) l r = absurd (l refl)
  compare (next x) first l r = absurd (r refl)
  compare (next x) (next y) l r = ap next (compare x y l r)

  increasing-inj : (f : Fin m → Fin n) → Increasing f → Injective f
  increasing-inj f h x y e =
    compare x y (λ p → inv (irreflexive _ _ e) ∙ h x y p)
                (λ q → inv (irreflexive _ _ (inv e)) ∙ h y x q)

module Action (ext₀ : FunExt lzero lzero) where
  open Classification ext₀

  cancel : (s : Tag d m) → Injective (λ (l : Tag p d) → s ∘ l)
  cancel s l k e = by-read l k λ i →
    increasing-inj (read s) (strict s) _ _
      (inv (read-compose s l i) ∙ ap (λ t → read t i) e ∙ read-compose s k i)

  -- Restriction on the actual columns, including the proof field.
  select : {N : Set i} → Tag d m → Tag zero m ↪ N → Tag zero d ↪ N
  select s a = (λ t → fst a (s ∘ t)) , (λ l k e → cancel s l k (snd a _ _ e))

  private
    constant : (j : Ix d) → Increasing (λ (_ : Ix zero) → j)
    constant j first first ()

    vertex : Ix d → Tag zero d
    vertex j = write (λ _ → j) (constant j)

    entry : (s : Tag d m) (j : Ix d) → read (s ∘ vertex j) first ≡ read s j
    entry s j = read-compose s (vertex j) first ∙
                ap (read s) (happly (read-write (λ _ → j) (constant j)) first)

  by-vertices : (s r : Tag d m) → ((t : Tag zero d) → s ∘ t ≡ r ∘ t) → s ≡ r
  by-vertices s r e = by-read s r λ j →
    inv (entry s j) ∙ ap (λ t → read t first) (e (vertex j)) ∙ entry r j

  -- Reusable after adjoining new labels: it suffices to keep the
  -- previous vertex list and how its entries restrict.
  separate : {A N : Set i} (a : Tag zero m ↪ N) (v : A → Tag zero d ↪ N)
             (f : Tag d m → A) →
             ((s : Tag d m) (t : Tag zero d) → fst (v (f s)) t ≡ fst a (s ∘ t)) →
             Injective f
  separate a v f h s r e = by-vertices s r λ t →
    snd a _ _ (inv (h s t) ∙ ap (λ b → fst (v b) t) e ∙ h r t)
