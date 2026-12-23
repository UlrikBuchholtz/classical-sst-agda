{-# OPTIONS --without-K #-}

-- Paths between sequential cocones, including the commuting squares.
module HoTT.ConePaths where

open import HoTT.Sequential public
open import HoTT.Fibres using (module Detect)
open import HoTT.Reindex using (module Base; change)

private
  module _ {i : Level} {A : Set i} (P : A → Set i) (x y : Σ A P) where
    open Detect P
    Code = Σ (fst x ≡ fst y) λ p → tr P p (snd x) ≡ snd y

    compute : (c : Code) → (ap fst (pack (fst c) (snd c)) , unpack (pack (fst c) (snd c))) ≡ c
    compute (refl , refl) = refl

    split : Iso (x ≡ y) Code
    split = iso (λ p → ap fst p , unpack p) (λ c → pack (fst c) (snd c)) section compute

module Cones {i j : Level} (D : Sequence i) (Z : Set j) where
  open Seq D
  private
    V = (n : ℕ) → fst D n → Z
    L : V → Set (i ⊔ j)
    L f = (n : ℕ) (x : fst D n) → f n x ≡ f (suc n) (snd D n x)

  point : Z → Cone Z
  point z = (λ _ _ → z) , λ _ _ → refl

  module _ (c d : Cone Z) where
    Paths = (n : ℕ) (x : fst D n) → fst c n x ≡ fst d n x
    Squares : Paths → Set (i ⊔ j)
    Squares h = ∀ n x → snd c n x ∙ h (suc n) (snd D n x) ≡ h n x ∙ snd d n x

    private
      values : Iso (fst c ≡ fst d) Paths
      values = path-Π then Π-iso (λ _ → path-Π)

      links : (p : fst c ≡ fst d) → Iso (tr L p (snd c) ≡ snd d) (Squares (to values p))
      links refl = path-Π then Π-iso λ n → path-Π then Π-iso λ x →
        change (λ p → p ≡ snd d n x) (inv (right-unit _))

    paths : Iso (c ≡ d) (Σ Paths Squares)
    paths = split L c d then alongΣ links then Base.reindex values Squares

    match : (h : Paths) → Squares h → c ≡ d
    match h q = back paths (h , q)

  private
    constant-ap′ : (z : Z) {x y : Colim} (p : x ≡ y) → ap (λ _ → z) p ≡ refl
    constant-ap′ z refl = refl

  constant : (z : Z) → restrict (λ _ → z) ≡ point z
  constant z = ap (λ h → (λ _ _ → z) , h) (fe λ n → fe λ x → constant-ap′ z (glue n x))

  constants : isContr Colim → Iso Z (Cone Z)
  constants k = retarget
    (iso (λ z _ → z) (λ f → f (fst k)) (λ _ → refl) (λ f → fe λ x → ap f (snd k x)) then up)
    point constant

  Witness : Cone Z → Set (i ⊔ j)
  Witness c = Σ Z λ z → Σ (Paths (point z) c) (Squares (point z) c)

  unique : isContr Colim → (c : Cone Z) → isContr (Witness c)
  unique k c = retract-contr (back e) (to e) (right e) (snd (equiv (constants k)) c)
    where
    e : Iso (Fibre point c) (Witness c)
    e = alongΣ λ z → paths (point z) c
