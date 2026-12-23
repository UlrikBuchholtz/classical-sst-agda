{-# OPTIONS --without-K #-}

-- A levelwise equivalence commuting with transitions up to specified paths
-- induces an equivalence of colimits, with the indicated action on stages.
module HoTT.Invariance where

open import HoTT.ColimitCriterion public
open import HoTT.Reindex using (module Base)

private
  append : ∀ {i} {A : Set i} {x y z : A} (p : y ≡ z) → Iso (x ≡ y) (x ≡ z)
  append refl = iso (λ q → q) (λ q → q) (λ _ → refl) (λ _ → refl)

  paste : ∀ {i j k} {A : Set i} {B : Set j} {C : Set k}
          (f : A → B) (g : B → C) {x : B} {y z : A} (p : x ≡ f y) (q : y ≡ z) →
          to (append (ap (λ u → g (f u)) q)) (ap g p) ≡ ap g (p ∙ ap f q)
  paste f g refl refl = refl

module Change {i j : Level} (D : Sequence i) (E : Sequence j)
              (e : (n : ℕ) → Iso (fst D n) (fst E n))
              (h : (n : ℕ) (x : fst D n) →
                   snd E n (to (e n) x) ≡ to (e (suc n)) (snd D n x)) where
  open Seq E using (Colim; ι; glue)
  cone : Seq.Cone D Colim
  cone = (λ n x → ι n (to (e n) x)) , λ n x → glue n (to (e n) x) ∙ ap (ι (suc n)) (h n x)

  private
    module Test {k : Level} (Z : Set k) where
      V = (n : ℕ) → fst D n → Z
      W = (n : ℕ) → fst E n → Z

      Links : V → Set (i ⊔ k)
      Links v = (n : ℕ) (x : fst D n) → v n x ≡ v (suc n) (snd D n x)

      values : Iso W V
      values = Π-iso λ n → Base.sections (e n) (λ _ → Z) ext ext

      links : (w : W) → Iso ((n : ℕ) (y : fst E n) → w n y ≡ w (suc n) (snd E n y))
                             (Links (to values w))
      links w = Π-iso λ n →
        Base.sections (e n) (λ y → w n y ≡ w (suc n) (snd E n y)) ext ext then
        Π-iso λ x → append (ap (w (suc n)) (h n x))

      chain : Iso (Colim → Z) (Seq.Cone D Z)
      chain = Seq.up E then alongΣ links then Base.reindex values Links

    law : ∀ {k} {Z : Set k} (g : Colim → Z) →
          to (Test.chain Z) g ≡ Criterion.post D cone g
    law g = ap (λ k → fst (Criterion.post D cone g) , k)
      (fe λ n → fe λ x → paste (ι (suc n)) g (glue n (to (e n) x)) (h n x))

  comparison : Seq.Colim D ≃ Colim
  comparison = equiv (Criterion.With.comparison D cone Test.chain law)

  generator : (n : ℕ) (x : fst D n) →
              fst comparison (Seq.ι D n x) ≡ ι n (to (e n) x)
  generator n x = Seq.generator D cone n x
