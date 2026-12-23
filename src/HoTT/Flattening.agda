{-# OPTIONS --without-K #-}

-- The direct mapping-space argument of classical-sst/Base/Flattening,
-- for an arbitrary family on the colimit. Path induction replaces the
-- computation of cubical paths over univalence.
module HoTT.Flattening where

open import HoTT.ColimitCriterion public

module Total {i j : Level} (D : Sequence i) (P : Seq.Colim D → Set j) where
  open Seq D hiding (generator)
  private
    A = fst D
    t = snd D
    X = Σ Colim P

  diagram : Sequence (i ⊔ j)
  diagram = (λ n → Σ (A n) (λ x → P (ι n x))) , λ n w → t n (fst w) , tr P (glue n (fst w)) (snd w)

  cone : Seq.Cone diagram X
  cone = (λ n w → ι n (fst w) , snd w) , λ n w → lift P (glue n (fst w)) (snd w)

  private
    module Test {k : Level} (Z : Set k) where
      over : {x y : Colim} (p : x ≡ y) (f : P x → Z) (g : P y → Z) →
             Iso (tr (λ z → P z → Z) p f ≡ g) ((u : P x) → f u ≡ g (tr P p u))
      over refl f g = path-Π

      action : (F : X → Z) {x y : Colim} (p : x ≡ y) (u : P x) →
               to (over p (λ v → F (x , v)) (λ v → F (y , v)))
                  (apd (λ z v → F (z , v)) p) u ≡ ap F (lift P p u)
      action F refl u = refl

      Hom : Set (i ⊔ j ⊔ k)
      Hom = Σ ((n : ℕ) (x : A n) → P (ι n x) → Z) λ s →
            (n : ℕ) (x : A n) (u : P (ι n x)) →
            s n x u ≡ s (suc n) (t n x) (tr P (glue n x) u)

      curry : Iso (X → Z) ((x : Colim) → P x → Z)
      curry = iso (λ F z v → F (z , v)) (λ G w → G (fst w) (snd w)) (λ _ → refl) (λ _ → refl)

      homotopies : Iso (DCone (λ z → P z → Z)) Hom
      homotopies = alongΣ λ s → Π-iso λ n → Π-iso λ x → over (glue n x) (s n x) (s (suc n) (t n x))

      uncurry : Iso Hom (Seq.Cone diagram Z)
      uncurry = iso
        (λ c → (λ n w → fst c n (fst w) (snd w)) , λ n w → snd c n (fst w) (snd w))
        (λ c → (λ n x u → fst c n (x , u)) , λ n x u → snd c n (x , u))
        (λ _ → refl) (λ _ → refl)

      chain : Iso (X → Z) (Seq.Cone diagram Z)
      chain = curry then dependent (λ z → P z → Z) then homotopies then uncurry

    law : ∀ {k} {Z : Set k} (F : X → Z) →
          to (Test.chain Z) F ≡ Criterion.post diagram cone F
    law {Z = Z} F = ap (λ h → fst (Criterion.post diagram cone F) , h)
      (fe λ n → fe λ w → Test.action Z F (glue n (fst w)) (snd w))

  flatten : Seq.Colim diagram ≃ X
  flatten = equiv (Criterion.With.comparison diagram cone Test.chain law)

  generator : (n : ℕ) (x : A n) (u : P (ι n x)) →
              fst flatten (Seq.ι diagram n (x , u)) ≡ (ι n x , u)
  generator n x u = Seq.generator diagram cone n (x , u)
