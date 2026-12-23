{-# OPTIONS --without-K #-}

-- A cocone representing maps into every test type exhibits its vertex as
-- the colimit. The resulting comparison uses the standard recursor.
module HoTT.ColimitCriterion where

open import HoTT.Sequential public

module Criterion {i j : Level} (D : Sequence i) {X : Set j} where
  open Seq D

  post : ∀ {k} {Z : Set k} → Cone X → (X → Z) → Cone Z
  post c g = (λ n x → g (fst c n x)) , λ n x → ap g (snd c n x)

  private
    compose : ∀ {k} {Z : Set k} (g : X → Z) (f : Colim → X) {u v : Colim}
              (p : u ≡ v) → ap (λ z → g (f z)) p ≡ ap g (ap f p)
    compose g f refl = refl

    identity : {u v : X} (p : u ≡ v) → ap (λ z → z) p ≡ p
    identity refl = refl

  module With (c : Cone X)
              (rep : ∀ {k} (Z : Set k) → Iso (X → Z) (Cone Z))
              (law : ∀ {k} {Z : Set k} (g : X → Z) → to (rep Z) g ≡ post c g) where
    private
      pre : ∀ {k} {Z : Set k} (g : X → Z) →
            restrict (λ z → g (rec c z)) ≡ to (rep Z) g
      pre g =
        ap (λ h → fst (post (restrict (rec c)) g) , h)
           (fe λ n → fe λ x → compose g (rec c) (glue n x)) ∙
        ap (λ d → post d g) (β c) ∙ inv (law g)

      undo : X → Colim
      undo = back (rep Colim) (restrict (λ z → z))

      unit : (λ z → undo (rec c z)) ≡ (λ z → z)
      unit = reflect up (pre undo ∙ right (rep Colim) (restrict (λ z → z)))

      counit : (λ x → rec c (undo x)) ≡ (λ x → x)
      counit = reflect (rep X)
        (inv (pre (λ x → rec c (undo x))) ∙
         ap (λ h → restrict (λ z → rec c (h z))) unit ∙ β c ∙
         inv (law (λ x → x) ∙
              ap (λ h → fst c , h) (fe λ n → fe λ x → identity (snd c n x))))

    comparison : Iso Colim X
    comparison = iso (rec c) undo (happly unit) (happly counit)
