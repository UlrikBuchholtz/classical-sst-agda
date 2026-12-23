{-# OPTIONS --safe --without-K #-}

-- Pointwise reflection for the supplied section of happly.
module HoTT.Sections where

open import HoTT.Paths
open import HoTT.Equivalence using (Iso; iso)

-- FunExt only specifies a section of happly. Correct its value on
-- reflexivity before using path induction to obtain a left inverse.
module Sections {a b : Level} (ext : FunExt a b) {I : Set a} {D : I → Set b} where
  private
    norm : {f g : (i : I) → D i} → ((i : I) → f i ≡ g i) → f ≡ g
    norm {f} h = inv (funext ext {f = f} {g = f} (λ _ → refl)) ∙ funext ext h

    retract : {f g : (i : I) → D i} (p : f ≡ g) → norm (happly p) ≡ p
    retract {f} refl = cancel (funext ext {f = f} {g = f} (λ _ → refl))

  reflect : {f g : (i : I) → D i} (p q : f ≡ g) →
            ((i : I) → happly p i ≡ happly q i) → p ≡ q
  reflect p q h = inv (retract p) ∙ ap norm (funext ext h) ∙ retract q

module _ {a b : Level} {I : Set a} {D : I → Set b} where
  at-ext : (ext : FunExt a b) {f g : (i : I) → D i}
           (h : (i : I) → f i ≡ g i) (i : I) → happly (funext ext h) i ≡ h i
  at-ext ext h i = happly (snd (ext h)) i

  path-iso : FunExt a b → {f g : (i : I) → D i} →
             Iso (f ≡ g) ((i : I) → f i ≡ g i)
  path-iso ext = iso happly (funext ext) (λ p → Sections.reflect ext _ p (at-ext ext (happly p))) (λ h → snd (ext h))
