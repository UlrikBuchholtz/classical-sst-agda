{-# OPTIONS --safe --without-K #-}

-- The iteration tests a possibly large placement type against small path
-- types. Adequacy requires the constant map to have contractible fibres.
module Construction.Adequacy where

open import HoTT.Equivalence

private
  variable
    i j k : Level

AdequateAt : (i : Level) → Set j → Set (lsuc i ⊔ j)
AdequateAt i P = (X : Set i) (x y : X) → isEquiv (λ (q : x ≡ y) (_ : P) → q)

private
  constants : {P : Set j} → AdequateAt i P → {X : Set i} →
              (x y : X) → Iso (x ≡ y) (P → x ≡ y)
  constants a {X} x y = asIso ((λ q _ → q) , a X x y)

  uncurry : {P : Set j} {D : P → Set k} {Z : Set i} →
            Iso ((p : P) → D p → Z) (Σ P D → Z)
  uncurry = iso (λ f w → f (fst w) (snd w)) (λ g p d → g (p , d)) (λ _ → refl) (λ _ → refl)

-- Currying is judgmentally invertible by Σ-η. Both uses of function
-- extensionality therefore have the base as domain.
sum : {P : Set j} {D : P → Set k} → FunExt j i → FunExt j (i ⊔ k) →
      AdequateAt i P → ((p : P) → AdequateAt i (D p)) → AdequateAt i (Σ P D)
sum ext extD a d X x y = snd (equiv
  (constants a x y then alongΠ ext extD (λ p → constants (d p) x y) then uncurry))

contractible : {P : Set j} → FunExt j i → isContr P → AdequateAt i P
contractible ext c X x y = snd (equiv
  (iso (λ q _ → q) (λ u → u (fst c))
       (λ _ → refl) (λ u → funext ext λ z → ap u (snd c z))))

module Retract {P : Set j} {Q : Set k} (ext : FunExt k i)
               (r : P → Q) (s : Q → P) (h : (q : Q) → r (s q) ≡ q) where
  adequate : AdequateAt i P → AdequateAt i Q
  adequate a X x y =
    let e = constants a x y
    in snd (equiv (iso (λ q _ → q) (λ u → back e (λ p → u (r p))) (left e)
      (λ u → ap (λ v q → v (s q)) (right e (λ p → u (r p))) ∙
              funext ext (λ q → ap u (h q)))))

alongIso : {P : Set j} {Q : Set k} → FunExt j i → Iso P Q → AdequateAt i Q → AdequateAt i P
alongIso ext e = Retract.adequate ext (back e) (to e) (left e)

Adequate : Set (lsuc i) → Set (lsuc i)
Adequate {i} P = AdequateAt i P
