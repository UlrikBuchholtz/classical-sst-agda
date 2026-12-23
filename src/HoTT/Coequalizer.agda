{-# OPTIONS --without-K #-}

-- Push out the fold A + A → A against [f,g]. Eliminating the auxiliary
-- value at each a composes the two dependent paths into one.
module HoTT.Coequalizer where

open import HoTT.Pushout public
open import Agda.Builtin.Bool using (Bool; false; true)

private
  module _ {a b : Level} {X : Set a} (P : X → Set b)
           {z x y : X} (p : z ≡ x) (q : z ≡ y) where
    Legs : P x → P y → Set b
    Legs u v = Σ (P z) λ w → Σ (tr P p w ≡ u) λ _ → tr P q w ≡ v

  merge : ∀ {a b} {X : Set a} (P : X → Set b) {z x y : X} (p : z ≡ x)
          (q : z ≡ y) (u : P x) (v : P y) →
          Iso (Legs P p q u v) (tr P (inv p ∙ q) u ≡ v)
  merge P refl refl u v = iso
    (λ { (_ , refl , h) → h }) (λ h → u , refl , h)
    (λ { (_ , refl , h) → refl }) (λ _ → refl)

  merge-apd : ∀ {a b} {X : Set a} {P : X → Set b} (s : (w : X) → P w)
              {z x y : X} (p : z ≡ x) (q : z ≡ y) →
              to (merge P p q (s x) (s y)) (s z , apd s p , apd s q) ≡ apd s (inv p ∙ q)
  merge-apd s refl refl = refl

module Parallel {a b : Level} {A : Set a} {B : Set b} (f g : A → B) where
  private
    End : Set a
    End = Σ A λ _ → Bool

    leg : End → B
    leg = λ { (x , false) → f x ; (x , true) → g x }

  module S = Span fst leg
  open S public using () renaming (PO to Coeq; inr to inc)

  rel : (x : A) → inc (f x) ≡ inc (g x)
  rel x = inv (S.glue (x , false)) ∙ S.glue (x , true)

  module Dep {d : Level} (P : Coeq → Set d) where
    private
      module D = S.Dep P
      Values = (y : B) → P (inc y)

      module _ (v : Values) where
        Data = (x : A) → Legs P (S.glue (x , false)) (S.glue (x , true)) (v (f x)) (v (g x))

        Links : ((x : A) → P (S.inl x)) → Set (a ⊔ d)
        Links u = (z : End) → tr P (S.glue z) (u (fst z)) ≡ v (leg z)

        unpack : Iso (Σ ((x : A) → P (S.inl x)) Links) Data
        unpack = iso
          (λ w x → fst w x , snd w (x , false) , snd w (x , true))
          (λ d → (λ x → fst (d x)) ,
            λ { (x , false) → fst (snd (d x)) ; (x , true) → snd (snd (d x)) })
          (λ w → ap (λ h → fst w , h) (fe λ { (x , false) → refl ; (x , true) → refl }))
          (λ _ → refl)

    Fork : Set (a ⊔ b ⊔ d)
    Fork = Σ Values λ v → (x : A) → tr P (rel x) (v (f x)) ≡ v (g x)

    restrict : ((z : Coeq) → P z) → Fork
    restrict s = (λ y → s (inc y)) , λ x → apd s (rel x)

    private
      chain : Iso ((z : Coeq) → P z) Fork
      chain = D.up then alongΣ λ v → unpack v then Π-iso λ x →
        merge P (S.glue (x , false)) (S.glue (x , true)) (v (f x)) (v (g x))

    up : Iso ((z : Coeq) → P z) Fork
    up = retarget chain restrict λ s →
      ap (λ h → fst (restrict s) , h)
         (fe λ x → merge-apd s (S.glue (x , false)) (S.glue (x , true)))
