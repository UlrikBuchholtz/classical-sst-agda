{-# OPTIONS --without-K #-}

-- Contractible colimits along the forward orbits make the projection
-- from the total colimit an equivalence.
module Supply.Orbits where

open import HoTT.ConePaths public
open import HoTT.ColimitCriterion using (module Criterion)
open import HoTT.Sets using (module Closure)

private
  rectangle : ∀ {i j} {A B : Set i} {Z : Set j} (k : isContr B) (t : A → B) (f : B → Z)
              {u v : A} {b c : B} (h : u ≡ v) (p : t u ≡ b) (q : t v ≡ c) (e : b ≡ c) →
              ap f p ∙ ap f e ≡ ap (λ x → f (t x)) h ∙ ap f q
  rectangle k t f refl refl q refl = ap (ap f) (Closure.prop-set (contr-path k) refl q)

  prefix : ∀ {j} {Z : Set j} {x y b c : Z} (p : x ≡ y)
           {q : y ≡ b} {s : y ≡ c} {r : b ≡ c} →
           s ≡ q ∙ r → p ∙ s ≡ (p ∙ q) ∙ r
  prefix refl e = e

  module Move {i j : Level} (S : Sequence i) (Z : Set j)
              (c : Seq.Cone S Z) (w : Cones.Witness S Z c) where
    open Cones S Z
    moved : {z : Z} → z ≡ fst w → Witness c
    moved {z} p = z , (λ r v → p ∙ fst (snd w) r v) ,
      λ r v → prefix p {q = fst (snd w) r v} {r = snd c r v} (snd (snd w) r v)

    return : {z : Z} (p : z ≡ fst w) → moved p ≡ w
    return refl = refl

    over : {z : Z} (p : z ≡ fst w) → ap fst (return p) ≡ p
    over refl = refl

module Orbit {i : Level} (S : Sequence i)
             (P : (n : ℕ) → fst S n → Set i)
             (a : ∀ n x → P n x → P (suc n) (snd S n x)) where
  private
    X = fst S
    m = snd S

  total : Sequence i
  total = (λ n → Σ (X n) (P n)) , λ n z → m n (fst z) , a n (fst z) (snd z)

  restrict : ∀ {j} {Z : Set j} → Seq.Cone S Z → Seq.Cone total Z
  restrict g = (λ n z → fst g n (fst z)) , λ n z → snd g n (fst z)

  -- Recursing on the length at the source gives the next orbit as tail.
  A : (n : ℕ) → X n → ℕ → Set i
  A n x zero = P n x
  A n x (suc r) = A (suc n) (m n x) r

  step : (n : ℕ) (x : X n) (r : ℕ) → A n x r → A n x (suc r)
  step n x zero = a n x
  step n x (suc r) = step (suc n) (m n x) r

  orbit : (n : ℕ) → X n → Sequence i
  orbit n x = A n x , step n x

  private
    module Read {j : Level} {Z : Set j} (f : Seq.Cone total Z) where
      value : ∀ n x r → A n x r → Z
      value n x zero v = fst f n (x , v)
      value n x (suc r) = value (suc n) (m n x) r

      glue : ∀ n x r v → value n x r v ≡ value n x (suc r) (step n x r v)
      glue n x zero v = snd f n (x , v)
      glue n x (suc r) = glue (suc n) (m n x) r

      along : ∀ n x → Seq.Cone (orbit n x) Z
      along n x = value n x , glue n x

      W : ∀ n → X n → Set (i ⊔ j)
      W n x = Cones.Witness (orbit n x) Z (along n x)

      tail : ∀ n x → W n x → W (suc n) (m n x)
      tail n x w = fst w , (λ r → fst (snd w) (suc r)) , λ r → snd (snd w) (suc r)

      head : ∀ n x (w : W n x) v → fst w ≡ fst f n (x , v)
      head n x w v = fst (snd w) zero v

      first-glue : ∀ n x (w : W n x) {w′ : W (suc n) (m n x)}
                   (p : tail n x w ≡ w′) v →
                   ap fst p ∙ head (suc n) (m n x) w′ (a n x v) ≡
                   head n x w v ∙ snd f n (x , v)
      first-glue n x w refl v = snd (snd w) zero v

    -- The witness for a pulled-back cone walks the original glues.
    -- Removing the head prefixes both fields of the next witness.
    module Pull {j : Level} {Z : Set j} (g : Seq.Cone S Z) where
      open Read (restrict g)

      walk : ∀ n x r v → fst g n x ≡ value n x r v
      walk n x zero v = refl
      walk n x (suc r) v = snd g n x ∙ walk (suc n) (m n x) r v

      square : ∀ n x r v →
               walk n x (suc r) (step n x r v) ≡ walk n x r v ∙ glue n x r v
      square n x zero v = right-unit (snd g n x)
      square n x (suc r) v = prefix (snd g n x)
        {q = walk (suc n) (m n x) r v} {r = glue (suc n) (m n x) r v}
        (square (suc n) (m n x) r v)

      canonical : ∀ n x → W n x
      canonical n x = fst g n x , walk n x , square n x

  module Given (k : ∀ n x → isContr (Seq.Colim (orbit n x))) where
    private
      module Extend {j : Level} {Z : Set j} (f : Seq.Cone total Z) where
        open Read f

        opaque
          unique : ∀ n x → isContr (W n x)
          unique n x = Cones.unique (orbit n x) Z (k n x) (along n x)

        chosen : ∀ n x → W n x
        chosen n x = fst (unique n x)

        shift : ∀ n x → tail n x (chosen n x) ≡ chosen (suc n) (m n x)
        shift n x = contr-path (unique (suc n) (m n x)) _ _

        extend : Seq.Cone S Z
        extend = (λ n x → fst (chosen n x)) , λ n x → ap fst (shift n x)

        section : restrict extend ≡ f
        section = Cones.match total Z (restrict extend) f
          (λ n z → head n (fst z) (chosen n (fst z)) (snd z))
          (λ n z → first-glue n (fst z) (chosen n (fst z)) (shift n (fst z)) (snd z))

      module Compare {j : Level} {Z : Set j} (g : Seq.Cone S Z) where
        open Read (restrict g)
        open Extend (restrict g)
        open Pull g

        module Shift (n : ℕ) (x : X n) =
          Move (orbit (suc n) (m n x)) Z (along (suc n) (m n x)) (canonical (suc n) (m n x))

        delete : ∀ n x → tail n x (canonical n x) ≡ canonical (suc n) (m n x)
        delete n x = Shift.return n x (snd g n x)

        compare : ∀ n x → canonical n x ≡ chosen n x
        compare n x = contr-path (unique n x) _ _

        compatible : ∀ n x →
                     snd g n x ∙ ap fst (compare (suc n) (m n x)) ≡
                     ap fst (compare n x) ∙ ap fst (shift n x)
        compatible n x =
          ap (λ p → p ∙ ap fst (compare (suc n) (m n x))) (inv (Shift.over n x (snd g n x))) ∙
          rectangle (unique (suc n) (m n x)) (tail n x) fst
            (compare n x) (delete n x) (shift n x) (compare (suc n) (m n x))

        retraction : g ≡ extend
        retraction = Cones.match S Z g extend (λ n x → ap fst (compare n x)) compatible

      rep : ∀ {j} (Z : Set j) → Iso (Seq.Colim S → Z) (Seq.Cone total Z)
      rep Z = Seq.up S then iso restrict Extend.extend (λ g → inv (Compare.retraction g)) Extend.section

    cone : Seq.Cone total (Seq.Colim S)
    cone = restrict (Seq.ι S , Seq.glue S)

    comparison : Iso (Seq.Colim total) (Seq.Colim S)
    comparison = Criterion.With.comparison total cone rep (λ _ → refl)

    generator : ∀ n z → to comparison (Seq.ι total n z) ≡ Seq.ι S n (fst z)
    generator n z = Seq.generator total cone n z

