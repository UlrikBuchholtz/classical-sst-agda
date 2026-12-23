{-# OPTIONS --without-K #-}

-- Classical assumptions at one level, after classical-sst/Hyp.
-- Both choice conclusions and the existence of each cover are mere.
module Classical.Choice where

open import HoTT.Logic
open import HoTT.Components using (module Components; components-set; η)

ACtype ACset Covers Classical : (i : Level) → Set (lsuc i)
ACtype i = (I : Set i) → IsSet I → (D : I → Set i) →
           (∀ x → ∥ D x ∥) → ∥ ((x : I) → D x) ∥
ACset i = (I : Set i) → IsSet I → (D : I → Set i) → (∀ x → IsSet (D x)) →
          (∀ x → ∥ D x ∥) → ∥ ((x : I) → D x) ∥
Covers i = (X : Set i) → ∥ (Σ (Set i) λ S → Σ (IsSet S) λ _ → Σ (S → X) Surjective) ∥
Classical i = Σ (ACset i) λ _ → Covers i

module _ {i : Level} where
  restrict : ACtype i → ACset i
  restrict ac I s D _ = ac I s D

  covers : ACtype i → Covers i
  covers ac X = map (λ σ → T , components-set , (λ t → fst (σ t)) , onto σ)
                    (ac T components-set Part inhabited)
    where
    open Components X
    onto : (σ : (t : T) → Part t) → Surjective (λ t → fst (σ t))
    onto σ x = map (λ p → η x , p) (effective (fst (σ (η x))) x (snd (σ (η x))))

  -- Cover the total space once. Its composite with fst has set fibres.
  combine : ACset i → Covers i → ACtype i
  combine ac sc I s D h = descend squash (λ { (S , t , f , o) → From.choose S t f o }) (sc (Σ I D))
    where
    module From (S : Set i) (t : IsSet S) (f : S → Σ I D) (onto : Surjective f) where
      F = Fibre (λ u → fst (f u))
      sets : ∀ x → IsSet (F x)
      sets x = Closure.setΣ _ t (λ _ → Closure.prop-set s)

      inhabited : ∀ x → ∥ F x ∥
      inhabited x = descend squash (λ d → map (λ w → fst w , ap fst (snd w)) (onto (x , d))) (h x)

      choose : ∥ ((x : I) → D x) ∥
      choose = map (λ σ x → tr D (snd (σ x)) (snd (f (fst (σ x))))) (ac I s F sets inhabited)

  private
    type-prop : IsProp (ACtype i)
    type-prop f g = fe λ _ → fe λ _ → fe λ _ → fe λ _ → squash _ _

    set-prop′ : IsProp (ACset i)
    set-prop′ f g = fe λ _ → fe λ _ → fe λ _ → fe λ _ → fe λ _ → squash _ _

    classical-prop : IsProp (Classical i)
    classical-prop u v = Σ-path (set-prop′ (fst u) (fst v)) (fe λ _ → squash _ _)

  hypotheses : ACtype i ≃ Classical i
  hypotheses = equiv (iso
    (λ ac → restrict ac , covers ac) (λ h → combine (fst h) (snd h))
    (λ _ → type-prop _ _) (λ _ → classical-prop _ _))

-- Diaconescu on the image of a pair in a small set. A section of the
-- two-point map decides equality of the endpoints. Eliminate its mere
-- existence only into the proposition that this equality is decidable.
module Diaconescu {i : Level} (ac : ACset i) (A : Set i) (s : IsSet A) (x y : A) where
  private
    Two = One i ⊎ One i
    f : Two → A
    f (inl _) = x
    f (inr _) = y

    dec : Discrete Two
    dec (inl _) (inl _) = inl refl
    dec (inl _) (inr _) = inr (λ ())
    dec (inr _) (inl _) = inr (λ ())
    dec (inr _) (inr _) = inl refl

    Image = Σ A λ a → ∥ Fibre f a ∥
    F = λ (a : Image) → Fibre f (fst a)

    image-set : IsSet Image
    image-set = Closure.setΣ _ s (λ _ → Closure.prop-set squash)

    sets : ∀ a → IsSet (F a)
    sets a = Closure.setΣ _ (set-⊎ one-set one-set) (λ _ → Closure.prop-set s)

    l r : Image
    l = x , ∣ (inl ⋆ , refl) ∣
    r = y , ∣ (inr ⋆ , refl) ∣

    section : ((a : Image) → F a) → Dec (x ≡ y)
    section σ = test (dec (fst (σ l)) (fst (σ r)))
      where
      test : Dec (fst (σ l) ≡ fst (σ r)) → Dec (x ≡ y)
      test (inl p) = inl (inv (snd (σ l)) ∙ ap f p ∙ snd (σ r))
      test (inr h) = inr (λ p → h (ap (λ a → fst (σ a)) (subtype (λ _ → squash) {u = l} {v = r} p)))

  decide : Dec (x ≡ y)
  decide = descend (dec-prop s) section (ac Image image-set F sets snd)

decide-sets : ∀ {i} → ACset i → DecideSets i
decide-sets ac = Diaconescu.decide ac
