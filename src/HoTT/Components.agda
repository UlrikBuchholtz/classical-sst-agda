{-# OPTIONS --without-K #-}

-- The set truncation has merely inhabited, connected fibres. Derive
-- effectiveness by extending the mere path predicate into the set of
-- small propositions, using large elimination without resizing.
module HoTT.Components where

open import HoTT.Logic
open import HoTT.Univalence

private variable i j : Level

postulate
  π₀ : Set i → Set i
  η : {X : Set i} → X → π₀ X
  components-set : {X : Set i} → IsSet (π₀ X)
  elim : {X : Set i} (P : π₀ X → Set j) → (∀ t → IsSet (P t)) →
         ((x : X) → P (η x)) → (t : π₀ X) → P t
  β : {X : Set i} (P : π₀ X → Set j) (s : ∀ t → IsSet (P t))
      (f : (x : X) → P (η x)) (x : X) → elim P s f (η x) ≡ f x

private
  module Props (i : Level) where
    Ω = Σ (Set i) IsProp

    unique : (A : Set i) → IsProp (IsProp A)
    unique A h k = fe λ x → fe λ y → Closure.prop-set h (h x y) (k x y)

    Both = λ (U V : Ω) → Σ (fst U → fst V) λ _ → fst V → fst U

    prop : (U V : Ω) → IsProp (Both U V)
    prop U V f g = Σ-path (fe λ x → snd V _ _) (fe λ y → snd U _ _)

    arrows : {U V : Ω} → U ≡ V → Both U V
    arrows refl = (λ x → x) , (λ x → x)

    glue : {U V : Ω} → Both U V → U ≡ V
    glue {U} {V} (f , g) = subtype unique (fst (fst (univalence e)))
      where
      e : fst U ≃ fst V
      e = equiv (iso f g (λ x → snd U _ _) (λ y → snd V _ _))

    set : IsSet Ω
    set = path-set (λ {U} {V} p → glue {U} {V} (arrows p))
                   (λ {U} {V} p q → ap (glue {U} {V}) (prop U V _ _))

module Components {i : Level} (X : Set i) where
  open Props i
  T = π₀ X
  Part = Fibre (η {X = X})

  inhabited : ∀ t → ∥ Part t ∥
  inhabited = elim (λ t → ∥ Part t ∥) (λ _ → Closure.prop-set squash) (λ x → ∣ (x , refl) ∣)

  effective : (x y : X) → η x ≡ η y → ∥ x ≡ y ∥
  effective x y p = tr fst (inv (read x) ∙ ap (elim P (λ _ → set) f) p ∙ read y) ∣ refl ∣
    where
    P = λ (_ : T) → Ω
    f = λ (z : X) → (∥ x ≡ z ∥ , squash)
    read : (z : X) → elim P (λ _ → set) f (η z) ≡ f z
    read z = β P (λ _ → set) f z

  connected : ∀ t (u v : Part t) → ∥ u ≡ v ∥
  connected t u v = map (subtype (λ _ → components-set) {u = u} {v = v})
    (effective (fst u) (fst v) (snd u ∙ inv (snd v)))
