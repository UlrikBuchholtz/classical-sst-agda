{-# OPTIONS --safe --without-K #-}

-- Disjoint sums with summands at independent levels.
module HoTT.Coproduct where

open import HoTT.Equivalence public
open import HoTT.Sets using (IsSet)

infixr 5 _⊎_
data _⊎_ {i j : Level} (A : Set i) (B : Set j) : Set (i ⊔ j) where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

module _ {i j : Level} {A : Set i} {B : Set j} where
  either : ∀ {k} {C : Set k} → (A → C) → (B → C) → A ⊎ B → C
  either f g (inl x) = f x
  either f g (inr y) = g y

  inl-inj : {x y : A} → inl {B = B} x ≡ inl y → x ≡ y
  inl-inj {x} p = ap (either (λ y → y) (λ _ → x)) p

  inr-inj : {x y : B} → inr {A = A} x ≡ inr y → x ≡ y
  inr-inj {x} p = ap (either (λ _ → x) (λ y → y)) p

  private
    rebuild : {u v : A ⊎ B} → u ≡ v → u ≡ v
    rebuild {inl x} {inl y} p = ap inl (inl-inj p)
    rebuild {inr x} {inr y} p = ap inr (inr-inj p)
    rebuild {inl x} {inr y} p = p
    rebuild {inr x} {inl y} p = p

    compute : {u v : A ⊎ B} (p : u ≡ v) → p ≡ rebuild p
    compute {inl x} refl = refl
    compute {inr y} refl = refl

  set-⊎ : IsSet A → IsSet B → IsSet (A ⊎ B)
  set-⊎ s t {inl x} refl q = ap (ap inl) (s refl (inl-inj q)) ∙ inv (compute q)
  set-⊎ s t {inr y} refl q = ap (ap inr) (t refl (inr-inj q)) ∙ inv (compute q)

module _ {i j : Level} {A : Set i} {B : Set j} where
  swap : Iso (A ⊎ B) (B ⊎ A)
  swap = iso (either inr inl) (either inr inl)
    (λ { (inl x) → refl ; (inr y) → refl }) (λ { (inl y) → refl ; (inr x) → refl })

  regroup : ∀ {k} {C : Set k} → Iso ((A ⊎ B) ⊎ C) (A ⊎ (B ⊎ C))
  regroup = iso
    (either (either inl (λ y → inr (inl y))) (λ z → inr (inr z)))
    (either (λ x → inl (inl x)) (either (λ y → inl (inr y)) inr))
    (λ { (inl (inl x)) → refl ; (inl (inr y)) → refl ; (inr z) → refl })
    (λ { (inl x) → refl ; (inr (inl y)) → refl ; (inr (inr z)) → refl })

