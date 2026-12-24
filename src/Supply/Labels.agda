{-# OPTIONS --without-K #-}

-- Small sets labelled in a type Y, which may be larger, and the bijections
-- on their countable sums.
module Supply.Labels where

open import HoTT.Coproduct
open import HoTT.Counting
open import HoTT.SetProperties
open import HoTT.Truncation using (subtype)
open import HoTT.Univalence
open import HoTT.Reindex using (module Base)

module Labels (i : Level) {j : Level} (Y : Set j) where
  Raw = Σ (Set i) λ X → X → Y
  Lab = Σ Raw λ z → IsSet (fst z)

  carrier : Lab → Set i
  carrier A = fst (fst A)

  label : (A : Lab) → carrier A → Y
  label A = snd (fst A)

  private
    raw : {A : Set i} (f : A → Y) {B : Set i} (e : A ≃ B) (g : B → Y) →
          (∀ a → f a ≡ g (fst e a)) → _≡_ {A = Raw} (A , f) (B , g)
    raw {A} f {B} e = equiv-ind
      (λ Z d → (g : Z → Y) → (∀ a → f a ≡ g (fst d a)) → _≡_ {A = Raw} (A , f) (Z , g))
      (λ g h → ap (λ l → A , l) (fe h)) e

  labelled : (A B : Lab) (e : Iso (carrier A) (carrier B)) →
             (∀ a → label A a ≡ label B (to e a)) → A ≡ B
  labelled A B e h = subtype (λ _ → set-prop) {u = A} {v = B} (raw (label A) (equiv e) (label B) h)

  infixr 10 _⊕_
  _⊕_ : Lab → Lab → Lab
  A ⊕ B = ((carrier A ⊎ carrier B) , either (label A) (label B)) , set-⊎ (snd A) (snd B)

  private
    Copies = λ (X : Set i) → Σ ℕ λ _ → X

  copies : Lab → Lab
  copies A = (Copies (carrier A) , (λ z → label A (snd z))) , product-set set-ℕ (snd A)

  private
    shift : (X : Set i) → Iso (X ⊎ Copies X) (Copies X)
    shift X = iso
      (either (λ x → zero , x) (λ z → suc (fst z) , snd z))
      (λ { (zero , x) → inl x ; (suc n , x) → inr (n , x) })
      (λ { (inl x) → refl ; (inr z) → refl })
      (λ { (zero , x) → refl ; (suc n , x) → refl })

    alternate-copies : (X : Set i) → Iso (Copies X ⊎ Copies X) (Copies X)
    alternate-copies X = distribute then Base.reindex alternate (λ _ → X)
      where
      distribute : Iso (Copies X ⊎ Copies X) (Σ (ℕ ⊎ ℕ) λ _ → X)
      distribute = iso
        (either (λ z → inl (fst z) , snd z) (λ z → inr (fst z) , snd z))
        (λ { (inl n , x) → inl (n , x) ; (inr n , x) → inr (n , x) })
        (λ { (inl z) → refl ; (inr z) → refl })
        (λ { (inl n , x) → refl ; (inr n , x) → refl })

    diagonal-copies : (X : Set i) → Iso (Copies (Copies X)) (Copies X)
    diagonal-copies X = iso
      (λ { (n , m , x) → (n , m) , x }) (λ { ((n , m) , x) → n , m , x })
      (λ _ → refl) (λ _ → refl) then Base.reindex diagonals (λ _ → X)

  exchange : (A B : Lab) → A ⊕ B ≡ B ⊕ A
  exchange A B = labelled (A ⊕ B) (B ⊕ A) swap (λ { (inl x) → refl ; (inr x) → refl })

  associate : (A B C : Lab) → (A ⊕ B) ⊕ C ≡ A ⊕ (B ⊕ C)
  associate A B C = labelled ((A ⊕ B) ⊕ C) (A ⊕ (B ⊕ C)) regroup
    (λ { (inl (inl x)) → refl ; (inl (inr x)) → refl ; (inr x) → refl })

  insert : ∀ A → A ⊕ copies A ≡ copies A
  insert A = labelled (A ⊕ copies A) (copies A) (shift (carrier A)) (λ { (inl x) → refl ; (inr x) → refl })

  interleave : ∀ A → copies A ⊕ copies A ≡ copies A
  interleave A = labelled (copies A ⊕ copies A) (copies A)
    (alternate-copies (carrier A)) (λ { (inl x) → refl ; (inr x) → refl })

  flatten : ∀ A → copies (copies A) ≡ copies A
  flatten A = labelled (copies (copies A)) (copies A) (diagonal-copies (carrier A)) (λ _ → refl)
