{-# OPTIONS --safe --without-K #-}

-- Path conventions shared with the safe iteration.
module HoTT.Paths where

open import Agda.Primitive public using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Equality public using (_≡_; refl)
open import Agda.Builtin.Sigma public using (Σ; _,_; fst; snd)

private
  variable
    a b : Level
    A : Set a
    B : Set b

infixl 30 _∙_
_∙_ : {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

inv : {x y : A} → x ≡ y → y ≡ x
inv refl = refl

ap : (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl

tr : (P : A → Set b) {x y : A} → x ≡ y → P x → P y
tr P refl u = u

happly : {P : A → Set b} {f g : (x : A) → P x} →
         f ≡ g → (x : A) → f x ≡ g x
happly refl x = refl

isContr : Set a → Set a
isContr X = Σ X λ x → (y : X) → x ≡ y

FunExt : (a b : Level) → Set (lsuc (a ⊔ b))
FunExt a b =
  {A : Set a} {D : A → Set b} {f g : (u : A) → D u}
  (h : (u : A) → f u ≡ g u) → Σ (f ≡ g) λ p → happly p ≡ h

funext : FunExt a b → {A : Set a} {P : A → Set b} {f g : (x : A) → P x} →
         ((x : A) → f x ≡ g x) → f ≡ g
funext ext h = fst (ext h)

apd : {P : A → Set b} (s : (x : A) → P x) {x y : A} (p : x ≡ y) →
      tr P p (s x) ≡ s y
apd s refl = refl

Σ-path : {P : A → Set b} {u v : Σ A P} (p : fst u ≡ fst v) →
         tr P p (snd u) ≡ snd v → u ≡ v
Σ-path refl refl = refl

lift : (P : A → Set b) {x y : A} (p : x ≡ y) (u : P x) →
       _≡_ {A = Σ A P} (x , u) (y , tr P p u)
lift P refl u = refl

cancel : {x y : A} (p : x ≡ y) → inv p ∙ p ≡ refl
cancel refl = refl

right-unit : {x y : A} (p : x ≡ y) → p ∙ refl ≡ p
right-unit refl = refl

contr-path : isContr A → (x y : A) → x ≡ y
contr-path c x y = inv (snd c x) ∙ snd c y

retract-contr : (s : A → B) (r : B → A) → ((x : A) → r (s x) ≡ x) →
                isContr B → isContr A
retract-contr s r h c = r (fst c) , λ x → ap r (snd c (s x)) ∙ h x
