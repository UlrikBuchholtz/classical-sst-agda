{-# OPTIONS --safe --without-K #-}

-- Use explicit quasi-inverses for computation, contractible fibres for ≃.
module HoTT.Equivalence where

open import HoTT.Paths public

private
  variable
    a b c : Level
    A : Set a
    B : Set b
    C : Set c

record Iso (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor iso
  field
    to : A → B
    back : B → A
    left : (x : A) → back (to x) ≡ x
    right : (y : B) → to (back y) ≡ y
open Iso public

Fibre : {A : Set a} {B : Set b} → (A → B) → B → Set (a ⊔ b)
Fibre {A = A} f y = Σ A λ x → f x ≡ y

reverse : Iso A B → Iso B A
reverse e = iso (back e) (to e) (right e) (left e)

infixr 9 _then_
_then_ : Iso A B → Iso B C → Iso A C
e then d = iso
  (λ x → to d (to e x)) (λ z → back e (back d z))
  (λ x → ap (back e) (left d (to e x)) ∙ left e x)
  (λ z → ap (to d) (right e (back d z)) ∙ right d z)

alongΣ : {D : A → Set b} {E : A → Set c} →
         ((x : A) → Iso (D x) (E x)) → Iso (Σ A D) (Σ A E)
alongΣ e = iso
  (λ x → fst x , to (e (fst x)) (snd x))
  (λ y → fst y , back (e (fst y)) (snd y))
  (λ x → ap (λ t → fst x , t) (left (e (fst x)) (snd x)))
  (λ y → ap (λ t → fst y , t) (right (e (fst y)) (snd y)))

alongΠ : {A : Set a} {D : A → Set b} {E : A → Set c} → FunExt a b → FunExt a c →
         ((x : A) → Iso (D x) (E x)) → Iso ((x : A) → D x) ((x : A) → E x)
alongΠ ext ext′ e = iso
  (λ f x → to (e x) (f x)) (λ g x → back (e x) (g x))
  (λ f → funext ext λ x → left (e x) (f x))
  (λ g → funext ext′ λ x → right (e x) (g x))

-- For families of propositions, maps in both directions suffice.
alongΣ-prop : (e : Iso A B) {P : A → Set c} {Q : B → Set c} →
              ((x : A) (u v : P x) → u ≡ v) → ((y : B) (u v : Q y) → u ≡ v) →
              ((x : A) → P x → Q (to e x)) → ((x : A) → Q (to e x) → P x) →
              Iso (Σ A P) (Σ B Q)
alongΣ-prop e {P} {Q} pp qq f g = iso
  (λ { (x , u) → to e x , f x u })
  (λ { (y , v) → back e y , g (back e y) (tr Q (inv (right e y)) v) })
  (λ { (x , u) → Σ-path (left e x) (pp _ _ _) })
  (λ { (y , v) → Σ-path (right e y) (qq _ _ _) })

reflect : (e : Iso A B) {x y : A} → to e x ≡ to e y → x ≡ y
reflect e {x} {y} p = inv (left e x) ∙ ap (back e) p ∙ left e y

retarget : (e : Iso A B) (f : A → B) → ((x : A) → to e x ≡ f x) → Iso A B
retarget e f h = iso f (back e)
  (λ x → ap (back e) (inv (h x)) ∙ left e x)
  (λ y → inv (h (back e y)) ∙ right e y)

isEquiv : {A : Set a} {B : Set b} → (A → B) → Set (a ⊔ b)
isEquiv f = ∀ y → isContr (Fibre f y)

infix 4 _≃_
_≃_ : (A : Set a) (B : Set b) → Set (a ⊔ b)
A ≃ B = Σ (A → B) isEquiv

private
  -- For f with inverse g, fib(f,y) retracts off fib(gf,gy).
  based : {x y z : A} (p : x ≡ y) (q : x ≡ z) → p ∙ (inv p ∙ q) ≡ q
  based refl q = refl

  slide : (h : A → A) (l : (x : A) → h x ≡ x) {x y : A} (p : x ≡ y) →
          _≡_ {A = Fibre h y} (x , l x ∙ p) (y , l y)
  slide h l {x} refl = ap (λ q → x , q) (right-unit (l x))

  id-fibre : (h : A → A) → ((x : A) → h x ≡ x) → (y : A) →
             isContr (Fibre h y)
  id-fibre h l y = (y , l y) , λ { (x , p) →
    inv (ap (λ q → x , q) (inv (based (l x) p)) ∙ slide h l (inv (l x) ∙ p)) }

  module Fibres (e : Iso A B) where
    open Iso e renaming (to to f; back to g; right to r; left to l)

    pull : {y : B} → Fibre (λ x → g (f x)) (g y) → Fibre f y
    pull {y} (x , p) = x , inv (r (f x)) ∙ (ap f p ∙ r y)

    section : {y : B} (w : Fibre f y) → pull {y} (fst w , ap g (snd w)) ≡ w
    section (x , refl) = ap (λ q → x , q) (cancel (r (f x)))

    contract : isEquiv f
    contract y = retract-contr (λ w → fst w , ap g (snd w)) (pull {y})
      section (id-fibre (λ x → g (f x)) l (g y))

-- Recentring preserves the chosen inverse and its right law by conversion.
equiv : Iso A B → A ≃ B
equiv e = to e , λ y →
  (back e y , right e y) , contr-path (Fibres.contract e y) (back e y , right e y)

asIso : A ≃ B → Iso A B
asIso (f , c) = iso f (λ y → fst (fst (c y)))
  (λ x → ap fst (snd (c (f x)) (x , refl))) (λ y → snd (fst (c y)))
