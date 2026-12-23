{-# OPTIONS --without-K #-}

-- Uniform nullity after postcomposition makes every cocone constant.
-- For the criterion see agda-unimath, synthetic-homotopy-theory.commutator-towers.
-- Rotate the two maps defining the fixed point type to reduce to the
-- limit of a constant sequence.
module Supply.NullTransitions where

open import HoTT.ConePaths public
open import HoTT.Reindex using (change)
open import Agda.Builtin.Unit using (⊤; tt)

private
  variable
    i j : Level

  Fix : {A : Set i} → (A → A) → Set i
  Fix {A = A} f = Σ A λ x → x ≡ f x

  -- After a round trip the base moves along p and the loop along ap.
  move : {A : Set i} (f : A → A) {x y : A} (p : x ≡ y) (q : y ≡ f x) →
         tr (λ z → z ≡ f z) p (p ∙ q) ≡ q ∙ ap f p
  move f refl q = inv (right-unit q)

  module Rotation {i j : Level} {A : Set i} {B : Set j} (f : A → B) (g : B → A) where
    act : Fix (λ x → g (f x)) → Fix (λ y → f (g y))
    act (x , p) = f x , ap f p

    law : (w : Fix (λ x → g (f x))) →
          _≡_ {A = Fix (λ x → g (f x))} (g (fst (act w)) , ap g (snd (act w))) w
    law (x , p) = inv (Σ-path p
      (ap (tr (λ z → z ≡ g (f z)) p) (inv (right-unit p)) ∙
       move (λ a → g (f a)) p refl ∙ inv (turn p)))
      where
      turn : {u v : A} (q : u ≡ v) → ap g (ap f q) ≡ ap (λ a → g (f a)) q
      turn refl = refl

  module Limit {j : Level} (Z : Set j) where
    D : Sequence lzero
    D = (λ _ → ⊤) , λ _ x → x

    L = Σ (ℕ → Z) λ z → ∀ n → z n ≡ z (suc n)

    pack : Iso L (Seq.Cone D Z)
    pack = iso (λ c → (λ n _ → fst c n) , λ n _ → snd c n)
               (λ c → (λ n → fst c n tt) , λ n → snd c n tt) (λ _ → refl) (λ _ → refl)

    module _ (c : L) where
      h : ∀ n → fst c zero ≡ fst c n
      h zero = refl
      h (suc n) = h n ∙ snd c n

      same : ((λ _ → fst c zero) , (λ _ → refl)) ≡ c
      same = reflect pack (Cones.match D Z (Cones.point D Z (fst c zero)) (to pack c)
        (λ n _ → h n) (λ _ _ → refl))

    evaluate : Iso (Fix {A = ℕ → Z} (λ z n → z (suc n))) Z
    evaluate = alongΣ (λ _ → path-Π) then
      iso (λ c → fst c zero) (λ z → (λ _ → z) , λ _ → refl) same (λ _ → refl)

module Uniform {i j : Level} (D : Sequence i) (Z : Set j)
               (a : ∀ n → fst D (suc n))
               (ν : ∀ n (g : fst D (suc n) → Z) x → g (snd D n x) ≡ g (a n)) where
  open Seq D
  open Cones D Z
  private
    V = (n : ℕ) → fst D n → Z
    eval : V → ℕ → Z
    eval f n = f (suc n) (a n)

    const : (ℕ → Z) → V
    const z n x = z n

    rotate : Iso (Fix (λ f → const (eval f))) (Fix (λ z → eval (const z)))
    rotate = iso (Rotation.act eval const) (Rotation.act const eval)
                 (Rotation.law eval const) (Rotation.law const eval)

    reduce : Iso (Cone Z) Z
    reduce =
      alongΣ (λ f → Π-iso (λ n →
        Π-iso (λ x → change (λ z → f n x ≡ z) (ν n (f (suc n)) x)) then
        reverse path-Π) then reverse path-Π) then
      rotate then Limit.evaluate Z

  constants-iso : Iso Z (Cone Z)
  constants-iso = iso point (to reduce) (λ _ → refl) (λ c → reflect reduce refl)

Null : {A : Set i} {B : Set j} → (A → B) → Set (i ⊔ j)
Null {A = A} {B = B} f = Σ B λ z → (x : A) → f x ≡ z

contract : (D : Sequence i) → (∀ n → Null (snd D n)) → isContr (Seq.Colim D)
contract D null = c , happly (reflect up (Cones.constant D Colim c ∙ right e (restrict (λ x → x))))
  where
  open Seq D
  e : Iso Colim (Cone Colim)
  e = Uniform.constants-iso D Colim (λ n → fst (null n)) (λ n g x → ap g (snd (null n) x))

  c : Colim
  c = back e (restrict (λ x → x))

