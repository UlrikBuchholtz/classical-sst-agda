{-# OPTIONS --without-K #-}

-- Diagonal criterion, after classical-sst/Base/Acyclic. Contractibility
-- of the suspension controls paths in targets of arbitrary universe level.
module HoTT.Acyclic where

open import HoTT.Suspension public

private
  fibre-fst : ∀ {i j} {X : Set i} (P : X → Set j) (x : X) →
              isEquiv (fst {B = P}) → isContr (P x)
  fibre-fst P x e = retract-contr (λ u → (x , u) , refl)
    (λ w → tr P (snd w) (snd (fst w))) (λ _ → refl) (e x)

  module Paths {i j : Level} (A : Set i) {Y : Set j} (y : Y) where
    C = Σ Y λ x → A → x ≡ y

    base : C
    base = y , λ _ → refl

    decode : (w : C) → base ≡ w → fst w ≡ y
    decode ._ refl = refl

    compute : (w : C) (p : base ≡ w) → (λ (_ : A) → decode w p) ≡ snd w
    compute ._ refl = refl

    module _ (c : isContr C) where
      descend : (x : Y) → (A → x ≡ y) → x ≡ y
      descend x m = decode (x , m) (contr-path c base (x , m))

      unit : (x : Y) (p : x ≡ y) → descend x (λ _ → p) ≡ p
      unit ._ refl = ap (decode base) (cancel (snd c base))

      diagonal : (x : Y) → Iso (x ≡ y) (A → x ≡ y)
      diagonal x = iso (λ p _ → p) (descend x) (unit x)
        (λ m → compute (x , m) (contr-path c base (x , m)))

module Acyclicity {i : Level} (A : Set i) where
  open Suspension A

  private
    module Evaluation {j : Level} (Y : Set j) (c : Acyclic A) where
      ev : Iso (Susp → Y) Y
      ev = iso (λ g → g south) (λ y _ → y) (λ g → fe λ s → ap g (contr-path c south s)) (λ _ → refl)

      -- Evaluation at south is first projection in the cocone presentation.
      projection : Iso (Cone Y) Y
      projection = retarget (reverse up then ev) fst λ w → ap fst (right up w)

      cones : (y : Y) → isContr (Σ Y (λ x → A → x ≡ y))
      cones y = fibre-fst (λ z → Σ Y λ x → A → x ≡ z) y (snd (equiv projection))

  diagonal : ∀ {j} {Y : Set j} → Acyclic A → (x y : Y) →
             isEquiv (λ (p : x ≡ y) (_ : A) → p)
  diagonal {Y = Y} c x y = snd (equiv (Paths.diagonal A y (Evaluation.cones Y c y) x))

  converse : isEquiv (λ (p : north ≡ south) (_ : A) → p) → Acyclic A
  converse e = contract (fst (fst (e merid))) (happly (snd (fst (e merid))))

acyclic-contr : ∀ {i} {A : Set i} → isContr A → Acyclic A
acyclic-contr {A = A} (a , c) = Suspension.contract A (merid a) (λ x → ap merid (c x))
  where open Suspension A
