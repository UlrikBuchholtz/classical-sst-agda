{-# OPTIONS --without-K #-}

-- Factor path-valued readings of a transition through the reduced
-- diagonal. The single and double tests differ only in the last loop
-- calculation.
module Supply.BinaryDiagonal where

open import HoTT.Join
open import Agda.Builtin.Unit using (⊤; tt)

private
  variable
    i : Level

  both : {A B C : Set i} (f : A → B → C) {x y : A} {u v : B} →
         x ≡ y → u ≡ v → f x u ≡ f y v
  both f refl refl = refl

  diff : {Z : Set i} {x y : Z} → x ≡ y → x ≡ y → x ≡ x
  diff p q = p ∙ inv q

  box : {Z : Set i} {x y : Z} (p q r s : x ≡ y) → x ≡ x
  box p q r s = diff (diff p q) (diff s r)

  self : {Z : Set i} {x y : Z} (p : x ≡ y) → diff p p ≡ refl
  self refl = refl

  horizontal : {Z : Set i} {x y : Z} (p r : x ≡ y) → box p p r r ≡ refl
  horizontal p r = both diff (self p) (self r)

  vertical : {Z : Set i} {x y : Z} (p q : x ≡ y) → box p q q p ≡ refl
  vertical p q = self (diff p q)

  -- The two ways of cancelling must agree on the intersection.
  corner : {Z : Set i} {x y : Z} (p : x ≡ y) → horizontal p p ≡ vertical p p
  corner refl = refl

  flip : {Z : Set i} {x y : Z} (p q : x ≡ y) → inv (diff p q) ≡ diff q p
  flip refl q = twice q ∙ inv (right-unit q)
    where
    twice : ∀ {j} {A : Set j} {u v : A} (r : u ≡ v) → inv (inv r) ≡ r
    twice refl = refl

  normalize : {Z : Set i} {x y : Z} (q r s : x ≡ y) →
              inv (diff s r) ≡ diff (diff r q) (diff s q)
  normalize refl r s = flip s r ∙ inv (both diff (right-unit r) (right-unit s))

  expand : {Z : Set i} {x y : Z} {p q r s p′ q′ r′ s′ : x ≡ y} →
           p ≡ p′ → q ≡ q′ → r ≡ r′ → s ≡ s′ →
           box p q r s ≡ diff p′ q′ ∙ diff (diff r′ q′) (diff s′ q′)
  expand {p = p} {q} {r} {s} refl refl refl refl = ap (λ v → diff p q ∙ v) (normalize q r s)

  collapse : {Z : Set i} {x : Z} {l r d t : x ≡ x} →
             l ≡ t → d ≡ r → l ∙ diff r d ≡ t
  collapse {l = l} {r} refl refl = ap (λ v → l ∙ v) (self r) ∙ right-unit l

  restore : {Z : Set i} {x y : Z} (p q : x ≡ y) → diff p q ∙ q ≡ p
  restore p refl = right-unit (p ∙ refl) ∙ right-unit p

  divide : {Z : Set i} {x y z : Z} (p : x ≡ y) (q : y ≡ z) → inv p ∙ (p ∙ q) ≡ q
  divide refl q = refl

  group : {Z : Set i} {x y z w : Z} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w) →
          (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
  group refl q r = refl

  quotient : {Z : Set i} {x : Z} (a t : x ≡ x) →
             inv (a ∙ diff a t) ∙ (a ∙ a) ≡ t
  quotient a t = ap (λ v → inv (a ∙ diff a t) ∙ v)
    (inv (group a (diff a t) t ∙ ap (λ v → a ∙ v) (restore a t))) ∙ divide (a ∙ diff a t) t

  product : {Z : Set i} {x : Z} {l r d l′ r′ d′ t : x ≡ x} →
            l ≡ r → r ≡ d → d ≡ l′ → l′ ≡ r′ → d′ ≡ t →
            let h = l ∙ diff r d in inv (l′ ∙ diff r′ d′) ∙ (h ∙ h) ≡ t
  product {l = l} {t = t} refl refl refl refl refl =
    ap (λ v → inv (l ∙ diff l t) ∙ (v ∙ v)) (collapse {l = l} {r = l} refl refl) ∙ quotient l t

Factor : {A B T : Set i} (F : A → B) (δ : A → T) → Set (lsuc i)
Factor {i} {A} {B} {T} F δ = (Z : Set i) (x y : Z) (h : B → x ≡ y) →
                              Σ (T → x ≡ y) λ k → ∀ u → k (δ u) ≡ h (F u)

module Square {i : Level} {T : Set i} (t : T) where
  private
    Pair = Σ T λ _ → T
    Axes = Σ Pair λ v → (fst v ≡ t) ⋆ (snd v ≡ t)
    module S = Span {C = Axes} fst (λ _ → tt)
    module R = Rec {C = Axes} fst (λ _ → tt)
  open S public using () renaming (PO to Next)

  point : Next
  point = S.inr tt

  diagonal : T → Next
  diagonal x = S.inl (x , x)

  axis : (x : T) → ((x ≡ t) ⋆ (x ≡ t)) → diagonal x ≡ point
  axis x j = S.glue ((x , x) , j)

  pointed : {x : T} → x ≡ t → diagonal x ≡ point
  pointed p = axis _ (jl p)

  module Normalize {Z : Set i} {x y : Z} (w : T → T → x ≡ y) where
    value : Pair → x ≡ x
    value (u , v) = box (w u t) (w t t) (w t v) (w u v)

    first : ∀ u v → u ≡ t → value (u , v) ≡ refl
    first .t v refl = horizontal (w t t) (w t v)

    second : ∀ u v → v ≡ t → value (u , v) ≡ refl
    second u .t refl = vertical (w u t) (w t t)

    meet : ∀ u v (p : u ≡ t) (q : v ≡ t) → first u v p ≡ second u v q
    meet .t .t refl refl = corner (w t t)

    axes : (e : Axes) → value (fst e) ≡ refl
    axes ((u , v) , j) = join-rec (first u v) (second u v) (meet u v) j

    out : Next → x ≡ x
    out = R.rec value (λ _ → refl) axes

    compute : ∀ u → out (diagonal u) ≡ value (u , u)
    compute u = R.on-left value (λ _ → refl) axes (u , u)

module Extend {i : Level} {A B T C : Set i} (a : A) (b : B) (t : T)
  (F : A → B) (δ : A → T) (pf : F a ≡ b) (pδ : δ a ≡ t)
  (factor : Factor F δ) (m : B → C) where
  open Square t

  private
    module Target (Z : Set i) (x y : Z) (h : C → x ≡ y) where
      norm : (B → C) → B → x ≡ x
      norm l u = diff (h (l u)) (h (l b))

      free : (l r : B → C) → (∀ v → l v ≡ r v) → ∀ u → norm l u ≡ norm r u
      free l r e u = both diff (ap h (e u)) (ap h (e b))

      finish : (k : Next → x ≡ x) → (∀ u → k (diagonal (δ u)) ≡ norm m (F u)) →
        Σ (Next → x ≡ y) λ j → ∀ u → j (diagonal (δ u)) ≡ h (m (F u))
      finish k e = (λ v → k v ∙ h (m b)) , λ u →
        ap (λ p → p ∙ h (m b)) (e u) ∙ restore (h (m (F u))) (h (m b))

      module Binary (G : B → B → C) where
        -- Factor one variable at a time, keeping the other as a parameter.
        column = λ v → factor Z x y (λ u → h (G u v))
        row = λ u → factor Z x y (λ v → fst (column v) u)
        read = λ u → fst (row u)
        open Normalize read

        on-pair : ∀ u v → read (δ u) (δ v) ≡ h (G (F u) (F v))
        on-pair u v = snd (row (δ u)) v ∙ snd (column (F v)) u

        l r d : B → C
        l u = G u b
        r u = G b u
        d u = G u u

        binary : Next → x ≡ x
        binary = out

        at-left : ∀ u → read (δ u) t ≡ h (l (F u))
        at-left u = ap (read (δ u)) (inv pδ) ∙ on-pair u a ∙ ap (λ v → h (G (F u) v)) pf

        at-right : ∀ u → read t (δ u) ≡ h (r (F u))
        at-right u = ap (λ v → read v (δ u)) (inv pδ) ∙ on-pair a u ∙ ap (λ v → h (G v (F u))) pf

        at-point : read t t ≡ h (G b b)
        at-point = ap (λ v → read v t) (inv pδ) ∙ at-left a ∙ ap (λ v → h (G v b)) pf

        at-diagonal : ∀ u → binary (diagonal (δ u)) ≡
          norm l (F u) ∙ diff (norm r (F u)) (norm d (F u))
        at-diagonal u = compute (δ u) ∙ expand (at-left u) at-point (at-right u) (on-pair u u)

  single : (G : B → B → C) → (∀ u → G u b ≡ m u) → (∀ u → G u u ≡ G b u) →
    Factor (λ u → m (F u)) (λ u → diagonal (δ u))
  single G lm dr Z x y h = finish binary λ u →
    at-diagonal u ∙ collapse (free l m lm (F u)) (free d r dr (F u))
    where
    open Target Z x y h
    open Binary G

  double : (H K : B → B → C) → (∀ u → H u b ≡ H b u) → (∀ u → H b u ≡ H u u) →
    (∀ u → H u u ≡ K u b) → (∀ u → K u b ≡ K b u) → (∀ u → K u u ≡ m u) →
    Factor (λ u → m (F u)) (λ u → diagonal (δ u))
  double H K lr rd dl′ l′r′ d′m Z x y h = finish (λ v → combine (V.binary v) (U.binary v)) law
    where
    open Target Z x y h
    module U = Binary H
    module V = Binary K

    combine : x ≡ x → x ≡ x → x ≡ x
    combine k l = inv k ∙ (l ∙ l)

    law : ∀ u → combine (V.binary (diagonal (δ u))) (U.binary (diagonal (δ u))) ≡ norm m (F u)
    law u = both combine (V.at-diagonal u) (U.at-diagonal u) ∙
      product (free U.l U.r lr (F u)) (free U.r U.d rd (F u)) (free U.d V.l dl′ (F u))
              (free V.l V.r l′r′ (F u)) (free V.d m d′m (F u))
