{-# OPTIONS --safe --without-K #-}

-- Decompose paths in sums and equalities of sections, retaining the pins.
module HoTT.Fibres where

open import HoTT.Paths hiding (lift; cancel)
open import HoTT.Sections using (at-ext; module Sections)
open import HoTT.Equivalence using (Iso; iso; Fibre)

module Detect {i : Level} {X : Set i} (P : X → Set i) where
  pack : {x y : X} {u : P x} {v : P y} (p : x ≡ y) →
         tr P p u ≡ v → _≡_ {A = Σ X P} (x , u) (y , v)
  pack refl r = ap (λ z → _ , z) r

  unpack : {u v : Σ X P} (e : u ≡ v) → tr P (ap fst e) (snd u) ≡ snd v
  unpack refl = refl

  section : {u v : Σ X P} (e : u ≡ v) → pack (ap fst e) (unpack e) ≡ e
  section refl = refl

private variable i : Level

-- Split an equality in a product, retaining the slot witnesses.
slots : {I : Set} {D E : I → Set i} → FunExt lzero i →
        (f : (t : I) → D t → E t) (y : (t : I) → E t) →
        Iso (Σ ((t : I) → D t) λ z → (λ t → f t (z t)) ≡ y)
            ((t : I) → Fibre (f t) (y t))
slots ext f y =
  iso (λ u t → fst u t , happly (snd u) t)
      (λ z → (λ t → fst (z t)) , funext ext (λ t → snd (z t)))
      (λ u → ap (λ p → fst u , p)
                (Sections.reflect ext _ (snd u) (at-ext ext (happly (snd u)))))
      (λ z → funext ext λ t →
        ap (λ p → fst (z t) , p) (at-ext ext (λ r → snd (z r)) t))

module Total {i : Level} {A B : Set i} (P : A → Set i) (h : B → Σ A P) where
  open Detect P

  private
    split-pack : {u v : Σ A P} (p : fst u ≡ fst v)
                 (q : tr P p (snd u) ≡ snd v) →
                 _≡_ {A = Σ (fst u ≡ fst v) λ r → tr P r (snd u) ≡ snd v}
                   (ap fst (pack p q) , unpack (pack p q)) (p , q)
    split-pack refl refl = refl

  total : (a : A) (y : P a) →
          Iso (Σ (Fibre (λ b → fst (h b)) a) λ z →
                 tr P (snd z) (snd (h (fst z))) ≡ y)
              (Fibre h (a , y))
  total a y = iso (λ { ((b , p) , q) → b , pack p q })
                  (λ { (b , r) → (b , ap fst r) , unpack r })
                  (λ { ((b , p) , q) → ap (λ z → (b , fst z) , snd z)
                                           (split-pack {u = h b} {v = a , y} p q) })
                  (λ { (b , r) → ap (λ s → b , s) (section r) })
