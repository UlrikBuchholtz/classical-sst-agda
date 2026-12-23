{-# OPTIONS --safe --without-K #-}

-- Reindex sums and sections along an equivalence. Work inside each
-- contractible fibre so both laws use the chosen inverse coherently.
module HoTT.Reindex where

open import HoTT.Equivalence public

module Base {a b c : Level} {A : Set a} {B : Set b} (e : Iso A B) (P : B → Set c) where
  private
    f = to e
    fib = snd (equiv e)
    Q = λ x → P (f x)

    take : (y : B) → P y → Fibre f y → Σ A Q
    take y u (x , p) = x , tr P (inv p) u

    give : (s : (x : A) → Q x) (y : B) → Fibre f y → P y
    give s y (x , p) = tr P p (s x)

    compute : (s : (y : B) → P y) (y : B) (w : Fibre f y) →
              give (λ x → s (f x)) y w ≡ s y
    compute s ._ (x , refl) = refl

  pullback : Iso (Σ B P) (Σ A Q)
  pullback = iso
    (λ z → take (fst z) (snd z) (fst (fib (fst z))))
    (λ w → f (fst w) , snd w)
    (λ z → inv (lift P (inv (right e (fst z))) (snd z)))
    (λ w → ap (take (f (fst w)) (snd w)) (snd (fib (f (fst w))) (fst w , refl)))

  -- Forward action on the base is the given map, by conversion.
  reindex : Iso (Σ A Q) (Σ B P)
  reindex = reverse pullback

  sections : FunExt a c → FunExt b c →
             Iso ((y : B) → P y) ((x : A) → Q x)
  sections ac bc = iso
    (λ s x → s (f x)) (λ t y → give t y (fst (fib y)))
    (λ s → funext bc λ y → compute s y (fst (fib y)))
    (λ t → funext ac λ x → ap (give t (f x)) (snd (fib (f x)) (x , refl)))

module _ {i j : Level} {A : Set j} (D : A → Set i) where
  private
    undo : {x y : A} (p : x ≡ y) (u : D x) → tr D (inv p) (tr D p u) ≡ u
    undo refl u = refl

    redo : {x y : A} (p : x ≡ y) (u : D y) → tr D p (tr D (inv p) u) ≡ u
    redo refl u = refl

  change : {x y : A} → x ≡ y → Iso (D x) (D y)
  change p = iso (tr D p) (tr D (inv p)) (undo p) (redo p)

-- Keep the chosen inverse visible in the extension comparison.
on-families : ∀ {i} → FunExt i (lsuc i) → {A B : Set i} → Iso A B →
              Iso (A → Set i) (B → Set i)
on-families uv e = iso (λ P y → P (back e y)) (λ Q x → Q (to e x))
  (λ P → funext uv λ x → ap P (left e x))
  (λ Q → funext uv λ y → ap Q (right e y))
