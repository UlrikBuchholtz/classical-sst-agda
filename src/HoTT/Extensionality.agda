{-# OPTIONS --without-K #-}

-- Function extensionality for the HIT development.
module HoTT.Extensionality where

open import HoTT.Equivalence public
open import HoTT.Sections using (path-iso)

postulate
  ext : {a b : Level} → FunExt a b

private
  variable
    a b c : Level
    A : Set a

fe : {P : A → Set b} {f g : (x : A) → P x} → ((x : A) → f x ≡ g x) → f ≡ g
fe h = funext ext h

Π-iso : {D : A → Set b} {E : A → Set c} →
        ((x : A) → Iso (D x) (E x)) → Iso ((x : A) → D x) ((x : A) → E x)
Π-iso e = alongΠ ext ext e

path-Π : {P : A → Set b} {f g : (x : A) → P x} →
         Iso (f ≡ g) ((x : A) → f x ≡ g x)
path-Π = path-iso ext
