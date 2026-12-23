{-# OPTIONS --without-K #-}

-- Same-level univalence for the contractible-fibre notion of equivalence.
module HoTT.Univalence where

open import HoTT.Extensionality public

private variable i j : Level

identity : {A : Set i} → A ≃ A
identity = equiv (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl))

id-to-equiv : {A B : Set i} → A ≡ B → A ≃ B
id-to-equiv refl = identity

postulate
  univalence : {A B : Set i} → isEquiv (id-to-equiv {A = A} {B = B})

equiv-ind : {A : Set i} (P : (B : Set i) → A ≃ B → Set j) →
            P A identity → {B : Set i} (e : A ≃ B) → P B e
equiv-ind {i = i} {A = A} P d {B} e = tr (P B) (snd (fst (univalence e))) (base (fst (fst (univalence e))))
  where
  base : {C : Set i} (p : A ≡ C) → P C (id-to-equiv p)
  base refl = d
