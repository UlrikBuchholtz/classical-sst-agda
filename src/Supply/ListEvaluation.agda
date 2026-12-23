{-# OPTIONS --without-K #-}

-- Evaluate list parameters in labelled sets. Renew the absorption
-- witness by taking copies only after descent through the coequalizer.
module Supply.ListEvaluation where

open import HoTT.Logic
open import HoTT.Sequential
open import Supply.ListParameter
open import Supply.Labels

module Evaluate {i : Level} (Y Z : Set i) where
  open Labels Y
  open Step Z

  module Extend (A : Z → Lab) (absorb : ∀ z → copies (A z) ≡ A z) where
    fold : ∀ z → A z ⊕ A z ≡ A z
    fold z = ap (A z ⊕_) (inv (absorb z)) ∙ insert (A z) ∙ absorb z

    sum : Triple → Lab
    sum (x , y , z) = A x ⊕ A y ⊕ A z

    swap′ : ∀ u → sum (k₁ u) ≡ sum (k₂ u)
    swap′ (x , y) = inv (associate (A x) (A y) (A y)) ∙
      ap (_⊕ A y) (exchange (A x) (A y)) ∙ associate (A y) (A x) (A y)

    repeat-l : ∀ u → sum (k₁ u) ≡ sum (k₁₂ u)
    repeat-l (x , y) = ap (A x ⊕_) (fold y) ∙ inv (ap (_⊕ A y) (fold x)) ∙ associate (A x) (A x) (A y)

    repeat-r : ∀ u → sum (k₁ u) ≡ sum (k₂₃ u)
    repeat-r (x , y) = ap (A x ⊕_) (fold y) ∙ exchange (A x) (A y) ∙ inv (ap (A y ⊕_) (fold x))

    module F = Q.Dep (λ _ → Lab)
    fork : F.Fork
    fork = sum , λ z → back (constant-over (Q.rel z) _ _) (glue z)
      where
      glue : ∀ z → sum (either k₁ (either k₁ k₁) z) ≡ sum (either k₂ (either k₁₂ k₂₃) z)
      glue (inl u) = swap′ u
      glue (inr (inl u)) = repeat-l u
      glue (inr (inr u)) = repeat-r u

    opaque
      lists : Next → Lab
      lists = back F.up fork

      at-triple : ∀ u → lists (b u) ≡ sum u
      at-triple u = ap (λ c → fst c u) (right F.up fork)

    next : Next → Lab
    next t = copies (lists t)

    renewed : ∀ t → copies (next t) ≡ next t
    renewed t = flatten (lists t)

    opaque
      diagonal : ∀ z → next (move z) ≡ A z
      diagonal z = ap copies (at-triple (z , z , z) ∙ ap (A z ⊕_) (fold z) ∙ fold z) ∙ absorb z

module OnLists {i : Level} (X : Set i) where
  open Labels X
  open Lists X

  single : X → Lab
  single x = (One i , (λ _ → x)) , one-set

  Family = λ (Z : Set i) → Σ (Z → Lab) λ A → ∀ z → copies (A z) ≡ A z

  extend : ∀ {Z} → Family Z → Family (Step.Next Z)
  extend {Z} a = E.next , E.renewed
    where module E = Evaluate.Extend X Z (fst a) (snd a)

  stages : (n : ℕ) → Family (stage n)
  stages zero = (λ x → copies (single x)) , λ x → flatten (single x)
  stages (suc n) = extend (stages n)

  cocone : Seq.Cone sequence Lab
  cocone = (λ n → fst (stages n)) ,
    λ n z → inv (Evaluate.Extend.diagonal X (stage n) (fst (stages n)) (snd (stages n)) z)

  evaluate : parameter → Lab
  evaluate = Seq.rec sequence cocone

  initial : ∀ x → evaluate (Seq.ι sequence zero x) ≡ copies (single x)
  initial x = Seq.generator sequence cocone zero x
