{-# OPTIONS --without-K #-}

-- The double test on triples. The parameter is defined before any
-- point is available; a mere point suffices for its acyclicity.
module Supply.ListParameter where

open import HoTT.Coproduct
open import HoTT.Truncation
open import HoTT.Sequential
open import HoTT.Acyclic using (Acyclic)
open import Supply.BinaryBlocks using (Test; double; acyclic-binary)

module Step {i : Level} (Z : Set i) where
  Pair = Σ Z λ _ → Z
  Triple = Σ Z λ _ → Pair

  k₁ k₂ k₁₂ k₂₃ : Pair → Triple
  k₁ (x , y) = x , y , y
  k₂ (x , y) = y , x , y
  k₁₂ (x , y) = x , x , y
  k₂₃ (x , y) = y , x , x

  module Q = Parallel (either k₁ (either k₁ k₁)) (either k₂ (either k₁₂ k₂₃))
  open Q public using () renaming (Coeq to Next; inc to b)

  move : Z → Next
  move u = b (u , u , u)

  module Pointed (t : Z) where
    glue₂ : ∀ u → b (u , t , t) ≡ b (t , u , t)
    glue₂ u = Q.rel (inl (u , t))

    glue₁₂ : ∀ u → b (u , t , t) ≡ b (u , u , t)
    glue₁₂ u = Q.rel (inr (inl (u , t)))

    glue₂₃ : ∀ u → b (u , t , t) ≡ b (t , u , u)
    glue₂₃ u = Q.rel (inr (inr (u , t)))

    test : Test t move
    test = double (λ u v → b (u , v , t)) (λ u v → b (u , v , v))
      glue₂ (λ u → inv (glue₂ u) ∙ glue₁₂ u) (λ u → inv (glue₁₂ u)) glue₂₃ (λ _ → refl)

    module Connected (paths : ∀ u → ∥ t ≡ u ∥) where
      pairs : ∀ y z → ∥ _≡_ {A = Pair} (t , t) (y , z) ∥
      pairs y z = map₂ (λ p q → ap (λ u → u , t) p ∙ ap (λ u → y , u) q) (paths y) (paths z)

      triples : ∀ w → ∥ move t ≡ b w ∥
      triples (x , y , z) = map₂
        (λ p q → ap (λ u → b (u , t , t)) p ∙ ap (λ w → b (x , w)) q) (paths x) (pairs y z)

      connected : ∀ v → ∥ move t ≡ v ∥
      connected = back (Q.Dep.up (λ v → ∥ move t ≡ v ∥)) (triples , λ _ → squash _ _)

module Lists {i : Level} (X : Set i) where
  stage : ℕ → Set i
  stage zero = X
  stage (suc n) = Step.Next (stage n)

  sequence : Sequence i
  sequence = stage , λ n → Step.move (stage n)

  parameter = Seq.Colim sequence

  private
    module Temporary (x : X) (paths : ∀ y → ∥ x ≡ y ∥) where
      point : ∀ n → stage n
      point zero = x
      point (suc n) = Step.move (stage n) (point n)

      connected : ∀ n y → ∥ point n ≡ y ∥
      connected zero = paths
      connected (suc n) = Step.Pointed.Connected.connected (stage n) (point n) (connected n)

      acyclic : Acyclic parameter
      acyclic = acyclic-binary sequence point (λ _ → refl) connected
        (λ n → Step.Pointed.test (stage n) (point n))

  acyclic-lists : ∥ X ∥ → ((x y : X) → ∥ x ≡ y ∥) → Acyclic parameter
  acyclic-lists inhabited paths = descend contr-prop (λ x → Temporary.acyclic x (paths x)) inhabited
