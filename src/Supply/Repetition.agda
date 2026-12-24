{-# OPTIONS --without-K #-}

-- Infinite repetition makes a telescope acyclic. If m x consists of
-- infinitely many copies of x, then adding x once more changes nothing.
-- The binary operation K and the ternary operation H express this.
module Supply.Repetition where

open import HoTT.Truncation
open import HoTT.Sequential
open import HoTT.Acyclic using (Acyclic)
open import Supply.BinaryBlocks using (double; acyclic-binary)

-- The same type and the same map at every stage.
telescope : {l : Level} {T : Set l} → (T → T) → Sequence l
telescope {T = T} m = (λ _ → T) , λ _ → m

record Repetition {l : Level} {T : Set l} (m : T → T) : Set l where
  field
    K : T → T → T
    H : T → T → T → T
    diagonal : ∀ x → K x x ≡ m x
    swap : ∀ x z → K x z ≡ K z x
    first : ∀ x z → H x z z ≡ K x z
    second : ∀ x z → H z x z ≡ K x z
    both : ∀ x z → H x x z ≡ K x z

-- The equations are stable under precomposition of all variables.
precompose : {l : Level} {T : Set l} {m : T → T} (f : T → T) →
             Repetition m → Repetition (λ x → m (f x))
precompose f R = record
  { K = λ x z → K (f x) (f z)
  ; H = λ x y z → H (f x) (f y) (f z)
  ; diagonal = λ x → diagonal (f x)
  ; swap = λ x z → swap (f x) (f z)
  ; first = λ x z → first (f x) (f z)
  ; second = λ x z → second (f x) (f z)
  ; both = λ x z → both (f x) (f z) }
  where open Repetition R

module Swindle {l : Level} {T : Set l} (m : T → T) (R : Repetition m) where
  open Repetition R

  -- The base point of stage n is the n-th iterate.
  private
    module Temporary (x₀ : T) (paths : ∀ x y → ∥ x ≡ y ∥) where
      point : ℕ → T
      point zero = x₀
      point (suc n) = m (point n)

      acyclic : Acyclic (Seq.Colim (telescope m))
      acyclic = acyclic-binary (telescope m) point (λ _ → refl) (λ n → paths (point n)) λ n →
        let t = point n
        in double (λ u v → H u v t) K
             (λ u → first u t ∙ inv (second u t))
             (λ u → second u t ∙ inv (both u t))
             (λ u → both u t)
             (λ u → swap u t)
             diagonal

  -- The telescope is defined without a point of T.
  acyclic : ∥ T ∥ → (∀ x y → ∥ x ≡ y ∥) → Acyclic (Seq.Colim (telescope m))
  acyclic inhabited paths = descend contr-prop (λ x → Temporary.acyclic x paths) inhabited

-- A telescope of connected types is connected.
module Connected {l : Level} {T : Set l} (m : T → T)
                 (inhabited : ∥ T ∥) (paths : ∀ x y → ∥ x ≡ y ∥) where
  open Seq (telescope m)

  merely : ∥ Colim ∥
  merely = map (ι zero) inhabited

  private
    transport-prop : {P : Colim → Set l} → (∀ z → IsProp (P z)) →
                     (∀ n x → P (ι n x)) → ∀ z → P z
    transport-prop {P} prop s = back (dependent P) (s , λ n x → prop _ _ _)

    join : {x y z : Colim} → ∥ x ≡ z ∥ → ∥ y ≡ z ∥ → ∥ x ≡ y ∥
    join = map₂ λ p q → p ∙ inv q

    module _ (x₀ : T) where
      point : ℕ → T
      point zero = x₀
      point (suc n) = m (point n)

      start : ∀ n → ι n (point n) ≡ ι zero x₀
      start zero = refl
      start (suc n) = inv (glue n (point n)) ∙ start n

      centre : ∀ z → ∥ z ≡ ι zero x₀ ∥
      centre = transport-prop (λ _ → squash) λ n x →
        map (λ p → ap (ι n) p ∙ start n) (paths x (point n))

  mere-paths : (y z : Colim) → ∥ y ≡ z ∥
  mere-paths y z = descend squash (λ x₀ → join (centre x₀ y) (centre x₀ z)) inhabited
