{-# OPTIONS --without-K #-}

-- Nullity over the basepoints suffices on connected stages. Apply this
-- to the growing finite joins of paths.
module Supply.PointedOrbits where

open import HoTT.Truncation
open import Supply.FiniteJoins
open import Supply.NullTransitions using (Null; contract)
open import Supply.Orbits

module Pointed {i : Level} (S : Sequence i) (b : ∀ n → fst S n)
               (point : ∀ n → snd S n (b n) ≡ b (suc n))
               (connected : ∀ n x → ∥ b n ≡ x ∥) where
  private
    X = fst S
    m = snd S

  action : ∀ n x → b n ≡ x → b (suc n) ≡ m n x
  action n x p = inv (point n) ∙ ap (m n) p

  module Over (P : ∀ n → X n → Set i)
              (a : ∀ n x → P n x → P (suc n) (m n x))
              (null : ∀ n → Null (a n (b n))) where
    open Orbit S P a

    along : ∀ n x → b n ≡ x → ∀ r → Null (step n x r)
    along n .(b n) refl zero = null n
    along n x p (suc r) = along (suc n) (m n x) (action n x p) r

    contraction : ∀ n x → isContr (Seq.Colim (orbit n x))
    contraction n x = descend contr-prop (λ p → contract (orbit n x) (along n x p)) (connected n x)

    open Given contraction public using (comparison; generator)

  P : ∀ n → X n → Set i
  P n x = E (height n) (b n ≡ x)

  before : ∀ n x → P n x → E (extra (suc n)) (b (suc n) ≡ m n x)
  before n x v = insert (height n) (height n) (mapE (height n) (action n x) v)

  transition : ∀ n x → P n x → P (suc n) (m n x)
  transition n x v = jl (before n x v)

  null : ∀ n → Null (transition n (b n))
  null n = jr w , λ v → edge (before n (b n) v , w)
    where
    w = label (extra (suc n)) (inv (point n))

  open Orbit S P transition public using (total)
  open Over P transition null public using (comparison; generator)

  base : ∀ n → fst total n
  base n = b n , label (height n) refl

  preserves-base : ∀ n → snd total n (base n) ≡ base (suc n)
  preserves-base n = agree (λ y → E (extra (suc n)) (b (suc n) ≡ y)) (point n)
