{-# OPTIONS --without-K #-}

-- A persistent proposition that eventually holds does not change the
-- colimit. This is the orbit comparison used later for finite markings.
module Supply.Eventual where

open import HoTT.Truncation using (IsProp)
open import Supply.NullTransitions
open import Supply.Orbits using (module Orbit)

private
  module Tail {i : Level} (D : Sequence i) where
    open Seq D
    rest : Sequence i
    rest = (λ n → fst D (suc n)) , λ n → snd D (suc n)

    cone : Seq.Cone rest Colim
    cone = (λ n → ι (suc n)) , λ n → glue (suc n)

    over : {x y z : Colim} (p : x ≡ y) (u : z ≡ x) (v : z ≡ y) →
           v ≡ u ∙ p → tr (λ w → z ≡ w) p u ≡ v
    over refl u v e = inv (right-unit u) ∙ inv e

    module _ (k : isContr (Seq.Colim rest)) where
      w = fst (Cones.unique rest Colim k cone)
      z = fst w

      path : ∀ n x → z ≡ ι n x
      path zero x = fst (snd w) zero (snd D zero x) ∙ inv (glue zero x)
      path (suc n) x = fst (snd w) n x

      link : ∀ n x → path (suc n) (snd D n x) ≡ path n x ∙ glue n x
      link zero x = cancel′ (glue zero x) (path 1 (snd D zero x))
        where
        cancel′ : {a b : Colim} (p : a ≡ b) (q : z ≡ b) → q ≡ (q ∙ inv p) ∙ p
        cancel′ refl q = inv (right-unit (q ∙ refl) ∙ right-unit q)
      link (suc n) x = snd (snd w) n x

      prepend : isContr Colim
      prepend = z , back (dependent (λ y → z ≡ y)) (path , λ n x → over (glue n x) _ _ (link n x))

module Eventual {i : Level} (S : Sequence i) (P : ∀ n → fst S n → Set i)
                (a : ∀ n x → P n x → P (suc n) (snd S n x))
                (prop : ∀ n x → IsProp (P n x)) where
  open Orbit S P a public

  data Later : ∀ n → fst S n → Set i where
    now : ∀ {n x} → P n x → Later n x
    wait : ∀ {n x} → Later (suc n) (snd S n x) → Later n x

  private
    null : ∀ n x → P n x → ∀ r → Null (step n x r)
    null n x v zero = a n x v , λ u → ap (a n x) (prop n x u v)
    null n x v (suc r) = null (suc n) (snd S n x) (a n x v) r

    contraction : ∀ n x → Later n x → isContr (Seq.Colim (orbit n x))
    contraction n x (now v) = contract (orbit n x) (null n x v)
    contraction n x (wait l) = Tail.prepend (orbit n x) (contraction (suc n) (snd S n x) l)

  module From (later : ∀ n x → Later n x) =
    Given (λ n x → contraction n x (later n x))
