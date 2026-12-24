{-# OPTIONS --without-K #-}

-- Choice gives acyclic set covers. The sections of X → π₀ X are covers of X
-- by sets with decidable equality. By choice they form a connected type.
-- Infinite repetition then makes the names of every single point acyclic.
module Classical.SetCovers where

open import Axiom using (AcyclicSetCover; AcyclicSetCovers)
open import Classical.Choice using (ACtype; restrict; decide-sets)
open import Supply.Marks
open import Supply.Adequacy using (acyclic-retract)
open import Supply.RepeatedCovers using (Cover)
open import Supply.RepeatedNames using (module Repeated)
open import HoTT.Components using (module Components; components-set; η)

-- Any connected type of covers with decidable equality suffices.
module _ {i : Level} {Y : Set i} {P : Set i} (D : P → Cover i Y)
         (inhabited : ∥ P ∥) (connected : (p q : P) → ∥ p ≡ q ∥) where
  open Repeated D inhabited connected
  open Labels i Y using (carrier; label)
  open Marking i Y using (Mark)

  from-covers : AcyclicSetCover Y
  from-covers = record
    { F = parameter ; inhabited = parameter-inhabited ; connected = parameter-connected
    ; N = λ θ → carrier (names θ) ; sets = λ θ → snd (names θ) ; h = λ θ → label (names θ)
    ; acyclic = λ y → acyclic-retract (one y) (λ { (θ , (n , _) , p) → θ , n first , p first })
        (λ _ → refl) (Placements.acyclic (1 , iso (λ j → j) (λ j → j) (λ _ → refl) (λ _ → refl)) (λ _ → y)) }
    where
    one : (y : Y) → Σ parameter (λ θ → Fibre (label (names θ)) y) →
          Σ parameter λ θ → Mark {J = Fin 1} (λ _ → y) (names θ)
    one y (θ , n , p) = θ , ((λ _ → n) , λ { first first _ → refl }) , λ _ → p

module _ {i : Level} (ac : ACtype i) (X : Set i) where
  open Components X

  private
    Sections : Set i
    Sections = (t : T) → Part t

    representatives : ∥ Sections ∥
    representatives = ac T components-set Part inhabited

    together : (f g : Sections) → ∥ f ≡ g ∥
    together f g = map (fe {f = f} {g = g})
      (ac T components-set (λ t → f t ≡ g t) (λ t → connected t (f t) (g t)))

    -- A section names each component once.
    cover : Sections → Cover i X
    cover f = record
      { names = (T , λ t → fst (f t)) , components-set
      ; decide = decide-sets (restrict ac) T components-set
      ; onto = λ x → map (λ p → η x , p) (effective (fst (f (η x))) x (snd (f (η x)))) }

  from-choice : AcyclicSetCover X
  from-choice = from-covers cover representatives together

choice : (i : Level) → ACtype i → AcyclicSetCovers i
choice i ac = from-choice ac
