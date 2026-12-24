{-# OPTIONS --without-K #-}

-- From names of single points to names of finite lists.
--
-- Let F, N, h be an acyclic set cover of Y. First name the points of the
-- connected type F. A name of y then consists of a name k of a point f, and
-- a name of y in N f. Its tag is k. So a placement of a list y consists of
-- single names of its entries, in N f_t, and a placement of the list f.
module Supply.FromAxiom where

open import Axiom using (AcyclicSetCover; module AcyclicSetCover)
open import Supply.Marks
open import Supply.Adequacy using (adequate; acyclic-iso; acyclic-sum; acyclic-retract)
open import Supply.RepeatedCovers using (Cover)
open import Supply.RepeatedNames using (module Repeated)
open import Construction.Supply using (Supply; module AtSupply)
open import HoTT.Acyclic using (Acyclic; acyclic-contr)
open import HoTT.Reindex using (module Base)

private
  finite-product : ∀ {l} n (A : Fin n → Set l) → (∀ j → Acyclic (A j)) → Acyclic (∀ j → A j)
  finite-product zero A a = acyclic-contr ((λ ()) , λ f → fe λ ())
  finite-product (suc n) A a = acyclic-iso
    (iso (λ { (x , f) → λ { first → x ; (next j) → f j } }) (λ f → f first , λ j → f (next j))
         (λ _ → refl) (λ f → fe λ { first → refl ; (next j) → refl }))
    (acyclic-sum (a first) (λ _ → finite-product n (λ j → A (next j)) (λ j → a (next j))))

product : ∀ {l} {J : Set} → Finite J → (A : J → Set l) → (∀ j → Acyclic (A j)) → Acyclic (∀ j → A j)
product (n , e) A a = acyclic-iso (reverse (Base.sections e A ext ext))
  (finite-product n (λ j → A (to e j)) (λ j → a (to e j)))

module Lists {i : Level} {Y : Set i} (o : AcyclicSetCover Y) where
  open AcyclicSetCover o

  -- Each point of the connected type F covers F by one name.
  point : F → Cover i F
  point f = record
    { names = (One i , λ _ → f) , one-set
    ; decide = λ _ _ → inl refl
    ; onto = λ g → map (λ p → ⋆ , p) (connected f g) }

  module K = Repeated point inhabited connected
  open Labels i F using (carrier; label)
  open Marking i F using (Mark)

  supply : Supply Y
  supply = record
    { Θ = K.parameter
    ; N = λ θ → Σ (carrier (K.names θ)) λ k → N (label (K.names θ) k)
    ; sets = λ θ → Closure.setΣ _ (snd (K.names θ)) (λ k → sets (label (K.names θ) k))
    ; h = λ θ n → h (label (K.names θ) (fst n)) (snd n)
    ; K = λ θ → carrier (K.names θ)
    ; τ = λ θ → fst }

  module _ {J : Set} (e : Finite J) (y : J → Y) where
    Single : Set (lsuc i)
    Single = (t : J) → Σ F λ f → Fibre (h f) (y t)

    Split : Set (lsuc i)
    Split = Σ Single λ u → Σ K.parameter λ θ → Mark (λ t → fst (u t)) (K.names θ)

    split : AtSupply.Placed supply J y → Split
    split (θ , (n , v) , p) =
      (λ t → label (K.names θ) (fst (n t)) , snd (n t) , p t) , θ , ((λ t → fst (n t)) , v) , λ t → refl

    join : Split → AtSupply.Placed supply J y
    join (u , θ , (k , v) , q) = θ , ((λ t → k t , fst (single t)) , v) , λ t → snd (single t)
      where
      single : (t : J) → Fibre (h (label (K.names θ) (k t))) (y t)
      single t = tr (λ f → Fibre (h f) (y t)) (inv (q t)) (snd (u t))

    placements : Acyclic (AtSupply.Placed supply J y)
    placements = acyclic-retract split join (λ _ → refl)
      (acyclic-sum (product e _ (λ t → acyclic (y t)))
        (λ u → K.Placements.acyclic e (λ t → fst (u t))))

named : ∀ {i} {Y : Set i} → AcyclicSetCover Y → Σ (Supply Y) AtSupply.Enough
named o = Lists.supply o , λ J e y → adequate (Lists.placements o e y)
