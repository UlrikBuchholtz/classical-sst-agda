{-# OPTIONS --safe --without-K #-}

-- Turn the slot fibres into a single fresh placement using vertex separation.
module Construction.Renewal where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Sets using (IsSet)
open import Construction.Move using (module At)
open import HoTT.Equivalence using (Iso; iso; alongΣ; Fibre; alongΠ) renaming (_then_ to thenIso)
open import Construction.Supply using (Supply; module AtSupply)
open import HoTT.Reindex using (change)
open import Faces.Finite using (_↪_; Injective)
open import Faces.Classification using (module Classification)
open import Faces.Enumeration using (finite)
open import Faces.Subselection using (module Action)
open import Construction.Adequacy using (Adequate; alongIso; sum)
open import Construction.Vertex using (module Lists; module Witness)
open import Construction.Step using (module Step)

module AddInjection {i : Level} (ext : FunExt lzero i) (down : FunExt i lzero)
                    {J : Set} (indices : IsSet J) {X N : Set i}
                    (x : J → X) (distinct : Injective x) (h : N → X) where
  Pins : Set i
  Pins = (t : J) → Fibre h (x t)

  inferred : (p : Pins) → Injective (λ t → fst (p t))
  inferred p l k e = distinct l k (inv (snd (p l)) ∙ ap h e ∙ snd (p k))

  add : Iso Pins (Σ (J ↪ N) λ n → (t : J) → h (fst n t) ≡ x t)
  add = iso (λ p → ((λ t → fst (p t)) , inferred p) , (λ t → snd (p t)))
            (λ z t → fst (fst z) t , snd z t) (λ p → refl)
            (λ { ((n , g) , q) → ap (λ k → (n , k) , q) (Lists.unique ext down indices n _ g) })

-- Reuse the actual update with D the fibre of the first projection.
module Renew (i : Level) (σ : Nat → Nat) (b : At.Bank i σ)
             (n : At.Raw.System i σ b) (ext₀ : FunExt lzero lzero)
             (ext : FunExt lzero i) (down : FunExt i lzero)
             (E : At.Bank.L b zero → Set i) where
  open At i σ
  open Bank b
  open Raw b
  open System n
  open Fixed n
  open Witness i σ b n
  module S = Step i σ b n ext E
  open S using (Y; module Next)
  open Classification ext₀ using (tags-set)
  open Action ext₀ using (separate)

  module Given (vertices : Vertices) (names : (θ : Θ) (m : Nat) → IsSet (A θ m))
               (fresh : (θ : Θ) → Supply (Y θ)) (v : Move) where
    open Vertices vertices
    module NewSupply (θ : Θ) = AtSupply (fresh θ)
    module Q = S.Supply (λ θ → Supply.Θ (fresh θ)) (λ θ → Supply.N (fresh θ))
                        (λ θ → Supply.h (fresh θ)) names (λ θ → Supply.sets (fresh θ))
    open Q.Advance v public using (b⁺; L⁺; module Placement; module For) renaming (system⁺ to next)

    module RowAt (m : Nat) where
      open Placement m

      target : (x : L (suc m)) (y : Values x) (p : Old x) → T → Y (fst p)
      target x y (θ , a , r) t = f θ t a , tr E (inv (ρ θ t a ∙ ap (F t) r)) (y t)

      distinct : (x : L (suc m)) (y : Values x) (p : Old x) → Injective (target x y p)
      distinct x y (θ , a , r) = λ l k e →
        separate (list θ (suc m) a) (list θ zero) (λ s → f θ s a) (λ s → via θ s a) l k (ap fst e)

      Placed : (x : L (suc m)) → Values x → Old x → Set (lsuc i)
      Placed x y p = NewSupply.Placed (fst p) T (target x y p)

      -- At r = refl the old comparison used ρ, while target uses ρ ∙ refl.
      choices : (x : L (suc m)) (y : Values x) (p : Old x) →
                Iso (Choices x y p) (Placed x y p)
      choices .(α θ a) y (θ , a , refl) = alongΣ λ w →
        thenIso
          (alongΠ ext ext λ t →
            change (λ q → Fibre (Supply.h (fresh θ) w) (f θ t a , tr E (inv q) (y t)))
                   (inv (right-unit (ρ θ t a))))
          (AddInjection.add ext down (tags-set (σ zero) (σ (suc m)))
            (target (α θ a) y (θ , a , refl)) (distinct (α θ a) y (θ , a , refl))
            (Supply.h (fresh θ) w))

      open Next.Raw.Fixed b⁺ next renaming (Pl to Pl⁺) using ()

      placement⁺ : (x : L (suc m)) (y : Values x) →
                   Iso (Pl⁺ m (x , y)) (Σ (Old x) (Placed x y))
      placement⁺ x y = thenIso (placement x y) (alongΣ (choices x y))

      old-pin : (x : L (suc m)) (y : Values x) (u : Pl⁺ m (x , y)) →
                fst (Iso.to (placement⁺ x y) u) ≡
                  (fst (fst u) , fst (fst (snd u)) , ap fst (snd (snd u)))
      old-pin x y u = over x y u

    open Next.Raw.System next renaming (Θ to Θ⁺; A to A⁺) using ()
    open Next.Raw.Fixed b⁺ next renaming (Pl to Pl⁺) using ()

    vertices⁺ : Witness.Vertices i (λ m → σ (suc m)) b⁺ next
    vertices⁺ = record
      { V = λ p → V (fst p)
      ; setV = λ p → setV (fst p)
      ; list = λ p m z → list (fst p) (suc m) (fst z)
      ; via = λ p {d} {m} s z t → via (fst p) {suc d} {suc m} s (fst z) t
      }

    names⁺ : (p : Θ⁺) (m : Nat) → IsSet (A⁺ p m)
    names⁺ (θ , w) = For.names⁺ θ w

    module Preserve (vu : FunExt (lsuc i) i) (vv : FunExt (lsuc i) (lsuc i))
                    (old : (m : Nat) (x : L m) → Adequate (Pl m x))
                    (enough : (θ : Θ) → NewSupply.Enough θ) where
      adequate⁺ : (m : Nat) (u : L⁺ m) → Adequate (Pl⁺ m u)
      adequate⁺ m (x , y) = alongIso vu (RowAt.placement⁺ m x y)
        (sum vu vv (old (suc m) x)
          (λ p → enough (fst p) _ (finite ext₀ (σ zero) (σ (suc m))) (RowAt.target m x y p)))
