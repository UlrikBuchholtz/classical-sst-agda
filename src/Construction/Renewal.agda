{-# OPTIONS --safe --without-K #-}

-- Name the new labels by one fresh placement over each old placement,
-- and keep only the names whose slots have different tags.
module Construction.Renewal where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Sets using (IsSet)
open import HoTT.Equivalence using (Iso; iso; to; alongΣ; alongΣ-prop; Fibre) renaming (_then_ to thenIso)
open import Faces.Columns using (Tag; _∘_)
open import Faces.Enumeration using (finite)
open import Faces.Subselection using (module Stable; move)
open import Construction.Move using (module At)
open import Construction.Supply using (Supply; module AtSupply; Injective)
open import Construction.Adequacy using (Adequate; alongIso; sum)
open import Construction.Step using (module Step)
open import Construction.Restrict using (module Restrict)

-- Transport in the fibres of g keeps the name.
name : {i : Level} {A N : Set i} (g : N → A) {x y : A} (p : x ≡ y) (z : Fibre g x) →
       fst (tr (Fibre g) p z) ≡ fst z
name g refl z = refl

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
  module S = Step i σ b n ext E
  open S using (Y; module Next)

  module Given (names : (θ : Θ) (m : Nat) → IsSet (A θ m))
               (fresh : (θ : Θ) → Supply (Y θ)) (v : Move) where
    module New (θ : Θ) = Supply (fresh θ)
    module NewSupply (θ : Θ) = AtSupply (fresh θ)
    module Q = S.Supply New.Θ New.N New.h names New.sets
    open Q.Advance v public using (b⁺; L⁺; module Placement; module For) renaming (system⁺ to all)
    module G (p : Σ Θ New.Θ) = Stable {K = New.K (fst p) (snd p)} ext₀ ext down

    tag : (p : Σ Θ New.Θ) {m : Nat} → Next.Raw.System.A all p m →
          Tag (σ zero) (σ (suc m)) → New.K (fst p) (snd p)
    tag (θ , w) u t = New.τ θ w (fst (snd u t))

    -- A face changes the path of a slot, not its name.
    moved : (p : Σ Θ New.Θ) {d m : Nat} (s : Tag (σ (suc d)) (σ (suc m)))
            (u : Next.Raw.System.A all p m) (t : Tag (σ zero) (σ (suc d))) →
            tag p (Next.Raw.System.f all p {d} {m} s u) t ≡ tag p u (s ∘ t)
    moved (θ , w) s u t = ap (New.τ θ w)
      (name (Q.AtChoice.g θ w) (c θ s t (fst u)) (snd u (s ∘ t)))

    module Kept = Restrict i (λ m → σ (suc m)) b⁺ all (λ p → For.names⁺ (fst p) (snd p))
      (λ p u → G.Good p (tag p u)) (λ p u → G.good-prop p (tag p u))
      (λ p s u → G.select p s (tag p u) (moved p s u))
    open Kept public using () renaming (system to next; good-sets to names⁺)
    open Next.Raw.Fixed b⁺ next renaming (Pl to Pl⁺) using ()

    module RowAt (m : Nat) (x : L (suc m)) (y : Placement.Values m x) where
      open Placement m

      -- The fresh list to be named, over an old placement.
      Fresh : Old x → Set (lsuc i)
      Fresh (θ , a , refl) = NewSupply.Placed θ T (λ t → f θ t a , tr E (inv (ρ θ t a)) (y t))

      Different : Σ (Old x) (Choices x y) → Set i
      Different ((θ , a , refl) , w , z) = NewSupply.Distinct θ T w (λ t → fst (z t))

      private
        different-prop : (u : Σ (Old x) (Choices x y)) (v w : Different u) → v ≡ w
        different-prop ((θ , a , refl) , w , z) = G.distinct-prop (θ , w) _

        -- The comparison of slots changes the label path, not the name.
        same : (θ : Θ) (w : New.Θ θ) (a : A θ zero) {l : L zero} (r : α θ a ≡ l) {e : E l}
          (z : Σ (Fibre (Q.AtChoice.g θ w) a) λ z → tr E r (Q.AtChoice.ε θ w a z) ≡ e) →
          fst (to (Q.AtChoice.slot θ w a r e) z) ≡ fst (fst z)
        same θ w a refl z = refl

        slot-tag : (θ : Θ) (w : New.Θ θ) (a : A θ (suc m)) (z : (t : T) → Fibre (Q.AtChoice.g θ w) (f θ t a))
          (t : T) → New.τ θ w (fst (to (Q.AtChoice.slot θ w (f θ t a) (ρ θ t a) _) (z t , refl))) ≡
                    New.τ θ w (fst (z t))
        slot-tag θ w a z t = ap (New.τ θ w) (same θ w (f θ t a) (ρ θ t a) (z t , refl))

        forth : (u : Next.Raw.Fixed.Pl b⁺ all m (x , y)) →
          G.Good (fst u) (tag (fst u) (fst (snd u))) → Different (to (placement x y) u)
        forth ((θ , w) , (a , z) , refl) g r t q = G.distinct (θ , w) _ g r t
          (move (slot-tag θ w a z r) (slot-tag θ w a z t) q)

        back : (u : Next.Raw.Fixed.Pl b⁺ all m (x , y)) →
          Different (to (placement x y) u) → G.Good (fst u) (tag (fst u) (fst (snd u)))
        back ((θ , w) , (a , z) , refl) v = G.good (θ , w) _ λ r t q → v r t
          (move (inv (slot-tag θ w a z r)) (inv (slot-tag θ w a z t)) q)

        regroup : Iso (Σ (Σ (Old x) (Choices x y)) Different) (Σ (Old x) Fresh)
        regroup = iso
          (λ { (((θ , a , refl) , w , z) , v) → (θ , a , refl) , w , ((λ t → fst (z t)) , v) , (λ t → snd (z t)) })
          (λ { ((θ , a , refl) , w , (n , v) , q) → ((θ , a , refl) , w , (λ t → n t , q t)) , v })
          (λ { (((θ , a , refl) , w , z) , v) → refl })
          (λ { ((θ , a , refl) , w , (n , v) , q) → refl })

      placement⁺ : Iso (Pl⁺ m (x , y)) (Σ (Old x) Fresh)
      placement⁺ = thenIso (Kept.kept m (x , y)) (thenIso
        (alongΣ-prop (placement x y) (λ u → G.good-prop (fst u) (tag (fst u) (fst (snd u)))) different-prop forth back) regroup)

    module Preserve (vu : FunExt (lsuc i) i) (vv : FunExt (lsuc i) (lsuc i))
                    (old : (m : Nat) (x : L m) → Adequate (Pl m x))
                    (enough : (θ : Θ) → NewSupply.Enough θ) where
      opaque
        adequate⁺ : (m : Nat) (u : L⁺ m) → Adequate (Pl⁺ m u)
        adequate⁺ m (x , y) = alongIso vu (RowAt.placement⁺ m x y)
          (sum vu vv (old (suc m) x)
            (λ { (θ , a , refl) → enough θ _ (finite ext₀ (σ zero) (σ (suc m))) _ }))
