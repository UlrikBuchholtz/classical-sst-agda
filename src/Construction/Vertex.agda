{-# OPTIONS --safe --without-K #-}

-- Stable lists make the initial name restrictions compose by conversion.
module Construction.Vertex where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Equivalence using (Iso; iso; alongΣ) renaming (_then_ to thenIso)
open import HoTT.Sets using (IsSet; module Closure)
open import Faces.Columns using (Tag; _∘_)
open import Faces.Enumeration using (finite)
open import Faces.Subselection using (module Stable)
open import Construction.Move using (module At)
open import Construction.Supply using (Supply; module AtSupply)
open import Construction.Adequacy using (alongIso; Adequate)

module Vertex (i : Level) (X : Set i) where
  open At i suc

  -- Shape suc m has m + 2 vertices. Use the original masks throughout.
  bank : Bank
  bank = record { L = λ m → Tag zero (suc m) → X ; F = λ s x t → x (s ∘ t) }

module Initial {i : Level} {X : Set i} (S : Supply X)
               (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i) (down : FunExt i lzero) where
  open Supply S
  open AtSupply S using (Distinct; Placed; pins; Enough)
  open At i suc
  open Vertex i X using (bank)
  open Bank bank
  open Raw bank
  module G (θ : Θ) = Stable {K = K θ} ext₀ ext down

  -- Names of all vertices, with different tags.
  List : Θ → Nat → Set i
  List θ m = Σ (Tag zero m → N θ) λ a → G.Good θ (λ t → τ θ (a t))

  system : System
  system = record
    { Θ = Θ
    ; A = λ θ m → List θ (suc m)
    ; α = λ θ a t → h θ (fst a t)
    ; f = λ θ s a → (λ t → fst a (s ∘ t)) , (λ k l → snd a k (s ∘ l))
    ; ρ = λ θ s a → refl
    ; c = λ θ s l a → refl
    ; tet = λ θ s l t a → refl
    }

  open Fixed system

  names-set : (θ : Θ) (m : Nat) → IsSet (System.A system θ m)
  names-set θ m = Closure.setΣ _ (Closure.setΠ ext (λ _ → N θ) (λ _ → sets θ))
    (λ a → Closure.prop-set (G.good-prop θ (λ t → τ θ (a t))))

  -- The pin may depend on the whole list of entries.
  under : (θ : Θ) {m : Nat} (P : (Tag zero m → N θ) → Set i) →
          Iso (Σ (List θ m) (λ a → P (fst a)))
              (Σ (Σ (Tag zero m → N θ) (Distinct (Tag zero m) θ)) (λ a → P (fst a)))
  under θ P = iso
    (λ { ((a , g) , p) → (a , G.distinct θ _ g) , p })
    (λ { ((a , v) , p) → (a , G.good θ _ v) , p })
    (λ { ((a , g) , p) → ap (λ r → (a , r) , p) (G.good-prop θ (λ t → τ θ (a t)) _ g) })
    (λ { ((a , v) , p) → ap (λ r → (a , r) , p) (G.distinct-prop θ _ _ v) })

  placement : (m : Nat) (x : L m) → Iso (Pl m x) (Placed (Tag zero (suc m)) x)
  placement m x = thenIso (alongΣ λ θ → under θ (λ a → (λ t → h θ (a t)) ≡ x))
                          (pins ext (Tag zero (suc m)) x)

  module Given (vu : FunExt (lsuc i) i) (enough : Enough) where
    adequate : (m : Nat) (x : L m) → Adequate (Pl m x)
    adequate m x = alongIso vu (placement m x) (enough _ (finite ext₀ zero (suc m)) x)
