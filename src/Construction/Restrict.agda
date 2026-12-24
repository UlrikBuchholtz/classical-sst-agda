{-# OPTIONS --safe --without-K #-}

-- Keep only the names satisfying a proposition stable under all faces.
-- Labels, their comparisons and the bank are unchanged.
module Construction.Restrict where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat)
open import HoTT.Equivalence using (Iso; iso)
open import HoTT.Sets using (IsSet; module Closure)
open import Faces.Columns using (Tag)
open import Construction.Move using (module At)

module Restrict (i : Level) (σ : Nat → Nat) (b : At.Bank i σ) (n : At.Raw.System i σ b)
    (sets : (θ : At.Raw.System.Θ n) (m : Nat) → IsSet (At.Raw.System.A n θ m))
    (G : (θ : At.Raw.System.Θ n) {m : Nat} → At.Raw.System.A n θ m → Set i)
    (prop : (θ : At.Raw.System.Θ n) {m : Nat} (a : At.Raw.System.A n θ m) (u v : G θ a) → u ≡ v)
    (face : (θ : At.Raw.System.Θ n) {d m : Nat} (s : Tag (σ d) (σ m)) (a : At.Raw.System.A n θ m) →
            G θ a → G θ (At.Raw.System.f n θ s a)) where
  open At i σ
  open Bank b
  open Raw b
  open System n

  good-sets : (θ : Θ) (m : Nat) → IsSet (Σ (A θ m) (G θ))
  good-sets θ m = Closure.setΣ (G θ) (sets θ m) (λ a → Closure.prop-set (prop θ a))

  opaque
    over : (θ : Θ) {m : Nat} {u v : Σ (A θ m) (G θ)} → fst u ≡ fst v → u ≡ v
    over θ {u = a , g} {v = .a , k} refl = ap (λ q → a , q) (prop θ a g k)

  system : System
  system = record
    { Θ = Θ
    ; A = λ θ m → Σ (A θ m) (G θ)
    ; α = λ θ a → α θ (fst a)
    ; f = λ θ s a → f θ s (fst a) , face θ s (fst a) (snd a)
    ; ρ = λ θ s a → ρ θ s (fst a)
    ; c = λ θ s l a → over θ (c θ s l (fst a))
    ; tet = λ θ {n = k} s l t a → good-sets θ k _ _ }

  -- A placement by kept names is a placement with one more property.
  kept : (m : Nat) (x : L m) →
    Iso (Fixed.Pl system m x) (Σ (Fixed.Pl n m x) λ u → G (fst u) (fst (snd u)))
  kept m x = iso (λ { (θ , (a , g) , r) → (θ , a , r) , g })
                 (λ { ((θ , a , r) , g) → θ , (a , g) , r }) (λ _ → refl) (λ _ → refl)
