{-# OPTIONS --safe --without-K #-}

-- Stable lists make the initial name restrictions compose by conversion.
module Construction.Vertex where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Equivalence using (Iso; iso; alongΣ) renaming (_then_ to thenIso)
open import HoTT.Sets using (IsSet; module Closure)
open import Faces.Columns using (Tag; id; _∘_)
open import Construction.Move using (module At)
open import Construction.Supply using (Supply; module AtSupply)
open import Construction.Adequacy using (alongIso; Adequate)
open import Faces.Finite using (_↪_; Injective)
open import Faces.Classification using (module Classification)
open import Faces.Enumeration using (finite)
open import Faces.Subselection using (module Action)

module Vertex (i : Level) (X : Set i) where
  open At i suc

  -- Shape suc m has m + 2 vertices. Use the original masks throughout.
  bank : Bank
  bank = record { L = λ m → Tag zero (suc m) → X ; F = λ s x t → x (s ∘ t) }

module Lists {i : Level} (ext : FunExt lzero i) (down : FunExt i lzero)
             {J : Set} (indices : IsSet J) {N : Set i} where
  opaque
    unique : (a : J → N) (h k : Injective a) → h ≡ k
    unique a h k = funext ext λ x → funext ext λ y → funext down λ p → indices (h x y p) (k x y p)

-- Keep the injection field stable under every further restriction.
module Stable {i : Level} {N : Set i} (ext₀ : FunExt lzero lzero)
              (ext : FunExt lzero i) (down : FunExt i lzero) where
  open Classification ext₀ using (tags-set)
  open Action ext₀

  Good : {m : Nat} → (Tag zero m → N) → Set i
  Good {m} a = (k : Nat) (s : Tag k m) → Injective (λ (t : Tag zero k) → a (s ∘ t))

  unique : {m : Nat} (a : Tag zero m → N) (p q : Good a) → p ≡ q
  unique a p q = funext ext λ k → funext ext λ s →
    Lists.unique ext down (tags-set zero k) (λ t → a (s ∘ t)) (p k s) (q k s)

  test : {m : Nat} (a : Tag zero m → N) → Iso (Good a) (Injective a)
  test {m} a = iso (λ g → g m id) (λ f k s x y e → cancel s x y (f _ _ e))
                   (λ g → unique a _ g) (λ f → Lists.unique ext down (tags-set zero m) a _ f)

  List : Nat → Set i
  List m = Σ (Tag zero m → N) Good

  select-all : {d m : Nat} → Tag d m → List m → List d
  select-all s a = (λ t → fst a (s ∘ t)) , (λ k l → snd a k (s ∘ l))

  vertices : {m : Nat} → List m → Tag zero m ↪ N
  vertices {m} a = fst a , snd a m id

  sets : IsSet N → (m : Nat) → IsSet (List m)
  sets base m = Closure.setΣ Good (Closure.setΠ ext (λ _ → N) (λ _ → base))
                  (λ a → Closure.prop-set (unique a))

  -- The pin may depend on the whole list of entries.
  under : {m : Nat} (P : (Tag zero m → N) → Set i) →
          Iso (Σ (List m) (λ a → P (fst a))) (Σ (Tag zero m ↪ N) (λ a → P (fst a)))
  under P = iso
    (λ { ((a , g) , p) → (a , Iso.to (test a) g) , p })
    (λ { ((a , f) , p) → (a , Iso.back (test a) f) , p })
    (λ { ((a , g) , p) → ap (λ r → (a , r) , p) (Iso.left (test a) g) })
    (λ { ((a , f) , p) → ap (λ r → (a , r) , p) (Iso.right (test a) f) })

-- The part needed after changing the minimal dimension.
module Witness (i : Level) (σ : Nat → Nat) (b : At.Bank i σ)
               (n : At.Raw.System i σ b) where
  open At.Raw.System n
  record Vertices : Set (lsuc i) where
    field
      V : Θ → Set i
      setV : (θ : Θ) → IsSet (V θ)
      list : (θ : Θ) (m : Nat) → A θ m → Tag zero (σ m) ↪ V θ
      via : (θ : Θ) {d m : Nat} (s : Tag (σ d) (σ m)) (a : A θ m) (t : Tag zero (σ d)) →
            fst (list θ d (f θ s a)) t ≡ fst (list θ m a) (s ∘ t)

module Initial {i : Level} {X : Set i} (S : Supply X)
               (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i) (down : FunExt i lzero) where
  open Supply S
  open AtSupply S using (Placed; pins; Enough)
  open At i suc
  open Vertex i X using (bank)
  open Bank bank
  open Raw bank
  module Atθ (θ : Θ) = Stable {N = N θ} ext₀ ext down

  system : System
  system = record
    { Θ = Θ
    ; A = λ θ m → Atθ.List θ (suc m)
    ; α = λ θ a t → h θ (fst a t)
    ; f = λ θ → Atθ.select-all θ
    ; ρ = λ θ s a → refl
    ; c = λ θ s l a → refl
    ; tet = λ θ s l t a → refl
    }

  open Fixed system

  vertices : Witness.Vertices i suc bank system
  vertices = record
    { V = N ; setV = sets ; list = λ θ m → Atθ.vertices θ ; via = λ θ s a t → refl }

  names-set : (θ : Θ) (m : Nat) → IsSet (System.A system θ m)
  names-set θ m = Atθ.sets θ (sets θ) (suc m)

  literal : Move
  literal = (λ _ → refl) , λ { (row m d s l) θ a → refl }

  placement : (m : Nat) (x : L m) → Iso (Pl m x) (Placed (Tag zero (suc m)) x)
  placement m x = thenIso (alongΣ λ θ → Atθ.under θ (λ a → (λ t → h θ (a t)) ≡ x))
                          (pins ext (Tag zero (suc m)) x)

  module Given (vu : FunExt (lsuc i) i) (enough : Enough) where
    adequate : (m : Nat) (x : L m) → Adequate (Pl m x)
    adequate m x = alongIso vu (placement m x) (enough _ (finite ext₀ zero (suc m)) x)

    module Centre (uv : FunExt i (lsuc i)) where
      open Construct vu uv adequate

      compare : fst move-contr ≡ literal
      compare = snd move-contr literal
