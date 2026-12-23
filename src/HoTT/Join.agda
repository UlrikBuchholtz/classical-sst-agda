{-# OPTIONS --without-K #-}

-- A join is the pushout of the product projections. Keep the computation
-- paths of the ordinary pushout recursor for the collapsed axes below.
module HoTT.Join where

open import HoTT.Pushout public

module Rec {i j k : Level} {A : Set i} {B : Set j} {C : Set k}
           (l : C → A) (r : C → B) where
  open Span l r

  module _ {d : Level} {Z : Set d} (f : A → Z) (g : B → Z)
           (h : (c : C) → f (l c) ≡ g (r c)) where
    private
      module D = Dep (λ _ → Z)
      data′ : D.Cone
      data′ = g , f , λ c → back (constant-over (glue c) _ _) (h c)

    rec : PO → Z
    rec = back D.up data′

    on-left : ∀ x → rec (inl x) ≡ f x
    on-left x = ap (λ c → fst (snd c) x) (right D.up data′)

module Join {i j : Level} (A : Set i) (B : Set j) =
  Span {C = Σ A (λ _ → B)} fst snd

open Join public using () renaming (PO to _⋆_)

module _ {i j : Level} {A : Set i} {B : Set j} where
  open Join A B public using () renaming (inl to jl; inr to jr; glue to edge)

  join-rec : ∀ {k} {Z : Set k} (f : A → Z) (g : B → Z) →
             (∀ x y → f x ≡ g y) → (A ⋆ B) → Z
  join-rec f g h = Rec.rec fst snd f g (λ z → h (fst z) (snd z))
