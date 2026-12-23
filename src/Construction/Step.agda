{-# OPTIONS --safe --without-K #-}

-- Extend the bank using the whole move, and split each placement over its old pin.
module Construction.Step where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Sets using (IsSet; module Closure)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Move using (module At)
open import HoTT.Equivalence using (Iso; iso; alongΣ; Fibre; alongΠ) renaming (_then_ to thenIso)
open import HoTT.Fibres using (slots; module Total)
open import Construction.Update using (module Update)
open import Construction.Composition using (module Compose)

module Step (i : Level) (σ : Nat → Nat) (b : At.Bank i σ)
            (n : At.Raw.System i σ b) (ext : FunExt lzero i)
            (E : At.Bank.L b zero → Set i) where
  open At i σ
  open Bank b
  open Raw b
  open System n
  open Fixed n
  module Next = At i (λ m → σ (suc m))

  Y : Θ → Set i
  Y θ = Σ (A θ zero) λ a → E (α θ a)

  -- A single w is used for every slot in every row at θ.
  module Supply (W : Θ → Set (lsuc i)) (B : (θ : Θ) → W θ → Set i)
                (h : (θ : Θ) (w : W θ) → B θ w → Y θ)
                (names : (θ : Θ) (m : Nat) → IsSet (A θ m))
                (sources : (θ : Θ) (w : W θ) → IsSet (B θ w)) where

    module AtChoice (θ : Θ) (w : W θ) where
      g : B θ w → A θ zero
      g t = fst (h θ w t)

      ε : (a : A θ zero) → Fibre g a → E (α θ a)
      ε a (t , p) = tr (λ x → E (α θ x)) p (snd (h θ w t))

      slot : (a : A θ zero) {x : L zero} (r : α θ a ≡ x) (y : E x) →
             Iso (Σ (Fibre g a) λ z → tr E r (ε a z) ≡ y)
                 (Fibre (h θ w) (a , tr E (inv r) y))
      slot a refl y = Total.total (λ x → E (α θ x)) (h θ w) a y

    -- Expose the dependence on the whole move for the later comparison
    -- with a reflexive finite run.
    module Advance (v : Move) where
      open Update.Extend i σ b E (fst v) public

      module For (θ : Θ) (w : W θ) where
        open AtChoice θ w
        open Lift (A θ) (α θ) (f θ) (ρ θ) (c θ {zero}) (square v θ)
                  (Fibre g) ε public

        slot-set : (a : A θ zero) → IsSet (Fibre g a)
        slot-set a = Closure.setΣ (λ z → g z ≡ a) (sources θ w) (λ _ → Closure.prop-set (names θ zero))

        names⁺ : (m : Nat) → IsSet (A⁺ m)
        names⁺ m = Closure.setΣ _ (names θ (suc m))
          (λ a → Closure.setΠ ext _ (λ t → slot-set (f θ t a)))

        open Compose.For ext σ (A θ) (f θ) (c θ) (tet θ) (Fibre g) public using (c⁺; c⁺-fst)

        -- Both composites are paths of names. No truncation of labels is used.
        tet⁺ : ∀ {r k d m} (s : Tag (σ (suc d)) (σ (suc m)))
                 (l : Tag (σ (suc k)) (σ (suc d))) (t : Tag (σ (suc r)) (σ (suc k)))
                 (u : A⁺ m) →
                 c⁺ (s ∘ l) t u ∙ ap (f⁺ t) (c⁺ s l u) ≡
                 c⁺ s (l ∘ t) u ∙ c⁺ l t (f⁺ s u)
        tet⁺ {r} s l t u = names⁺ r _ _

      system⁺ : Next.Raw.System b⁺
      system⁺ = record
        { Θ = Σ Θ W
        ; A = λ p → For.A⁺ (fst p) (snd p)
        ; α = λ p → For.α⁺ (fst p) (snd p)
        ; f = λ p → For.f⁺ (fst p) (snd p)
        ; ρ = λ p → For.ρ⁺ (fst p) (snd p) ext
        ; c = λ p → For.c⁺ (fst p) (snd p)
        ; tet = λ p → For.tet⁺ (fst p) (snd p)
        }

      module Placement (m : Nat) where
        T : Set
        T = Tag (σ zero) (σ (suc m))

        Values : L (suc m) → Set i
        Values x = (t : T) → E (F t x)

        Old : L (suc m) → Set (lsuc i)
        Old = Pl (suc m)

        New : L⁺ m → Set (lsuc i)
        New u = Σ (Σ Θ W) λ p → Σ (For.A⁺ (fst p) (snd p) m) λ z →
                  For.α⁺ (fst p) (snd p) z ≡ u

        -- Only the old pin is eliminated here. The supplied w stays
        -- outside the product, even if two slots have the same target.
        Residual Choices : (x : L (suc m)) → Values x → Old x → Set (lsuc i)
        Residual .(α θ a) y (θ , a , refl) =
          Σ (W θ) λ w → Σ ((t : T) → Fibre (AtChoice.g θ w) (f θ t a)) λ z →
            snd (For.α⁺ θ w (a , z)) ≡ y
        Choices .(α θ a) y (θ , a , refl) =
          Σ (W θ) λ w → (t : T) →
            Fibre (h θ w) (f θ t a , tr E (inv (ρ θ t a)) (y t))

        compare-slot-list : (x : L (suc m)) (y : Values x) (p : Old x) →
                            Iso (Residual x y p) (Choices x y p)
        compare-slot-list .(α θ a) y (θ , a , refl) = alongΣ λ w →
          thenIso
            (slots {D = λ t → Fibre (AtChoice.g θ w) (f θ t a)}
                   {E = λ t → E (F t (α θ a))} ext
                   (λ t z → tr E (ρ θ t a) (AtChoice.ε θ w (f θ t a) z)) y)
            (alongΠ ext ext λ t → AtChoice.slot θ w (f θ t a) (ρ θ t a) (y t))

        split : (x : L (suc m)) (y : Values x) →
                New (x , y) → Σ (Old x) (Residual x y)
        split x y ((θ , w) , (a , z) , refl) = (θ , a , refl) , w , z , refl

        assemble⁺ : (x : L (suc m)) (y : Values x) →
                    Σ (Old x) (Residual x y) → New (x , y)
        assemble⁺ x y ((θ , a , refl) , w , z , refl) = (θ , w) , (a , z) , refl

        private
          left : (x : L (suc m)) (y : Values x) (u : New (x , y)) →
                 assemble⁺ x y (split x y u) ≡ u
          left x y ((θ , w) , (a , z) , refl) = refl

          right : (x : L (suc m)) (y : Values x) (r : Σ (Old x) (Residual x y)) →
                  split x y (assemble⁺ x y r) ≡ r
          right x y ((θ , a , refl) , w , z , refl) = refl

        placement : (x : L (suc m)) (y : Values x) →
                    Iso (New (x , y)) (Σ (Old x) (Choices x y))
        placement x y = thenIso (iso (split x y) (assemble⁺ x y) (left x y) (right x y))
                                (alongΣ (compare-slot-list x y))

        over : (x : L (suc m)) (y : Values x) (u : New (x , y)) →
               fst (Iso.to (placement x y) u) ≡
                 (fst (fst u) , fst (fst (snd u)) , ap fst (snd (snd u)))
        over x y ((θ , w) , (a , z) , refl) = refl
