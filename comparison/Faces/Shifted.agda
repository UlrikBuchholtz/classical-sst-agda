{-# OPTIONS --without-K --two-level #-}

-- Align the size of each bank row with the size of a reference simplex.
module Faces.Shifted where

open import Agda.Primitive using (Level; lzero; lsuc; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (_,_; fst; snd; refl; FunExt; tr; inv)
open import HoTT.Equivalence using (Iso; iso; alongΣ; _then_)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Move using (module At)
open import Construction.Update using (module Update)
open import Construction.Fillers using (Operation; everything)
open import Construction.Iteration using (module Iterate)
open import Strict.Update using (Strict; module Extend)
open import Strict.Iteration using (module Outer)
open import Strict.Placed using (module Presentation)
open import Target using (height)
open import Faces.Tags using (faceTag)
open import Faces.Rows using (module Reindex; module Conversion)
open import 2LTT_C.Semisimplicial.Fibrancy using
  (ℕᵉ; zeroᵉ; succᵉ; Face; SSTᵉ; Map-is-fibrant; restrict; c; ic; _=ᵉ_; reflᵉ;
   exo-ap; exo-concat; _,ᵉ_)
open import 2LTT_C.Types.Id_Type using (=ᵉ-to-Id)

private
  variable
    a b d a′ b′ d′ : Nat

-- Change the two sizes of a tag, from the library indices to the bank.
cast : c a =ᵉ c a′ → c b =ᵉ c b′ → Tag a′ b′ → Tag a b
cast reflᵉ reflᵉ t = t

offset : ℕᵉ → ℕᵉ → ℕᵉ
offset n zeroᵉ = n
offset n (succᵉ m) = succᵉ (offset n m)

module Sizing {i : Level} {Y : Set i} (E : Y → Set i) where
  sections : (p : c a =ᵉ c a′) (q : c b =ᵉ c b′) (B : Tag a b → Y) →
             Iso ((t : Tag a b) → E (B t)) ((t : Tag a′ b′) → E (B (cast p q t)))
  sections reflᵉ reflᵉ B = iso (λ u → u) (λ u → u) (λ _ → refl) (λ _ → refl)

  law : (p : c a =ᵉ c a′) (q : c b =ᵉ c b′) (r : c d =ᵉ c d′)
        (s : Tag d′ b′) (B : Tag a b → Y) (D : Tag a d → Y)
        (h : ∀ t → c (B (cast r q s ∘ t)) =ᵉ c (D t)) →
        ∀ t → c (B (cast p q (s ∘ t))) =ᵉ c (D (cast p r t))
  law reflᵉ reflᵉ reflᵉ s B D h = h

  -- The left side changes sizes AFTER the actual update, the right before it.
  commute : (p : c a =ᵉ c a′) (q : c b =ᵉ c b′) (r : c d =ᵉ c d′)
            (s : Tag d′ b′) (B : Tag a b → Y) (D : Tag a d → Y)
            (h : ∀ t → c (B (cast r q s ∘ t)) =ᵉ c (D t)) (u : ∀ t → E (B t)) →
            c (Iso.to (sections p r D)
              (λ t → tr E (=ᵉ-to-Id (h t)) (u (cast r q s ∘ t)))) =ᵉ
            c (λ t → tr E (=ᵉ-to-Id (law p q r s B D h t))
                        (Iso.to (sections p q B) u (s ∘ t)))
  commute reflᵉ reflᵉ reflᵉ s B D h u = reflᵉ

module Compare {i : Level} (n : ℕᵉ) (X : SSTᵉ i n) where
  module M (v : ℕᵉ) = Conversion (Map-is-fibrant i n X (succᵉ v))

  record Rows (σ : Nat → Nat) (bank : At.Bank i σ) : SSet i where
    open At.Bank bank
    field
      row : (m v : ℕᵉ) → c (σ (height m)) =ᵉ c (height v) →
            Iso (L (height m)) (M.Match v)
      square : (m j v w : ℕᵉ) (q : c (σ (height m)) =ᵉ c (height v))
               (r : c (σ (height j)) =ᵉ c (height w))
               (f : Face (succᵉ v) (succᵉ w)) (x : L (height m)) →
               M.unpack w (c (Iso.to (row j w r)
                 (F {height j} {height m} (cast r q (faceTag f)) x))) =ᵉ
               restrict i n X (M.unpack v (c (Iso.to (row m v q) x))) f

module Step {i : Level} (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
            (n : ℕᵉ) (X : SSTᵉ i n) (σ : Nat → Nat) (bank : At.Bank i σ)
            (raw : Strict σ bank) (E : At.Bank.L bank zero → Set i)
            (p : c (σ zero) =ᵉ c (height n)) (old : Compare.Rows n X σ bank) where
  open At.Bank bank
  open Compare.Rows old
  open Extend i σ bank raw E using (table)
  open Update.Extend i σ bank E table using (L⁺; F⁺; b⁺)
  open Sizing E
  module R = Reindex ext₀ ext n X E (row zeroᵉ n p)
  open R.Step

  module AtRow (m v : ℕᵉ) (q : c (σ (suc (height m))) =ᵉ c (height v)) where
    B : L (suc (height m)) → Tag (σ zero) (σ (suc (height m))) → L zero
    B x t = F {zero} {suc (height m)} t x

    module Aligned = Row v (row (succᵉ m) v q) (λ x t → B x (cast p q t))
                         (λ x g → square (succᵉ m) zeroᵉ v n q p g x)

    whole⁺ : Iso (L⁺ (height m)) (New.Match v)
    whole⁺ = alongΣ (λ x → sections p q (B x)) then Aligned.whole

  module Along (m j v w : ℕᵉ) (q : c (σ (suc (height m))) =ᵉ c (height v))
               (r : c (σ (suc (height j))) =ᵉ c (height w))
               (f : Face (succᵉ v) (succᵉ w)) (z : L⁺ (height m)) where
    module V = AtRow m v q
    module W = AtRow j w r
    private
      s : Tag (σ (suc (height j))) (σ (suc (height m)))
      s = cast r q (faceTag f)
      x : L (suc (height m))
      x = fst z
      y : L (suc (height j))
      y = F {suc (height j)} {suc (height m)} s x
      h : ∀ t → c (V.B x (s ∘ t)) =ᵉ c (W.B y t)
      h = λ t → raw (suc (height m)) (suc (height j)) zero s t x

    module A = Renew f (row (succᵉ m) v q) (row (succᵉ j) w r)
      (λ a t → V.B a (cast p q t)) (λ a t → W.B a (cast p r t))
      (λ a g → square (succᵉ m) zeroᵉ v n q p g a)
      (λ a g → square (succᵉ j) zeroᵉ w n r p g a)
      x y (square (succᵉ m) (succᵉ j) v w q r f x)
      (law p q r (faceTag f) (V.B x) (W.B y) h)
      (Iso.to (sections p q (V.B x)) (snd z))

    shifted-square : New.unpack w
                       (c (Iso.to W.whole⁺ (F⁺ {height j} {height m} s z))) =ᵉ
                     restrict i (succᵉ n) (X ,ᵉ R.family)
                       (New.unpack v (c (Iso.to V.whole⁺ z))) f
    shifted-square =
      exo-concat (exo-ap (λ t → New.unpack w (c (Iso.to W.Aligned.whole (y , ic t))))
                   (commute p q r (faceTag f) (V.B x) (W.B y) h (snd z))) A.row-square

  next : Compare.Rows (succᵉ n) (X ,ᵉ R.family) (λ m → σ (suc m)) b⁺
  next .Compare.Rows.row = AtRow.whole⁺
  next .Compare.Rows.square = Along.shifted-square

module Iterated (i : Level) (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
                (down : FunExt i lzero) (uu : FunExt i i) (vu : FunExt (lsuc i) i)
                (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
                (supplies : Operation (everything i)) where
  open Outer i ext₀ ext down uu vu uv vv supplies
  open Iterate i using (Stage)

  sizes : ℕᵉ → Nat → Nat
  sizes k = Stage.σ (Run.run (height k))

  slide : (k : ℕᵉ) (m : Nat) → c (sizes k (suc m)) =ᵉ c (suc (sizes k m))
  slide zeroᵉ m = reflᵉ
  slide (succᵉ k) m = slide k (suc m)

  boundary : (k : ℕᵉ) → c (sizes k zero) =ᵉ c (height (succᵉ k))
  boundary zeroᵉ = reflᵉ
  boundary (succᵉ k) = exo-concat (slide k zero) (exo-ap (λ z → c (suc (ic z))) (boundary k))

  align : (k m : ℕᵉ) →
          c (sizes k (height m)) =ᵉ c (height (offset (succᵉ k) m))
  align k zeroᵉ = boundary k
  align k (succᵉ m) = exo-concat (slide k (height m)) (exo-ap (λ z → c (suc (ic z))) (align k m))

  module Advance (k : ℕᵉ) (x : Run.F (height k)) (E : Run.M (height k) x → Set i)
                 (X : SSTᵉ i (succᵉ k))
                 (old : Compare.Rows (succᵉ k) X (sizes k)
                          (Presentation.b (Compared.aux (iterate k x)))) where
    open Compared (iterate k x)
    module S = Step ext₀ ext (succᵉ k) X (sizes k) (Presentation.b aux) (Presentation.raw aux)
      (tr Family (inv agrees) E) (boundary k) old

    -- The bank in this target is the one produced by the actual outer iteration.
    renewed : Compare.Rows (succᵉ (succᵉ k)) (X ,ᵉ S.R.family) (sizes (succᵉ k))
                (Presentation.b (Compared.aux (iterate (succᵉ k) (x , E))))
    renewed = S.next
