{-# OPTIONS --without-K --two-level #-}

-- Compare the limit of the tower with the homotopy limit of the reference,
-- assuming that ℕᵉ is cofibrant.
module Limit where

open import Agda.Primitive using (Level; lsuc)
open import HoTT.Reindex
open import Construction using (module Tower)
open import Construction.Supply using (NameClass; Operation)
open import Construction.Fillers using (everything)
open import Target using (height)
open import Sections using (module Over)
open import 2LTT_C.Semisimplicial.Fibrancy using (trunc)
open import 2LTT_C.Semisimplicial.Untruncated using (SST-holim; proj-holim)
open import 2LTT_C.Cofibration.isCofibrant using (isCofibrant)
open import 2LTT_C.Exotypes.Naturals using (ℕᵉ; succᵉ)
import 2LTT_C.Types.Sigma as Ref

module FromFinite (i : Level) {j ℓ : Level} (𝒩 : NameClass i j ℓ)
                  (ext : ∀ {a b} → FunExt a b)
                  (supplies : Operation 𝒩 (everything i))
                  (cof : isCofibrant ℕᵉ (lsuc i)) where
  open Tower i 𝒩 ext (everything i) supplies using (drop)
  open Target.Target i 𝒩 ext supplies using (Comparison)
  open Over cof

  -- The limit of the tower over the inner numbers.
  Inner : Set (lsuc i)
  Inner = InnerLimit ext drop

  -- The library's limit is the general one for the tower of truncations.
  private
    unpack : Iso (Limit (trunc i)) (SST-holim i cof)
    unpack = iso (λ z → fst z Ref., snd z) (λ z → Ref.pr1 z , Ref.pr2 z)
                 (λ _ → refl) (λ _ → refl)

  module _ (finite : Comparison) where
    open Comparison finite

    limit : Iso Inner (SST-holim i cof)
    limit = from-inner ext drop then
            levelwise (λ n → drop (height n)) (λ n → trunc i (succᵉ n)) e drop-square then
            shift (trunc i) then
            unpack

    -- At each finite height, the comparison of limits is the finite comparison.
    projection : (n : ℕᵉ) (X : Inner) →
                 proj-holim i cof (succᵉ n) (to limit X) ≡ to (e n) (fst X (height n))
    projection n X =
      at-make _ (succᵉ n) ∙ at-make _ n ∙ ap (to (e n)) (at-make _ n)
