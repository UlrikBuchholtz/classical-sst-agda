{-# OPTIONS --without-K #-}

-- Keep the entire cocone equation variable so the path carrying the
-- mark is precisely Seq.generator.
module HoTT.Pullback where

open import HoTT.Flattening public

private
  same-stages : ∀ {i j} (D : Sequence i) {Z : Set j} (e : Seq.Colim D ≃ Z)
    (t : (n : ℕ) → fst D n → fst D (suc n)) (p : snd D ≡ t) (n : ℕ) (w : fst D n) →
    fst (tr (λ m → Seq.Colim (fst D , m) ≃ Z) p e) (Seq.ι (fst D , t) n w) ≡
    fst e (Seq.ι D n w)
  same-stages D e ._ refl n w = refl

module Pullback {i j k : Level} (D : Sequence i) {Y : Set j} (P : Y → Set k) where
  open Seq D hiding (generator)

  diagram : Cone Y → Sequence (i ⊔ k)
  diagram c = (λ n → Σ (fst D n) (λ x → P (fst c n x))) ,
              λ n w → snd D n (fst w) , tr P (snd c n (fst w)) (snd w)

  private
    module Map (f : Colim → Y) where
      module T = Total D (λ x → P (f x))
      Target = Σ Colim (λ x → P (f x))

      along : {x y : Colim} (p : x ≡ y) (u : P (f x)) →
              tr (λ z → P (f z)) p u ≡ tr P (ap f p) u
      along refl u = refl

      transitions : snd T.diagram ≡ snd (diagram (restrict f))
      transitions = fe λ n → fe λ w → ap (λ v → snd D n (fst w) , v) (along (glue n (fst w)) (snd w))

      at-map : Seq.Colim (diagram (restrict f)) ≃ Target
      at-map = tr (λ m → Seq.Colim (fst T.diagram , m) ≃ Target) transitions T.flatten

      change : (c : Cone Y) → restrict f ≡ c → Seq.Colim (diagram c) ≃ Target
      change ._ refl = at-map

      compute : (c : Cone Y) (q : restrict f ≡ c) (n : ℕ) (x : fst D n) (u : P (fst c n x)) →
        fst (change c q) (Seq.ι (diagram c) n (x , u)) ≡
        (ι n x , tr P (inv (ap (λ d → fst d n x) q)) u)
      compute ._ refl n x u =
        same-stages T.diagram T.flatten (snd (diagram (restrict f))) transitions n (x , u) ∙
        T.generator n x u

  compare : (c : Cone Y) → Seq.Colim (diagram c) ≃ Σ Colim (λ x → P (rec c x))
  compare c = Map.change (rec c) c (β c)

  generator : (c : Cone Y) (n : ℕ) (x : fst D n) (u : P (fst c n x)) →
    fst (compare c) (Seq.ι (diagram c) n (x , u)) ≡
    (ι n x , tr P (inv (Seq.generator D c n x)) u)
  generator c = Map.compute (rec c) c (β c)
