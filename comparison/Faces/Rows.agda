{-# OPTIONS --without-K --two-level #-}

-- Extend a comparison of rows and prove its restriction square.
module Faces.Rows where

open import Agda.Primitive using (Level; lzero; SSet)
open import HoTT.Reindex using (Σ; _,_; fst; snd; ap; _∙_; inv; FunExt; tr;
                                Iso; iso; _then_; alongΣ; alongΠ; module Base; change)
open import Faces.Columns using (Tag; _∘_)
open import Target using (height)
open import Faces.Tags using (faceTag; faceTag-⊙)
open import Faces.Products using (module Product; module Compare)
open import 2LTT_C.Semisimplicial.Fibrancy using
  (ℕᵉ; succᵉ; Face; SSTᵉ; Map; restrict; Map-is-fibrant; isFibrant; fibrant-match;
   restrict-⊙; _⊙_;
   fibrant-witness; c; ic; C; _=ᵉ_; reflᵉ; exo-ap; exo-concat; exo-tr; exo-inv;
   Σᵉ; _,ᵉ_; pr1ᵉ; pr2ᵉ; funextᵉ; _≅_; ≅-sym; ≅-trans; Σᵉ-iso-cong')
open import 2LTT_C.Types.Id_Type using (=ᵉ-to-Id)

module Conversion {i : Level} {A : SSet i} (w : isFibrant A) where
  Match : Set i
  Match = fibrant-match w

  pack : A → C Match
  pack = pr1ᵉ (fibrant-witness w)

  unpack : C Match → A
  unpack = pr1ᵉ (pr2ᵉ (fibrant-witness w))

  recover : (x : A) → unpack (pack x) =ᵉ x
  recover x = pr1ᵉ (pr2ᵉ (pr2ᵉ (fibrant-witness w))) x

  module Sum {B : A → SSet i} (v : (a : A) → isFibrant (B a))
             (t : isFibrant (Σᵉ A B)) where
    D : Match → Set i
    D x = fibrant-match (v (unpack (c x)))

    expand : Σᵉ (C Match) (λ x → C (D (ic x))) ≅ Σᵉ A B
    expand = Σᵉ-iso-cong' (≅-sym (fibrant-witness w)) (λ x → ≅-sym (fibrant-witness (v (unpack x))))

    -- Unpack both coordinates first, then use the actual total witness.
    convert : Σᵉ (C Match) (λ x → C (D (ic x))) ≅ C (fibrant-match t)
    convert = ≅-trans expand (fibrant-witness t)

    total : Iso (Σ Match D) (fibrant-match t)
    total = iso (λ z → ic (pr1ᵉ convert (c (fst z) ,ᵉ c (snd z))))
                (λ x → let p = pr1ᵉ (pr2ᵉ convert) (c x) in ic (pr1ᵉ p) , ic (pr2ᵉ p))
                (λ z → =ᵉ-to-Id (exo-ap (λ p → c (ic (pr1ᵉ p) , ic (pr2ᵉ p)))
                  (pr1ᵉ (pr2ᵉ (pr2ᵉ convert)) (c (fst z) ,ᵉ c (snd z)))))
                (λ x → =ᵉ-to-Id (pr2ᵉ (pr2ᵉ (pr2ᵉ convert)) (c x)))

module Extend {i : Level} (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
              (n : ℕᵉ) (X : SSTᵉ i n) (A : Map i n X (succᵉ n) → Set i)
              {Y : Set i} (E : Y → Set i) (R : Y → Map i n X (succᵉ n))
              (lift : (y : Y) → Iso (E y) (A (R y))) where
  module Old (v : ℕᵉ) = Conversion (Map-is-fibrant i n X (succᵉ v))
  module New (v : ℕᵉ) = Conversion (Map-is-fibrant i (succᵉ n) (X ,ᵉ A) (succᵉ v))

  T : ℕᵉ → Set
  T v = Tag (height n) (height v)

  module Fibre (v : ℕᵉ) (B : T v → Y) where
    Source : Set i
    Source = (a : T v) → E (B a)

    index : Face (succᵉ v) (succᵉ n) → Map i n X (succᵉ n)
    index g = R (B (faceTag g))

    module Cells (t : Face (succᵉ v) (succᵉ n) → Map i n X (succᵉ n)) =
      Product (λ g → A (t g))

    align : (t : Face (succᵉ v) (succᵉ n) → Map i n X (succᵉ n)) → index =ᵉ t →
            Iso Source (Cells.Match t)
    align ._ reflᵉ = alongΠ ext ext (λ a → lift (B a)) then
                     Compare.face-product ext₀ ext v n (λ a → A (R (B a)))

    -- The second equality of indices need not compute from funextᵉ.
    aligned-entry : (t : Face (succᵉ v) (succᵉ n) → Map i n X (succᵉ n)) (q : index =ᵉ t)
                    (u : Source) (g : Face (succᵉ v) (succᵉ n)) (p : index g =ᵉ t g) →
                    Cells.unpack t (c (Iso.to (align t q) u)) g =ᵉ
                    exo-tr (λ x → C (A x)) p (c (Iso.to (lift (B (faceTag g))) (u (faceTag g))))
    aligned-entry ._ reflᵉ u g reflᵉ =
      Compare.at-face ext₀ ext v n (λ a → A (R (B a))) (λ a → Iso.to (lift (B a)) (u a)) g

    -- The pointwise formula for the new coordinates of the reference row.
    values : (σ : Map i n X (succᵉ v)) →
             ((g : Face (succᵉ v) (succᵉ n)) → index g =ᵉ restrict i n X σ g) →
             Source → (g : Face (succᵉ v) (succᵉ n)) → C (A (restrict i n X σ g))
    values σ q u g = exo-tr (λ z → C (A z)) (q g)
                       (c (Iso.to (lift (B (faceTag g))) (u (faceTag g))))

    -- Compare transport at a composite face to transport in the strict
    -- table. The outer paths may be chosen independently.
    commute : (u : Source) {a b : T v} (e : c a =ᵉ c b) {y : Y} (h : c (B b) =ᵉ c y)
              {s t : Map i n X (succᵉ n)} (p : R (B a) =ᵉ s) (k : s =ᵉ t) (q : R y =ᵉ t) →
              exo-tr (λ z → C (A z)) k
                (exo-tr (λ z → C (A z)) p (c (Iso.to (lift (B a)) (u a)))) =ᵉ
              exo-tr (λ z → C (A z)) q (c (Iso.to (lift y) (tr E (=ᵉ-to-Id h) (u b))))
    commute u reflᵉ reflᵉ reflᵉ reflᵉ reflᵉ = reflᵉ

  module Row (v : ℕᵉ) {L : Set i} (old : Iso L (Old.Match v)) (B : L → T v → Y)
             (nat : (x : L) (g : Face (succᵉ v) (succᵉ n)) →
                    R (B x (faceTag g)) =ᵉ restrict i n X (Old.unpack v (c (Iso.to old x))) g) where
    module Out (σ : Map i n X (succᵉ v)) = Product {v = succᵉ v} {m = succᵉ n}
      (λ g → A (restrict i n X σ g))
    module Pair = Old.Sum v {B = Out.Outer} Out.witness
      (Map-is-fibrant i (succᵉ n) (X ,ᵉ A) (succᵉ v))

    cells : (x : L) → Iso (Fibre.Source v (B x)) (Pair.D (Iso.to old x))
    cells x = Fibre.align v (B x) (restrict i n X (Old.unpack v (c (Iso.to old x)))) (funextᵉ (nat x))

    whole : Iso (Σ L (λ x → Fibre.Source v (B x))) (New.Match v)
    whole = alongΣ cells then Base.reindex old Pair.D then Pair.total

    realise : (x : L) (u : Fibre.Source v (B x)) →
              let σ = Old.unpack v (c (Iso.to old x))
              in New.unpack v (c (Iso.to whole (x , u))) =ᵉ
                 (σ ,ᵉ Fibre.values v (B x) σ (nat x) u)
    realise x u =
      let σ = Old.unpack v (c (Iso.to old x))
      in exo-concat (New.recover v (σ ,ᵉ Out.unpack σ (c (Iso.to (cells x) u))))
           (exo-ap (λ a → σ ,ᵉ a) (funextᵉ λ g →
             Fibre.aligned-entry v (B x) (restrict i n X σ) (funextᵉ (nat x)) u g (nat x g)))

  module Renew {v w : ℕᵉ} {L K : Set i} (f : Face (succᵉ v) (succᵉ w))
               (e : Iso L (Old.Match v)) (d : Iso K (Old.Match w))
               (B : L → T v → Y) (D : K → T w → Y)
               (before : (x : L) (g : Face (succᵉ v) (succᵉ n)) →
                         R (B x (faceTag g)) =ᵉ restrict i n X (Old.unpack v (c (Iso.to e x))) g)
               (after : (y : K) (g : Face (succᵉ w) (succᵉ n)) →
                        R (D y (faceTag g)) =ᵉ restrict i n X (Old.unpack w (c (Iso.to d y))) g)
               (x : L) (y : K)
               (base : Old.unpack w (c (Iso.to d y)) =ᵉ
                       restrict i n X (Old.unpack v (c (Iso.to e x))) f)
               (strict : (a : T w) → c (B x (faceTag f ∘ a)) =ᵉ c (D y a))
               (u : Fibre.Source v (B x)) where
    module V = Row v e B before
    module W = Row w d D after

    along-tag : Fibre.Source w (D y)
    along-tag a = tr E (=ᵉ-to-Id (strict a)) (u (faceTag f ∘ a))

    private
      σ = Old.unpack v (c (Iso.to e x))

      -- Vary the old row together with its outgoing comparisons.
      change-base : (τ : Map i n X (succᵉ w)) → τ =ᵉ restrict i n X σ f →
                    (q : (g : Face (succᵉ w) (succᵉ n)) →
                         R (D y (faceTag g)) =ᵉ restrict i n X τ g) →
                    (τ ,ᵉ Fibre.values w (D y) τ q along-tag) =ᵉ
                    restrict i (succᵉ n) (X ,ᵉ A) (σ ,ᵉ Fibre.values v (B x) σ (before x) u) f
      change-base ._ reflᵉ q = exo-ap (λ a → restrict i n X σ f ,ᵉ a) (funextᵉ λ g →
        exo-inv (Fibre.commute v (B x) u (faceTag-⊙ f g) (strict (faceTag g))
                   (before x (f ⊙ g)) (restrict-⊙ i n X σ f g) (q g)))

    row-square : New.unpack w (c (Iso.to W.whole (y , along-tag))) =ᵉ
                 restrict i (succᵉ n) (X ,ᵉ A) (New.unpack v (c (Iso.to V.whole (x , u)))) f
    row-square = exo-concat (W.realise y along-tag)
                   (exo-concat (change-base (Old.unpack w (c (Iso.to d y))) base (after y))
                     (exo-ap (λ z → restrict i (succᵉ n) (X ,ᵉ A) z f) (exo-inv (V.realise x u))))

-- For a family pulled back by the inverse boundary comparison, lift is derived.
module Reindex {i : Level} (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
               (n : ℕᵉ) (X : SSTᵉ i n) {Y : Set i} (E : Y → Set i)
               (e : Iso Y (fibrant-match (Map-is-fibrant i n X (succᵉ n)))) where
  module M = Conversion (Map-is-fibrant i n X (succᵉ n))

  read : Y → Map i n X (succᵉ n)
  read y = M.unpack (c (Iso.to e y))

  family : Map i n X (succᵉ n) → Set i
  family σ = E (Iso.back e (ic (M.pack σ)))

  fibre-iso : (y : Y) → Iso (E y) (family (read y))
  fibre-iso y = let w = fibrant-witness (Map-is-fibrant i n X (succᵉ n)) in
                change E (inv (ap (Iso.back e) (=ᵉ-to-Id (pr2ᵉ (pr2ᵉ (pr2ᵉ w)) (c (Iso.to e y)))) ∙ Iso.left e y))

  module Step = Extend ext₀ ext n X family E read fibre-iso
