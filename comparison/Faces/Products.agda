{-# OPTIONS --without-K --two-level #-}

-- Compare dependent products on tags with the reference face products.
module Faces.Products where

open import Agda.Primitive using (Level; lzero; SSet)
open import Agda.Builtin.Nat using (Nat)
open import HoTT.Reindex using (Σ; _,_; fst; snd; _≡_; refl; ap; _∙_; FunExt;
                                funext; inv; Iso; iso; retarget; _then_; module Base)
open import Faces.Columns using (Tag; tag; Bits)
open Tag using (bits)
open import Faces.Classification using (Ix; read; get; tab; module Classification)
open import Faces.Order using (Lex; point; module Ordered)
open import Target using (height)
open import Faces.Tags using (faceTag)
open import 2LTT_C.Semisimplicial.Face using
  (ℕᵉ; zeroᵉ; succᵉ; Face; done; skip; take; emptyF; Face-is-cofibrant;
   Π-fibrant-witness; isFibrant; fibrant-match; fibrant-witness; c; ic; C;
   _=ᵉ_; reflᵉ; exo-ap; exo-concat; pr1ᵉ; pr2ᵉ; funextᵉ)
open import 2LTT_C.Types.Id_Type using (=ᵉ-to-Id)

private
  variable
    i : Level
    p t : Nat
    v m : ℕᵉ

  -- The empty selected list is done even with ambient vertices left.
  code : Face v m → Lex (height m) (height v)
  code {m = zeroᵉ} f = Lex.done
  code {m = succᵉ m} (skip f) = Lex.skip (code f)
  code (take f) = Lex.take (code f)

  collect : (v m : ℕᵉ) (D : Lex (height m) (height v) → Set i) →
            ((f : Face v m) → D (code f)) → (l : Lex (height m) (height v)) → D l
  collect v zeroᵉ D u Lex.done = u (emptyF v)
  collect zeroᵉ (succᵉ m) D u ()
  collect (succᵉ v) (succᵉ m) D u (Lex.skip l) =
    collect v (succᵉ m) (λ k → D (Lex.skip k)) (λ f → u (skip f)) l
  collect (succᵉ v) (succᵉ m) D u (Lex.take l) =
    collect v m (λ k → D (Lex.take k)) (λ f → u (take f)) l

  empty : (f : Face v zeroᵉ) → emptyF v =ᵉ f
  empty done = reflᵉ
  empty (skip f) = exo-ap skip (empty f)

  collect-β : (v m : ℕᵉ) (D : Lex (height m) (height v) → Set i)
              (u : (f : Face v m) → D (code f)) (f : Face v m) →
              c (collect v m D u (code f)) =ᵉ c (u f)
  collect-β v zeroᵉ D u f = exo-ap (λ g → c (u g)) (empty f)
  collect-β (succᵉ v) (succᵉ m) D u (skip f) =
    collect-β v (succᵉ m) (λ k → D (Lex.skip k)) (λ g → u (skip g)) f
  collect-β (succᵉ v) (succᵉ m) D u (take f) =
    collect-β v m (λ k → D (Lex.take k)) (λ g → u (take g)) f

  -- Only the action on bits is needed for the inner classification.
  read-bits : (a b : Tag p t) → bits a ≡ bits b → (j : Ix p) → read a j ≡ read b j
  read-bits (tag x h) (tag .x k) refl j = refl

  columns : (f : Face (succᵉ v) (succᵉ m)) (x : Bits (height v)) →
            bits (faceTag f) x ≡ tab (height m) (λ j → get (height v) (point (code f) j) x)
  columns {succᵉ v} (skip f) x = columns f (snd x)
  columns {zeroᵉ} {zeroᵉ} (take f) x = refl
  columns {succᵉ v} {zeroᵉ} (take f) x = refl
  columns {succᵉ v} {succᵉ m} (take f) x = ap (λ y → fst x , y) (columns f (snd x))

  module Lists (ext₀ : FunExt lzero lzero) (v m : ℕᵉ) where
    V M : ℕᵉ
    V = succᵉ v
    M = succᵉ m
    A L : Set
    A = Tag (height m) (height v)
    L = Lex (height M) (height V)

    canonical : Iso L A
    canonical = Ordered.lists ext₀ (height M) (height V) then
                Classification.selections ext₀ (height m) (height v)

    mask : L → A
    mask = collect V M (λ _ → A) faceTag

    agreement : (f : Face V M) → c (mask (code f)) =ᵉ c (faceTag f)
    agreement f = collect-β V M (λ _ → A) faceTag f

    same : (f : Face V M) → faceTag f ≡ Iso.to canonical (code f)
    same f = Classification.by-read ext₀ (faceTag f) (Iso.to canonical (code f))
               (read-bits (faceTag f) (Iso.to canonical (code f)) (funext ext₀ (columns f)))

    masks : Iso L A
    masks = retarget canonical mask (collect V M (λ l → Iso.to canonical l ≡ mask l)
              (λ f → inv (=ᵉ-to-Id (agreement f) ∙ same f)))

-- The very fibrant match used for the last product of Map-is-fibrant.
module Product {i : Level} {v m : ℕᵉ} (P : Face v m → Set i) where
  Outer : SSet i
  Outer = (f : Face v m) → C (P f)

  witness : isFibrant Outer
  witness = Π-fibrant-witness (Face-is-cofibrant v m i P)

  Match : Set i
  Match = fibrant-match witness

  pack : Outer → C Match
  pack = pr1ᵉ (fibrant-witness witness)

  unpack : C Match → Outer
  unpack = pr1ᵉ (pr2ᵉ (fibrant-witness witness))

  unpack-pack : (u : Outer) → unpack (pack u) =ᵉ u
  unpack-pack u = pr1ᵉ (pr2ᵉ (pr2ᵉ (fibrant-witness witness))) u

  pack-unpack : (x : C Match) → pack (unpack x) =ᵉ x
  pack-unpack x = pr2ᵉ (pr2ᵉ (pr2ᵉ (fibrant-witness witness))) x

private
  module Table {i : Level} (ext : FunExt lzero i) (v m : ℕᵉ)
               (D : Lex (height m) (height v) → Set i) where
    open Product {v = v} {m = m} (λ f → D (code f))

    Sections : Set i
    Sections = (l : Lex (height m) (height v)) → D l

    at-faces : Sections → Outer
    at-faces u f = c (u (code f))

    build : Outer → Sections
    build w = collect v m D (λ f → ic (w f))

    recover : (w : Outer) → at-faces (build w) =ᵉ w
    recover w = funextᵉ (collect-β v m D (λ f → ic (w f)))

    -- Collect the family of inner paths too. No reflection at a neutral list.
    recover-list : (u : Sections) → build (at-faces u) ≡ u
    recover-list u = funext ext (collect v m (λ l → build (at-faces u) l ≡ u l)
                                  (λ f → =ᵉ-to-Id (collect-β v m D (λ g → u (code g)) f)))

    iso-list : Iso Sections Match
    iso-list = iso (λ u → ic (pack (at-faces u))) (λ x → build (unpack (c x)))
      (λ u → =ᵉ-to-Id (exo-ap (λ w → c (build w)) (unpack-pack (at-faces u))) ∙ recover-list u)
      (λ x → =ᵉ-to-Id (exo-concat (exo-ap pack (recover (unpack (c x)))) (pack-unpack (c x))))

module Compare {i : Level} (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
               (v m : ℕᵉ) (D : Tag (height m) (height v) → Set i) where
  private
    open Lists ext₀ v m

    -- Change the entire face family along an outer equality, including
    -- the fibrancy witness. Keep evaluation as the specified forward map.
    along : (k : Face V M → C A) → (λ f → c (mask (code f))) =ᵉ k →
            Σ (Iso ((a : A) → D a) (Product.Match (λ f → D (ic (k f))))) λ e →
            (u : (a : A) → D a) →
            ic (Product.pack (λ f → D (ic (k f))) (λ f → c (u (ic (k f))))) ≡ Iso.to e u
    along ._ reflᵉ =
      (Base.sections masks D ext ext then Table.iso-list ext V M (λ l → D (mask l))) ,
      (λ u → refl)

  open Product {v = succᵉ v} {m = succᵉ m} (λ f → D (faceTag f))

  face-product : Iso ((a : Tag (height m) (height v)) → D a) Match
  face-product =
    let e = along (λ f → c (faceTag f)) (funextᵉ agreement)
    in retarget (fst e) (λ u → ic (pack (λ f → c (u (faceTag f))))) (λ u → inv (snd e u))

  at-face : (u : (a : Tag (height m) (height v)) → D a) (f : Face (succᵉ v) (succᵉ m)) →
            unpack (c (Iso.to face-product u)) f =ᵉ c (u (faceTag f))
  at-face u f = exo-ap (λ w → w f) (unpack-pack (λ g → c (u (faceTag g))))
