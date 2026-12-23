{-# OPTIONS --safe --without-K #-}

-- Number the columns from the head of the tuple. For the reference
-- comparison this means reading the last vertex first.
module Examples.LowDimensions where

open import Construction
open import HoTT.Equivalence using (Iso; iso; to; alongΣ; _then_; equiv; _≃_)
open import HoTT.Reindex using (module Base)
open import Faces.Columns using (tag)
open import Faces.Finite using (first; next)
open import Faces.Classification using (Ix; _≺_; read; direct; module Classification)
open import Agda.Builtin.Bool using (true)

infixr 5 _×_
_×_ : ∀ {i} → Set i → Set i → Set i
X × Y = Σ X (λ _ → Y)

vertex : ∀ {n} → Ix n → Tag 0 n
vertex j = direct (λ _ → j) (λ { first first () })

-- Edges in lexicographic order: 01, 02, 12.
edge : Ix 2 → Tag 1 2
edge first = tag (λ v → fst v , fst (snd v))
  (λ R x h → let aa , (ab , ac) , bb , bc , cc = h in aa , ab , bb)
edge (next first) = tag (λ v → fst v , snd (snd v))
  (λ R x h → let aa , (ab , ac) , bb , bc , cc = h in aa , ac , cc)
edge (next (next first)) = tag snd (λ R x h → snd (snd h))

private
  index : (x y : Ix 2) → (x ≺ y) ≡ true → Ix 2
  index first first ()
  index first (next first) p = first
  index first (next (next first)) p = next first
  index (next first) first ()
  index (next first) (next first) ()
  index (next first) (next (next first)) p = next (next first)
  index (next (next first)) first ()
  index (next (next first)) (next first) ()
  index (next (next first)) (next (next first)) ()

  pair-at : Ix 2 → Ix 2 → Ix 1 → Ix 2
  pair-at x y first = x
  pair-at x y (next first) = y

  -- The two endpoints determine the entire mask, including its test field.
  endpoints : (x y : Ix 2) (p : (x ≺ y) ≡ true) (j : Ix 1) →
              read (edge (index x y p)) j ≡ pair-at x y j
  endpoints first first () j
  endpoints first (next first) p = λ { first → refl ; (next first) → refl }
  endpoints first (next (next first)) p = λ { first → refl ; (next first) → refl }
  endpoints (next first) first () j
  endpoints (next first) (next first) () j
  endpoints (next first) (next (next first)) p = λ { first → refl ; (next first) → refl }
  endpoints (next (next first)) first () j
  endpoints (next (next first)) (next first) () j
  endpoints (next (next first)) (next (next first)) () j

module Masks (ext₀ : FunExt lzero lzero) where
  open Classification ext₀

  vertices : (n : ℕ) → Iso (Ix n) (Tag 0 n)
  vertices n = iso vertex (λ t → read t first) entry
    (λ t → by-read _ t λ { first → entry (read t first) })
    where
      entry : (j : Ix n) → read (vertex j) first ≡ j
      entry j = happly (read-write {p = 0} (λ _ → j) (λ { first first () })) first

  private
    code : Tag 1 2 → Ix 2
    code t = index (read t first) (read t (next first)) (strict t first (next first) refl)

    decode : (t : Tag 1 2) → edge (code t) ≡ t
    decode t = by-read (edge (code t)) t λ { first → h first ; (next first) → h (next first) }
      where
        h = endpoints (read t first) (read t (next first)) (strict t first (next first) refl)

  edges : Iso (Ix 2) (Tag 1 2)
  edges = iso edge code (λ { first → refl ; (next first) → refl ; (next (next first)) → refl }) decode

module Boundaries (i : Level)
                  (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i) (down : FunExt i lzero)
                  (vu : FunExt (lsuc i) i) (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
                  (op : Operation i) (X : Set i) where
  open Tower i ext₀ ext down vu uv vv op
  open Masks ext₀

  private
    pair : Iso (Ix 1 → X) (X × X)
    pair = iso (λ u → u first , u (next first))
      (λ z → λ { first → fst z ; (next first) → snd z })
      (λ u → funext ext λ { first → refl ; (next first) → refl })
      (λ _ → refl)

    triple : (D : Ix 2 → Set i) → Iso ((j : Ix 2) → D j)
             (D first × D (next first) × D (next (next first)))
    triple D = iso (λ u → u first , u (next first) , u (next (next first)))
      (λ z → λ { first → fst z ; (next first) → fst (snd z)
               ; (next (next first)) → snd (snd z) })
      (λ u → funext ext λ { first → refl ; (next first) → refl ; (next (next first)) → refl })
      (λ _ → refl)

  endpoints-of-edge : M 0 X ≃ (X × X)
  endpoints-of-edge = equiv (Base.sections (vertices 1) (λ _ → X) ext ext then pair)

  -- A supplied edge family has arbitrary type-valued fibres.
  module Triangle (D : X → X → Set i) where
    E : M 0 X → Set i
    E x = D (x (vertex first)) (x (vertex (next first)))

    matching₁ : M 1 (X , E) ≡
      (Σ (Tag 0 2 → X) λ x → (t : Tag 1 2) → E (λ v → x (t ∘ v)))
    matching₁ = refl

    Boundary : (X × X × X) → Set i
    Boundary (a , b , c) = D a b × D a c × D b c

    private
      points : Iso (Tag 0 2 → X) (X × X × X)
      points = Base.sections (vertices 2) (λ _ → X) ext ext then triple (λ _ → X)

      labels : (x : Tag 0 2 → X) → Iso ((t : Tag 1 2) → E (λ v → x (t ∘ v)))
                                        (Boundary (to points x))
      labels x = Base.sections edges (λ t → E (λ v → x (t ∘ v))) ext ext then
        triple (λ j → E (λ v → x (edge j ∘ v)))

    boundary : M 1 (X , E) ≃ Σ (X × X × X) Boundary
    boundary = equiv (alongΣ labels then Base.reindex points Boundary)

    -- Check the forward map on a variable boundary by conversion.
    order : (w : M 1 (X , E)) →
      snd (fst boundary w) ≡ (snd w (edge first) , snd w (edge (next first)) ,
                              snd w (edge (next (next first))))
    order w = refl
