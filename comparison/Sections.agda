{-# OPTIONS --without-K --two-level #-}

-- Inner types of sections over a cofibrant ℕᵉ, and sequential limits
-- of towers indexed by ℕᵉ or by the builtin Nat.
module Sections where

open import Agda.Primitive using (Level; lzero; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Reindex
open import Target using (height)
open import 2LTT_C.Cofibration.Funext_for_cofibrant_types using
  (isCofibrant; fibrant-match; Π-fibrant-witness; module FUNEXT)
open import 2LTT_C.Exotypes.Naturals using (ℕᵉ; zeroᵉ; succᵉ)
open import 2LTT_C.Exotypes.Exo_Equality using (_=ᵉ_; reflᵉ; exo-inv)
open import 2LTT_C.Exotypes.Functions using (happlyᵉ)
open import 2LTT_C.Types.Id_Type using (cic-eq)
open import 2LTT_C.Primitive using (C; c; ic)

module _ {l : Level} where
  private
    variable
      A : Set l

  -- Translate the endpoints of a path by an equivalence and a path.
  module _ {B : Set l} (e : Iso A B) where
    private
      f = to e

      total : (x : A) → isContr (Σ A λ y → f x ≡ f y)
      total x = retract-contr (λ z → fst z , inv (snd z)) (λ z → fst z , inv (snd z))
        (λ z → ap (λ q → fst z , q) (twice (snd z))) (snd (equiv e) (f x))
        where
        twice : {u v : B} (p : u ≡ v) → inv (inv p) ≡ p
        twice refl = refl

      decode : {x y : A} → f x ≡ f y → x ≡ y
      decode {x} {y} q = ap fst (contr-path (total x) (x , refl) (y , q))

      loop : {X : Set l} (h : isContr X) (x : X) → contr-path h x x ≡ refl
      loop h x = cancel (snd h x)

      left-law : {x y : A} (p : x ≡ y) → decode (ap f p) ≡ p
      left-law {x} refl = ap (ap fst) (loop (total x) (x , refl))

      over : {x : A} {z w : Σ A λ y → f x ≡ f y} (p : z ≡ w) →
             snd z ∙ ap f (ap fst p) ≡ snd w
      over {z = z} refl = right-unit (snd z)

      right-law : {x y : A} (q : f x ≡ f y) → ap f (decode q) ≡ q
      right-law {x} {y} q = over (contr-path (total x) (x , refl) (y , q))

    on-paths : {x y : A} {b : B} → b ≡ f x → Iso (x ≡ y) (b ≡ f y)
    on-paths refl = iso (ap f) decode left-law right-law

module Over {l : Level} (cof : isCofibrant ℕᵉ l) where

  Strict : (ℕᵉ → Set l) → SSet l
  Strict B = (n : ℕᵉ) → C (B n)

  Sect : (ℕᵉ → Set l) → Set l
  Sect B = fibrant-match (Π-fibrant-witness (cof B))

  private
    module F (B : ℕᵉ → Set l) = FUNEXT {A = ℕᵉ} {B = B} {P = cof}

  module _ {B : ℕᵉ → Set l} where
    read : Sect B → Strict B
    read w = F.α B (c w)

    make : Strict B → Sect B
    make s = ic (F.β B s)

    -- Reading is strict; writing back is a path.
    read-make : (s : Strict B) → read (make s) =ᵉ s
    read-make s = F.αβ B s

    make-read : (w : Sect B) → make (read w) ≡ w
    make-read w = cic-eq (F.βα B (c w))

    make-path : {s t : Strict B} → ((n : ℕᵉ) → ic (s n) ≡ ic (t n)) → make s ≡ make t
    make-path {s} {t} h = F.FEP B {f = s} {g = t} h

    at-make : (s : Strict B) (n : ℕᵉ) → ic (read (make s) n) ≡ ic (s n)
    at-make s n = cic-eq (happlyᵉ (read-make s) n)

  pointwise : {B D : ℕᵉ → Set l} → ((n : ℕᵉ) → Iso (B n) (D n)) → Iso (Sect B) (Sect D)
  pointwise {B} {D} e = iso
    (λ w → make (λ n → c (to (e n) (ic (read w n)))))
    (λ w → make (λ n → c (back (e n) (ic (read w n)))))
    (λ w → make-path (λ n → ap (back (e n)) (at-make _ n) ∙ left (e n) _) ∙ make-read w)
    (λ w → make-path (λ n → ap (to (e n)) (at-make _ n) ∙ right (e n) _) ∙ make-read w)

  -- A section is its value at zero and its tail.
  cons : {B : ℕᵉ → Set l} → B zeroᵉ → Strict (λ n → B (succᵉ n)) → Strict B
  cons b s zeroᵉ = c b
  cons b s (succᵉ n) = s n

  split : {B : ℕᵉ → Set l} → Iso (Σ (B zeroᵉ) λ _ → Sect (λ n → B (succᵉ n))) (Sect B)
  split {B} = iso
    (λ z → make (cons (fst z) (read (snd z))))
    (λ w → ic (read w zeroᵉ) , make (λ n → read w (succᵉ n)))
    (λ z → pair (at-make (cons (fst z) (read (snd z))) zeroᵉ)
             (make-path (λ n → at-make (cons (fst z) (read (snd z))) (succᵉ n)) ∙ make-read (snd z)))
    (λ w → make-path (λ { zeroᵉ → refl
                        ; (succᵉ n) → at-make (λ m → read w (succᵉ m)) n }) ∙ make-read w)
    where
    pair : {X Y : Set l} {x x′ : X} {y y′ : Y} → x ≡ x′ → y ≡ y′ →
           _≡_ {A = Σ X λ _ → Y} (x , y) (x′ , y′)
    pair refl refl = refl

  -- Sections over Nat restrict to sections over ℕᵉ. The inverse evaluates
  -- at an inner number by recursion, for all families at once.
  module _ (ext : FunExt lzero l) where
    private
      next : (Nat → Set l) → Nat → Set l
      next Y n = Y (suc n)

      W : (Nat → Set l) → Set l
      W Y = Sect (λ n → Y (height n))

      outer : (Y : Nat → Set l) → ((n : Nat) → Y n) → W Y
      outer Y f = make (λ n → c (f (height n)))

      tail : (Y : Nat → Set l) → W Y → W (next Y)
      tail Y w = make (λ n → read w (succᵉ n))

      eval : (n : Nat) (Y : Nat → Set l) → W Y → Y n
      eval zero Y w = ic (read w zeroᵉ)
      eval (suc n) Y w = eval n (next Y) (tail Y w)

      eval-outer : (n : Nat) (Y : Nat → Set l) (f : (n : Nat) → Y n) → eval n Y (outer Y f) ≡ f n
      eval-outer zero Y f = at-make (λ n → c (f (height n))) zeroᵉ
      eval-outer (suc n) Y f =
        ap (eval n (next Y)) (make-path λ m → at-make (λ k → c (f (height k))) (succᵉ m)) ∙
        eval-outer n (next Y) (λ m → f (suc m))

      eval-height : (n : ℕᵉ) (Y : Nat → Set l) (w : W Y) → eval (height n) Y w ≡ ic (read w n)
      eval-height zeroᵉ Y w = refl
      eval-height (succᵉ n) Y w =
        eval-height n (next Y) (tail Y w) ∙ at-make (λ m → read w (succᵉ m)) n

    externalize : (Y : Nat → Set l) → Iso ((n : Nat) → Y n) (Sect (λ n → Y (height n)))
    externalize Y = iso (outer Y) (λ w n → eval n Y w)
      (λ f → funext ext λ n → eval-outer n Y f)
      (λ w → make-path (λ n → eval-height n Y w) ∙ make-read w)

  -- Limits of towers over ℕᵉ: a section and a section of links.
  module _ {B : ℕᵉ → Set l} (p : (n : ℕᵉ) → B (succᵉ n) → B n) where
    Links : Strict B → Set l
    Links s = Sect (λ n → p n (ic (s (succᵉ n))) ≡ ic (s n))

    Limit : Set l
    Limit = Σ (Sect B) λ w → Links (read w)

    relink : {s t : Strict B} → s =ᵉ t → Iso (Links s) (Links t)
    relink reflᵉ = iso (λ k → k) (λ k → k) (λ _ → refl) (λ _ → refl)

    -- Change the type of sections, given the links over each new section.
    present : {X : Set l} (e : Iso X (Sect B)) (s : X → Strict B) →
              ((x : X) → s x =ᵉ read (to e x)) → Iso (Σ X λ x → Links (s x)) Limit
    present e s h = alongΣ (λ x → relink (h x)) then Base.reindex e (λ w → Links (read w))

  -- An equivalence of towers induces one on limits.
  levelwise : {B D : ℕᵉ → Set l} (p : (n : ℕᵉ) → B (succᵉ n) → B n)
              (q : (n : ℕᵉ) → D (succᵉ n) → D n) (e : (n : ℕᵉ) → Iso (B n) (D n)) →
              ((n : ℕᵉ) (x : B (succᵉ n)) → q n (to (e (succᵉ n)) x) ≡ to (e n) (p n x)) →
              Iso (Limit p) (Limit q)
  levelwise p q e square =
    alongΣ (λ w → pointwise λ n → on-paths (e n) (square n (ic (read w (succᵉ n))))) then
    present q (pointwise e) (λ w n → c (to (e n) (ic (read w n)))) (λ w → exo-inv (read-make _))

  -- Forgetting the first stage does not change the limit: the value there and
  -- its link form a contractible sum.
  shift : {B : ℕᵉ → Set l} (p : (n : ℕᵉ) → B (succᵉ n) → B n) →
          Iso (Limit (λ n → p (succᵉ n))) (Limit p)
  shift {B} p =
    iso (λ z → (p zeroᵉ (first z) , fst z) , refl , snd z)
        (λ z → snd (fst z) , snd (snd z))
        (λ _ → refl) (λ { ((_ , v) , refl , k) → refl }) then
    alongΣ (λ z → split {B = links z}) then
    present p split (λ z → cons (fst z) (read (snd z))) (λ z → exo-inv (read-make _))
    where
    first : Limit (λ n → p (succᵉ n)) → B (succᵉ zeroᵉ)
    first z = ic (read (fst z) zeroᵉ)

    Pair = Σ (B zeroᵉ) λ _ → Sect (λ n → B (succᵉ n))

    links : Pair → ℕᵉ → Set l
    links z n = p n (ic (cons {B} (fst z) (read (snd z)) (succᵉ n))) ≡
                ic (cons {B} (fst z) (read (snd z)) n)

  -- The limit over Nat is the limit over ℕᵉ.
  module _ (ext : FunExt lzero l) {A : Nat → Set l} (p : (n : Nat) → A (suc n) → A n) where
    InnerLimit : Set l
    InnerLimit = Σ ((n : Nat) → A n) λ X → (n : Nat) → p n (X (suc n)) ≡ X n

    from-inner : Iso InnerLimit (Limit (λ n → p (height n)))
    from-inner =
      alongΣ (λ X → externalize ext (λ n → p n (X (suc n)) ≡ X n)) then
      present (λ n → p (height n)) (externalize ext A)
        (λ X n → c (X (height n))) (λ X → exo-inv (read-make _))
