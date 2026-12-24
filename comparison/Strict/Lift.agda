{-# OPTIONS --without-K --two-level #-}

-- Compare lifted label paths with the converted strict equations.
module Strict.Lift where

open import Agda.Primitive using (Level; lzero; lsuc; SSet)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import HoTT.Paths using (_,_; fst; snd; _≡_; refl; ap; _∙_; FunExt; tr)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Adequacy using (Adequate)
open import Construction.Move using (module At)
open import Construction.Update using (slot; over-slots; module Update)
open import Strict.Replacement using (over-slots-refl)
open import Strict.Update using (Strict; module Extend)
open import 2LTT_C.Primitive using (c; ic)
open import 2LTT_C.Exotypes.Exo_Equality using (_=ᵉ_; reflᵉ; exo-ap; UIPᵉ)
open import 2LTT_C.Exotypes.Functions using (funextᵉ)
open import 2LTT_C.Types.Id_Type using (=ᵉ-to-Id)

private
  variable
    i : Level

-- The via side of the inner square is ap on a converted exo-path.
via-ap : {X Y : Set i} (g : X → Y) {x y : X} (p : c x =ᵉ c y) →
         c (ap g (=ᵉ-to-Id p)) =ᵉ c (=ᵉ-to-Id (exo-ap (λ z → c (g (ic z))) p))
via-ap g reflᵉ = reflᵉ

square : {A Y : Set i} (α : A → Y) {a b : A} {x y z : Y}
         (k : c a =ᵉ c b) (short : c (α b) =ᵉ c x)
         (via : x ≡ y) (v : c x =ᵉ c y) (w : c via =ᵉ c (=ᵉ-to-Id v))
         (long : c (α a) =ᵉ c z) (raw : c z =ᵉ c y) →
         =ᵉ-to-Id long ∙ =ᵉ-to-Id raw ≡
         ap α (=ᵉ-to-Id k) ∙ =ᵉ-to-Id short ∙ via
square α reflᵉ reflᵉ .refl reflᵉ reflᵉ reflᵉ reflᵉ = refl

-- The system used by Construction.Iteration also fixes composition on the names.
tetra : {X Y : Set i} (g : X → Y) {x y : X} {a b : Y}
        (p : c a =ᵉ c (g x)) (q : c x =ᵉ c y)
        (r : c a =ᵉ c b) (t : c b =ᵉ c (g y)) →
        =ᵉ-to-Id p ∙ ap g (=ᵉ-to-Id q) ≡ =ᵉ-to-Id r ∙ =ᵉ-to-Id t
tetra g reflᵉ reflᵉ reflᵉ reflᵉ = refl

-- Retain the inner proof as the index, including the specific square used.
record Converted {i : Level} {X : Set i} {x y : X} (p : x ≡ y) : SSet i where
  constructor witness
  field
    path : c x =ᵉ c y
    agrees : p ≡ =ᵉ-to-Id path
open Converted

cell : {A Y : Set i} (α : A → Y) (E : Y → Set i) (D : A → Set i)
       (ε : (a : A) → D a → E (α a)) {a b : A} {x y z : Y}
       (k : c a =ᵉ c b) (short : c (α b) =ᵉ c x)
       (via : x ≡ y) (v : c x =ᵉ c y) (w : c via =ᵉ c (=ᵉ-to-Id v))
       (long : c (α a) =ᵉ c z) (raw : c z =ᵉ c y) (u : D a) →
       Converted (slot α E D ε (=ᵉ-to-Id k) (=ᵉ-to-Id short) via
         (=ᵉ-to-Id long) (=ᵉ-to-Id raw) (square α k short via v w long raw) u)
cell α E D ε reflᵉ reflᵉ .refl reflᵉ reflᵉ reflᵉ reflᵉ u = witness reflᵉ refl

tuple : {a b : Level} {I : Set a} {B : I → Set b} {u v : (j : I) → B j} →
        ((j : I) → c (u j) =ᵉ c (v j)) → c u =ᵉ c v
tuple p = exo-ap (λ f → c (λ j → ic (f (c j)))) (funextᵉ (λ j → p (ic j)))

-- Exo-UIP suffices to compare any exo-path with evaluation of the tuple path.
evaluate : {I : Set} {B : I → Set i} {u v : (j : I) → B j}
           (q : c u =ᵉ c v) (j : I) (p : c (u j) =ᵉ c (v j)) →
           c (=ᵉ-to-Id p) =ᵉ c (=ᵉ-to-Id (exo-ap (λ f → c (ic f j)) q))
evaluate q j p = exo-ap (λ r → c (=ᵉ-to-Id r)) (UIPᵉ p (exo-ap (λ f → c (ic f j)) q))

-- Eliminate a free exo-equality of tuples before computing inner funext.
fixed : {X Y : Set i} {I : Set} (ext : FunExt lzero i)
        (E : Y → Set i) (G : I → X → Y) (x : X)
        (u v : (j : I) → E (G j x)) (q : c u =ᵉ c v)
        (h : (j : I) → u j ≡ v j) → ((j : I) → Converted (h j)) →
        Converted (over-slots ext E G {x} refl u v h)
fixed ext E G x u .u reflᵉ h k =
  witness reflᵉ (over-slots-refl ext E G u h λ j →
    agrees (k j) ∙ =ᵉ-to-Id (evaluate {u = u} reflᵉ j (path (k j))))

assemble : {X Y : Set i} {I : Set} (ext : FunExt lzero i)
           (E : Y → Set i) (G : I → X → Y) {x y : X}
           (p : c x =ᵉ c y) (u : (j : I) → E (G j x)) (v : (j : I) → E (G j y))
           (h : (j : I) → tr E (ap (G j) (=ᵉ-to-Id p)) (u j) ≡ v j) →
           ((j : I) → Converted (h j)) →
           Converted (over-slots ext E G (=ᵉ-to-Id p) u v h)
assemble ext E G reflᵉ u v h k = fixed ext E G _ u v (tuple (λ j → path (k j))) h k

-- A family of banks keeps the name parameters independent of the raw rows.
module Lift (i : Level) (σ : Nat → Nat) (b : At.Bank i σ) (raw : Strict σ b)
            (Θ : Set (lsuc i)) (names : Θ → At.Bank i σ)
            (named : (θ : Θ) → Strict σ (names θ))
            (α : (θ : Θ) {m : Nat} → At.Bank.L (names θ) m → At.Bank.L b m)
            (comm : (θ : Θ) {d m : Nat} (s : Tag (σ d) (σ m)) (a : At.Bank.L (names θ) m) →
                    c (α θ (At.Bank.F (names θ) {d} {m} s a)) =ᵉ
                    c (At.Bank.F b {d} {m} s (α θ a)))
            (E : At.Bank.L b zero → Set i) where
  open At i σ using (row; module Bank; module Raw)
  open Bank b
  open Raw b using (System; module Fixed)
  open Extend i σ b raw E using (table; next)
  open Update.Extend i σ b E table using (F⁺; b⁺)

  raw⁺ : Strict (λ m → σ (suc m)) b⁺
  raw⁺ = next

  module N (θ : Θ) where
    open Bank (names θ) public renaming (L to A; F to f)

    ρ : ∀ {d m} (s : Tag (σ d) (σ m)) (a : A m) → α θ (f s a) ≡ F s (α θ a)
    ρ s a = =ᵉ-to-Id (comm θ s a)

    comp : ∀ {k d m} (s : Tag (σ d) (σ m)) (l : Tag (σ k) (σ d)) (a : A m) →
           f (s ∘ l) a ≡ f l (f s a)
    comp {k} {d} {m} s l a = =ᵉ-to-Id (named θ m d k s l a)

    face : ∀ {d m} (s : Tag (σ d) (σ m)) (l : Tag (σ zero) (σ d)) (a : A m) →
           ρ (s ∘ l) a ∙ table (row m d s l , α θ a) ≡
           ap (α θ) (comp s l a) ∙ ρ l (f s a) ∙ ap (F l) (ρ s a)
    face {d} {m} s l a =
      square (α θ) (named θ m d zero s l a) (comm θ l (f s a))
        (ap (F l) (ρ s a)) _ (via-ap (F l) (comm θ s a))
        (comm θ (s ∘ l) a) (raw m d zero s l (α θ a))

  -- The unrestricted tuple update needs no truncation of the name types.
  module For (θ : Θ) (D : N.A θ zero → Set i)
             (ε : (a : N.A θ zero) → D a → E (α θ a)) where
    open N θ
    open Update.Extend.Lift i σ b E table A (α θ) f ρ comp face D ε
    open Extend i σ (names θ) (named θ) D renaming (next to nextA; table to tableA)

    names⁺ : At.Bank i (λ m → σ (suc m))
    names⁺ = record { L = A⁺ ; F = f⁺ }

    named⁺ : Strict (λ m → σ (suc m)) names⁺
    named⁺ = nextA

    at-slot : ∀ {d m} (s : Tag (σ (suc d)) (σ (suc m))) (u : A⁺ m)
              (l : Tag (σ zero) (σ (suc d))) → Converted (point s u l)
    at-slot {d} {m} s (a , z) l =
      cell (α θ) E D ε (named θ (suc m) (suc d) zero s l a) (comm θ l (f s a))
        (ap (F l) (ρ s a)) _ (via-ap (F l) (comm θ s a))
        (comm θ (s ∘ l) a) (raw (suc m) (suc d) zero s l (α θ a)) (z (s ∘ l))

    compare : (ext : FunExt lzero i) → ∀ {d m} (s : Tag (σ (suc d)) (σ (suc m)))
              (u : A⁺ m) → Converted (ρ⁺ ext s u)
    compare ext s u =
      assemble ext E F (comm θ s (fst u)) (snd (α⁺ (f⁺ s u))) (snd (F⁺ s (α⁺ u)))
        (point s u) (at-slot s u)

    comm⁺ : FunExt lzero i → ∀ {d m} (s : Tag (σ (suc d)) (σ (suc m))) (u : A⁺ m) →
            c (α⁺ (f⁺ s u)) =ᵉ c (F⁺ s (α⁺ u))
    comm⁺ ext s u = path (compare ext s u)

  module Whole where
    n : System
    n = record
      { Θ = Θ ; A = N.A ; α = α ; f = N.f ; ρ = N.ρ ; c = N.comp
      ; tet = λ θ {n} {k} {d} {m} s l t a →
          tetra (N.f θ t) (named θ m k n (s ∘ l) t a) (named θ m d k s l a)
            (named θ m d n s (l ∘ t) a) (named θ d k n l t (N.f θ s a))
      }

    move : Fixed.Move n
    move = table , λ { (row m d s l) θ a → N.face θ s l a }

    -- Project the table and the square exactly as Construction.Step.Advance does.
    module Actual (θ : Θ) (D : N.A θ zero → Set i)
                  (ε : (a : N.A θ zero) → D a → E (α θ a)) where
      open N θ
      open Update.Extend.Lift i σ b E (fst move) A (α θ) f ρ comp (Fixed.square n move θ) D ε

      ρ⁺-agrees : (ext : FunExt lzero i) → ∀ {d m} (s : Tag (σ (suc d)) (σ (suc m))) (u : A⁺ m) →
                  ρ⁺ ext s u ≡ =ᵉ-to-Id (For.comm⁺ θ D ε ext s u)
      ρ⁺-agrees ext s u = agrees (For.compare θ D ε ext s u)

    -- This is a path of entire moves, with no claim of exo-equality.
    module Centre (vu : FunExt (lsuc i) i) (uv : FunExt i (lsuc i))
                  (adequate : (m : Nat) (x : L m) → Adequate (Fixed.Pl n m x)) where
      open Fixed.Construct n vu uv adequate using (move-contr)

      centre-path : fst move-contr ≡ move
      centre-path = snd move-contr move
