{-# OPTIONS --without-K #-}

-- Stagewise binary tests for acyclicity of the colimit. They may be
-- mixed in the same diagram.
module Supply.BinaryBlocks where

open import Supply.FiniteJoins
open import Supply.Blocks using (end; end-zero; steps; module Blocks; Sequence; module Seq)
open import Supply.PointedOrbits using (module Pointed)
open import Supply.BinaryDiagonal using (Factor; module Square; module Extend)
open import HoTT.Truncation using (∥_∥)
open import HoTT.Acyclic using (Acyclic; module Suspension; module Acyclicity)
open import Supply.Adequacy using (acyclic-retract)

data Test {i : Level} {B C : Set i} (b : B) (m : B → C) : Set i where
  single : (G : B → B → C) → (∀ u → G u b ≡ m u) → (∀ u → G u u ≡ G b u) → Test b m
  double : (H K : B → B → C) → (∀ u → H u b ≡ H b u) → (∀ u → H b u ≡ H u u) →
    (∀ u → H u u ≡ K u b) → (∀ u → K u b ≡ K b u) → (∀ u → K u u ≡ m u) → Test b m

module Powers {i : Level} {A : Set i} (a : A) where
  shape : ℕ → Σ (Set i) (λ T → T)
  shape zero = A , a
  shape (suc k) = Square.Next (snd (shape k)) , Square.point (snd (shape k))

  δ : (k : ℕ) → A → fst (shape k)
  δ zero u = u
  δ (suc k) u = Square.diagonal (snd (shape k)) (δ k u)

  pointed : ∀ k → δ k a ≡ snd (shape k)
  pointed zero = refl
  pointed (suc k) = Square.pointed (snd (shape k)) (pointed k)

  module Advance {B C : Set i} (b : B) (k : ℕ)
    (F : A → B) (pf : F a ≡ b) (factor : Factor F (δ k)) (m : B → C) where
    module Step = Extend a b (snd (shape k)) F (δ k) pf (pointed k) factor m

    next : Test b m → Factor (λ u → m (F u)) (δ (suc k))
    next (single G l d) = Step.single G l d
    next (double H K lr rd dl′ l′r′ d′m) = Step.double H K lr rd dl′ l′r′ d′m

private
  module Iterate {i : Level} (S : Sequence i) (b : ∀ n → fst S n)
                 (point : ∀ n → snd S n (b n) ≡ b (suc n))
                 (test : ∀ n → Test (b n) (snd S n)) (n : ℕ) where
    open Blocks S extra
    open Powers (b n)
    X = fst S
    m = snd S

    -- Consume the run from the left, extending the power on the right.
    walk : ∀ t r k (F : X n → X t) → F (b n) ≡ b t → Factor F (δ k) →
           Factor (λ u → act (steps t r) (F u)) (δ (end k r))
    walk t zero k F pf factor = factor
    walk t (suc r) k F pf factor =
      walk (suc t) r (suc k) (λ u → m t (F u)) (ap (m t) pf ∙ point t)
        (Advance.next (b t) k F pf factor (m t) (test t))

    block-factor : Factor (act (block n)) (δ (height n))
    block-factor = tr (λ k → Factor (act (block n)) (δ k)) (end-zero (height n))
      (walk n (height n) zero (λ u → u) refl (λ Z x y h → h , λ u → refl))

module Approximation {i : Level} {X : Set i} (b : X) where
  J = λ r → Σ X λ x → E r (b ≡ x)

  base : ∀ r → J r
  base r = b , label r refl

  L R : ∀ r → J r → J (suc r)
  L r (x , u) = x , jl u
  R r (x , u) = x , jr u

  right-point : ∀ r → R r (base r) ≡ base (suc r)
  right-point r = ap (λ v → b , v) (inv (edge (label r refl , label r refl)))

  -- Each join cancels one application of the reduced diagonal.
  module Into {A : Set i} (a : A) where
    open Powers a

    vanish : ∀ r (f : J r → A) → f (base r) ≡ a → ∀ z → δ r (f z) ≡ snd (shape r)
    vanish zero f p (.b , refl) = p
    vanish (suc r) f p (x , u) = Square.axis (snd (shape r)) (δ r (f (x , u)))
      (cover (λ v → δ r (f (x , v)) ≡ snd (shape r)) l h u)
      where
      l : ∀ v → δ r (f (x , jl v)) ≡ snd (shape r)
      l v = vanish r (λ z → f (L r z)) p (x , v)

      h : ∀ v → δ r (f (x , jr v)) ≡ snd (shape r)
      h v = vanish r (λ z → f (R r z)) (ap f (right-point r) ∙ p) (x , v)

private
  module Lift {i : Level} {X Y : Set i} (b : X) (c : Y) (r : ℕ) where
    open Approximation b using (J; base)
    P = λ y → E (bump r r) (c ≡ y)

    binary : (G : X → X → Y) → G b b ≡ c →
             J r → J r → Approximation.J c (suc (bump r r))
    binary G p (x , u) (y , v) = G x y , jl (pair r (λ q w → inv p ∙ ap (λ z → G z b) q ∙ ap (G x) w) u v)

    module With (m : X → Y) (point : m b ≡ c)
                (before : ∀ x → E r (b ≡ x) → P (m x)) where
      transition : J r → Approximation.J c (suc (bump r r))
      transition (x , u) = m x , jl (before x u)

      lift-test : Test b m → Test (base r) transition
      lift-test (single G l d) =
        single (binary G (l b ∙ point)) (λ z → agree P (l (fst z))) (λ z → agree P (d (fst z)))
      lift-test (double H K lr rd dl′ l′r′ d′m) =
        double (binary H (dl′ b ∙ d′m b ∙ point)) (binary K (d′m b ∙ point))
          (λ z → agree P (lr (fst z))) (λ z → agree P (rd (fst z)))
          (λ z → agree P (dl′ (fst z))) (λ z → agree P (l′r′ (fst z)))
          (λ z → agree P (d′m (fst z)))

module _ {i : Level} (S : Sequence i) (b : ∀ n → fst S n)
         (point : ∀ n → snd S n (b n) ≡ b (suc n))
         (connected : ∀ n x → ∥ b n ≡ x ∥)
         (test : ∀ n → Test (b n) (snd S n)) where
  private
    open Pointed S b point connected using (total; base; preserves-base; before; comparison)
    open Blocks total extra
    Y = fst total
    C = Seq.Colim total
    open Suspension C

    tests : ∀ n → Test (base n) (snd total n)
    tests n = Lift.With.lift-test (b n) (b (suc n)) (height n) (snd S n) (point n) (before n) (test n)

    null : ∀ n z → Powers.δ (base n) (height n) z ≡ snd (Powers.shape (base n) (height n))
    null n = Approximation.Into.vanish (b n) (base n) (height n) (λ z → z) refl

    -- Only the path type between the two poles is needed here.
    constant : ∀ n (g : Y (target n) → north ≡ south) (u v : Y n) →
               g (act (block n) v) ≡ g (act (block n) u)
    constant n g u v = inv (snd w v) ∙ ap (fst w) (null n v ∙ inv (null n u)) ∙ snd w u
      where
      w = Iterate.block-factor total base preserves-base tests n Susp north south g

    acyclic-total : Acyclic C
    acyclic-total = Acyclicity.converse C (Diagonal.diagonal (north ≡ south) (base zero) constant)

  opaque
    acyclic-binary : Acyclic (Seq.Colim S)
    acyclic-binary = acyclic-retract (back comparison) (to comparison) (right comparison) acyclic-total
