{-# OPTIONS --without-K --two-level #-}

-- Compare the tower with the reference at every outer height.
module Comparison where

open import Agda.Primitive using (Level; lzero; lsuc; SSet)
open import Agda.Builtin.Nat using (Nat; zero)
open import HoTT.Reindex using (Σ; _,_; fst; snd; _≡_; refl; _∙_; ap; FunExt;
                                tr; funext; inv; Iso; iso; alongΣ; _then_; reverse; change;
                                module Base; on-families; retarget; equiv; asIso; isEquiv)
open import Construction.Move using (module At)
open import Construction.Fillers using (Operation; everything)
open import Construction.Iteration using (module Iterate)
open import Strict.Placed using (module Presentation)
open import Strict.Iteration using (module Outer)
open import Target using (height)
open import Faces.Rows using (module Conversion)
open import Faces.Shifted using (module Compare; module Iterated)
open import Faces.Vertices using (module Initial; module Start)
open import 2LTT_C.Semisimplicial.Fibrancy using
  (ℕᵉ; zeroᵉ; succᵉ; SSTᵉ; starᵉ; _,ᵉ_; pr2ᵉ; Boundary; Map; c; ic;
   Map-is-fibrant; fibrant-witness; SST; SST-≅; SST-is-fibrant; families-are-fibrant;
   C; _≅_; pr1ᵉ; _=ᵉ_; reflᵉ; exo-tr; exo-inv; funextᵉ; trunc)
open import 2LTT_C.Types.Id_Type using (=ᵉ-to-Id)
open import 2LTT_C.Types.Unit using (star)
import 2LTT_C.Types.Sigma as Ref

private
  reference-pair : {j : Level} {A : Set j} {B : A → Set j} → Iso (Σ A B) (Ref.Σ A B)
  reference-pair = iso (λ z → fst z Ref., snd z) (λ z → Ref.pr1 z , Ref.pr2 z)
                       (λ _ → refl) (λ _ → refl)

module Packing (i : Level) (n : ℕᵉ) where
  module D = Conversion (SST-is-fibrant i n)

  carry : {X X′ : SSTᵉ i n} → X′ =ᵉ X →
          (Boundary i n X → Set i) → (Boundary i n X′ → Set i)
  carry reflᵉ F = F

  move : {M : Set i} {X X′ : SSTᵉ i n} → X′ =ᵉ X →
         Iso M (Boundary i n X) → Iso M (Boundary i n X′)
  move reflᵉ m = m

  inverse : {M : Set i} {X X′ : SSTᵉ i n} (q : X′ =ᵉ X)
            (m : Iso M (Boundary i n X)) (E : M → Set i) →
            carry q (λ b → E (Iso.back m b)) ≡ (λ b → E (Iso.back (move q m) b))
  inverse reflᵉ m E = refl

  -- isFibrant-Σ transports the whole fibre conversion before applying it at X.
  -- The pointwise inverse q is supplied separately; exo-UIP closes the loop.
  second : {u : SSTᵉ i n → SSTᵉ i n} (p : u =ᵉ (λ X → X))
           (X : SSTᵉ i n) (q : u X =ᵉ X) (A : Map i n X (succᵉ n) → Set i) →
           ic (pr1ᵉ (exo-tr (λ v → (Y : SSTᵉ i n) →
                   (Map i n Y (succᵉ n) → Set i) ≅ C (Boundary i n (v Y) → Set i))
                 (exo-inv p)
                 (λ Y → fibrant-witness (families-are-fibrant i
                   (Map-is-fibrant i n Y (succᵉ n)))) X) A) ≡
           carry q (λ b → A (Compare.M.unpack n X n (c b)))
  second reflᵉ X reflᵉ A = refl

  packed-second : (X : SSTᵉ i n) (A : Map i n X (succᵉ n) → Set i) →
    Ref.pr2 (ic (pr1ᵉ (SST-≅ i (succᵉ n)) (X ,ᵉ A))) ≡
    carry (D.recover X) (λ b → A (Compare.M.unpack n X n (c b)))
  packed-second X A = second (funextᵉ D.recover) X (D.recover X) A

module Assemble (i : Level) (ext₀ : FunExt lzero lzero) (ext : FunExt lzero i)
                (down : FunExt i lzero) (uu : FunExt i i) (vu : FunExt (lsuc i) i)
                (uv : FunExt i (lsuc i)) (vv : FunExt (lsuc i) (lsuc i))
                (supplies : Operation (everything i)) where
  open Iterate i using (State)
  open Outer i ext₀ ext down uu vu uv vv supplies using (module Run; Compared; iterate; Family)
  open Iterated i ext₀ ext down uu vu uv vv supplies using (sizes; boundary; module Advance)
  open Start i ext₀ ext down uu vu uv vv supplies using (seed-rows)

  -- The rows share the diagram returned at this very argument of iterate.
  record Diagram (k : ℕᵉ) (x : Run.F (height k)) : SSet (lsuc i) where
    constructor diagram
    field
      X : SSTᵉ i (succᵉ k)
      rows : Compare.Rows (succᵉ k) X (sizes k)
               (Presentation.b (Compared.aux (iterate k x)))
  open Diagram

  grow : (k : ℕᵉ) (x : Run.F (height k)) (E : Run.M (height k) x → Set i) →
         Diagram k x → Diagram (succᵉ k) (x , E)
  grow k x E old = diagram (X old ,ᵉ A.S.R.family) A.renewed
    where
      module A = Advance k x E (X old) (rows old)

  build : (k : ℕᵉ) (x : Run.F (height k)) → Diagram k x
  build zeroᵉ x = diagram (Initial.diagram ext₀ ext x) (seed-rows x)
  build (succᵉ k) (x , E) = grow k x E (build k x)

  at-zero : (k : ℕᵉ) (x : Run.F (height k)) →
            Iso (At.Bank.L (Presentation.b (Compared.aux (iterate k x))) zero)
                (Boundary i (succᵉ k) (X (build k x)))
  at-zero k x = Compare.Rows.row (rows (build k x)) zeroᵉ (succᵉ k) (boundary k)

  private
    row₀ : {σ : Nat → Nat} → State σ → Set i
    row₀ s = At.Bank.L (State.bank s) zero

    -- Reverse the Iso so its inverse uses tr along p itself.
    retreat : {σ : Nat → Nat} {s t : State σ} → s ≡ t → Iso (row₀ t) (row₀ s)
    retreat p = reverse (change row₀ p)

    pull-family : {σ : Nat → Nat} {s t : State σ} (p : s ≡ t)
                  (E : Family t) (b : row₀ s) →
                  tr Family (inv p) E b ≡ E (Iso.back (retreat p) b)
    pull-family refl E b = refl

  matching : (k : ℕᵉ) (x : Run.F (height k)) →
             Iso (Run.M (height k) x) (Boundary i (succᵉ k) (X (build k x)))
  matching k x = retreat (Compared.agrees (iterate k x)) then at-zero k x

  successor-family : (k : ℕᵉ) (x : Run.F (height k)) (E : Run.M (height k) x → Set i)
                     (σ : Map i (succᵉ k) (X (build k x)) (succᵉ (succᵉ k))) →
                     pr2ᵉ (X (build (succᵉ k) (x , E))) σ ≡
                     E (Iso.back (matching k x)
                       (ic (Compare.M.pack (succᵉ k) (X (build k x)) (succᵉ k) σ)))
  successor-family k x E σ =
    pull-family (Compared.agrees (iterate k x)) E
      (Iso.back (at-zero k x) (ic (Compare.M.pack (succᵉ k) (X (build k x)) (succᵉ k) σ)))

  -- Convert the constructed successor back to a family on the inner boundary.
  boundary-family : (k : ℕᵉ) (x : Run.F (height k)) (E : Run.M (height k) x → Set i) →
    (λ (b : Boundary i (succᵉ k) (X (build k x))) →
      pr2ᵉ (X (build (succᵉ k) (x , E)))
        (Compare.M.unpack (succᵉ k) (X (build k x)) (succᵉ k) (c b))) ≡
    (λ b → E (Iso.back (matching k x) b))
  boundary-family k x E =
    let w = fibrant-witness (Map-is-fibrant i (succᵉ k) (X (build k x)) (succᵉ (succᵉ k)))
    in funext uv λ b → successor-family k x E (M.unpack (c b)) ∙
         ap (λ t → E (Iso.back (matching k x) t)) (=ᵉ-to-Id (pr2ᵉ (pr2ᵉ (pr2ᵉ w)) (c b)))
    where
      module M = Compare.M (succᵉ k) (X (build k x)) (succᵉ k)

  module Pack (k : ℕᵉ) = Packing i (succᵉ k)
  module T = Target.Target i ext₀ ext down vu uv vv supplies

  code : (k : ℕᵉ) → Run.F (height k) → SST i (succᵉ k)
  code k x = ic (Pack.D.pack k (X (build k x)))

  packed-boundary : (k : ℕᵉ) (x : Run.F (height k)) →
                    Iso (Run.M (height k) x) (T.B k (code k x))
  packed-boundary k x = Pack.move k (Pack.D.recover k (X (build k x))) (matching k x)

  packed-family : (k : ℕᵉ) (x : Run.F (height k)) (E : Run.M (height k) x → Set i) →
    Ref.pr2 (code (succᵉ k) (x , E)) ≡
    (λ b → E (Iso.back (packed-boundary k x) b))
  packed-family k x E =
    let Y = X (build k x)
        q = P.D.recover Y
    in P.packed-second Y (pr2ᵉ (X (build (succᵉ k) (x , E)))) ∙
       ap (P.carry q) (boundary-family k x E) ∙
       P.inverse q (matching k x) E
    where
      module P = Pack k

  -- The empty diagram's recovery computes; unit η also identifies
  -- every family on its boundary with its value at star.
  vertex-family : (Y : Set i) → Ref.pr2 (code zeroᵉ Y) ≡ (λ _ → Y)
  vertex-family Y = Packing.packed-second i zeroᵉ starᵉ (λ _ → Y)

  vertex-back : SST i (succᵉ zeroᵉ) → Set i
  vertex-back y = Ref.pr2 y star

  vertex-left : (Y : Set i) → vertex-back (code zeroᵉ Y) ≡ Y
  vertex-left Y = ap (λ E → E star) (vertex-family Y)

  vertex-right : (y : SST i (succᵉ zeroᵉ)) → code zeroᵉ (vertex-back y) ≡ y
  vertex-right y = ap (λ E → star Ref., E) (vertex-family (vertex-back y))

  extension : (k : ℕᵉ) (x : Run.F (height k)) (E : Run.M (height k) x → Set i) →
              code (succᵉ k) (x , E) ≡
              (code k x Ref., (λ b → E (Iso.back (packed-boundary k x) b)))
  extension k x E = ap (λ D → code k x Ref., D) (packed-family k x E)

  private
    extension-iso : (k : ℕᵉ) → isEquiv (code k) →
                    Iso (Run.F (height (succᵉ k))) (SST i (succᵉ (succᵉ k)))
    extension-iso k r =
      alongΣ (λ x → on-families uv (packed-boundary k x)) then
      Base.reindex (asIso (code k , r)) (λ y → T.B k y → Set i) then reference-pair

    -- The sum equivalence computes to the right side of extension. Use
    -- the path to prove that the packed diagram map itself is an equivalence.
    code-equiv : (k : ℕᵉ) → isEquiv (code k)
    code-equiv zeroᵉ = snd (equiv (iso (code zeroᵉ) vertex-back vertex-left vertex-right))
    code-equiv (succᵉ k) = snd (equiv
      (retarget (extension-iso k (code-equiv k)) (code (succᵉ k))
        (λ z → inv (extension k (fst z) (snd z)))))

  classifier : (k : ℕᵉ) → Iso (Run.F (height k)) (SST i (succᵉ k))
  classifier k = asIso (code k , code-equiv k)

  comparison : T.Comparison
  comparison = record { e = classifier ; matching = packed-boundary ; extend = extension }

  drop-square : (k : ℕᵉ) (z : Run.F (height (succᵉ k))) →
                trunc i (succᵉ k) (code (succᵉ k) z) ≡ code k (Run.drop (height k) z)
  drop-square = T.Comparison.drop-square comparison
