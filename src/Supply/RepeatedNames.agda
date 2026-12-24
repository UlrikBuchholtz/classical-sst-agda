{-# OPTIONS --without-K #-}

-- Names over the telescope A ↦ ℕ × A, and acyclicity of the marks in them.
--
-- A name over A consists of an element of A and a sequence of numbers which
-- is eventually zero. The transition absorbs the first number into the copy
-- index. So every finite list of names ends up in A itself.
module Supply.RepeatedNames where

open import Supply.Marks
open import Supply.Numbers
open import Supply.Adequacy using (acyclic-iso)
open import Supply.Eventual using (module Eventual)
open import Supply.Repetition using (telescope)
open import Supply.RepeatedCovers using (Cover; module Repeat)
open import HoTT.Pullback using (module Pullback; module Seq; Sequence)
open import HoTT.Invariance using (module Change)
open import HoTT.Acyclic using (Acyclic)
open import Agda.Builtin.Unit using (tt)

-- Nonzero sequences which are eventually zero. The last entry n stands for
-- the value suc n, so that every sequence has one presentation.
data Tail : Set where
  last : ℕ → Tail
  more : ℕ → Tail → Tail

private
  decide-tail : Discrete Tail
  decide-tail (last n) (last k) with decide-ℕ n k
  ... | inl p = inl (ap last p)
  ... | inr q = inr λ { refl → q refl }
  decide-tail (last n) (more k t) = inr λ ()
  decide-tail (more n t) (last k) = inr λ ()
  decide-tail (more n t) (more k u) with decide-ℕ n k | decide-tail t u
  ... | inl refl | inl refl = inl refl
  ... | inl p | inr q = inr λ { refl → q refl }
  ... | inr q | _ = inr λ { refl → q refl }

  length : Tail → ℕ
  length (last n) = 1
  length (more n t) = suc (length t)

module Pool (i : Level) {j : Level} (Y : Set j) where
  open Labels i Y
  open Marking i Y

  tails : Lab → Lab
  tails A = (Σ Tail (λ _ → carrier A) , λ z → label A (snd z)) ,
            product-set (discrete-set decide-tail) (snd A)

  -- The left summand has the sequence zero.
  pool : Lab → Lab
  pool A = A ⊕ tails A

  slide : ∀ A → Iso (carrier (pool A)) (carrier (pool (copies A)))
  slide A = iso
    (λ { (inl x) → inl (zero , x)
       ; (inr (last n , x)) → inl (suc n , x)
       ; (inr (more n t , x)) → inr (t , n , x) })
    (λ { (inl (zero , x)) → inl x
       ; (inl (suc n , x)) → inr (last n , x)
       ; (inr (t , n , x)) → inr (more n t , x) })
    (λ { (inl x) → refl ; (inr (last n , x)) → refl ; (inr (more n t , x)) → refl })
    (λ { (inl (zero , x)) → refl ; (inl (suc n , x)) → refl ; (inr z) → refl })

  labels : ∀ A a → label (pool A) a ≡ label (pool (copies A)) (to (slide A) a)
  labels A = λ { (inl x) → refl ; (inr (last n , x)) → refl ; (inr (more n t , x)) → refl }

  opaque
    marked : ∀ A → Shift (pool A) (pool (copies A)) (equiv (slide A)) (labels A)
    marked A = shift (pool A) (pool (copies A)) (slide A) (labels A)

  -- The number of transitions after which a name lies in the left summand.
  time : ∀ A → carrier (pool A) → ℕ
  time A (inl _) = zero
  time A (inr (t , _)) = length t

  decrease : ∀ A a k → time A a ≤ suc k → time (copies A) (to (slide A) a) ≤ k
  decrease A (inl a) k h = h
  decrease A (inr (last n , a)) k h = h
  decrease A (inr (more n t , a)) k h = h

  extract : ∀ A a → time A a ≤ zero → Σ (carrier A) (λ u → inl u ≡ a)
  extract A (inl a) h = a , refl
  extract A (inr (last n , a)) ()
  extract A (inr (more n t , a)) ()

  include : {J : Set} {y : J → Y} (A : Lab) → Mark y A → Mark y (pool A)
  include A ((a , u) , p) = ((λ j → inl (a j)) , λ r s q → u r s (inl-inj q)) , p

module Repeated {i j k : Level} {Y : Set j} {P : Set k} (D : P → Cover i Y)
                (inhabited : ∥ P ∥) (connected : (p q : P) → ∥ p ≡ q ∥) where
  open Labels i Y hiding (insert)
  open Marking i Y
  open Pool i Y
  open Repeat D inhabited connected using (T; move; acyclic-after; module Marks)
  open Repeat D inhabited connected public
    using (parameter; parameter-inhabited; parameter-connected)

  private
    l = lsuc i ⊔ j ⊔ k
    D∞ = telescope move

  cocone : Seq.Cone D∞ Lab
  cocone = (λ n x → pool (fst x)) , λ n x → fst (marked (fst x))

  names : parameter → Lab
  names = Seq.rec D∞ cocone

  module Placements {J : Set} (e : Finite J) (y : J → Y) where
    open Marks e y using (Marked; plus; advance; insertion; square)
    private module Pb = Pullback D∞ (Mark y)

    stage : ℕ → Set l
    stage n = Σ T λ x → Mark y (pool (fst x))

    step : ∀ n → stage n → stage (suc n)
    step = snd (Pb.diagram cocone)

    private
      within : ∀ A → Mark y (pool A) → ℕ → Set
      within A m k = (j : J) → time A (fst (fst m) j) ≤ k

      consume : ∀ A m k → within A m (suc k) → within (copies A) (tr (Mark y) (fst (marked A)) m) k
      consume A m k h = tr (λ u → within (copies A) u k) (inv (snd (snd (marked A) y m)))
        (λ j → decrease A (fst (fst m) j) k (h j))

      -- All marks lie in the left summand.
      record Here (n : ℕ) (x : stage n) : Set l where
        constructor here
        field ready : within (fst (fst x)) (snd x) zero

      persist : ∀ n x → Here n x → Here (suc n) (step n x)
      persist n x (here h) = here (consume (fst (fst x)) (snd x) zero
        (λ j → ≤-later (time (fst (fst x)) (fst (fst (snd x)) j)) (h j)))

      unique : ∀ n x → IsProp (Here n x)
      unique n x (here h) (here q) = ap here
        (fe λ j → ≤-prop (time (fst (fst x)) (fst (fst (snd x)) j)) zero (h j) (q j))

    module O = Eventual (stage , step) Here persist unique

    private
      run : ∀ k n (x : stage n) → within (fst (fst x)) (snd x) k → O.Later n x
      run zero n x h = O.now (here h)
      run (suc k) n x h = O.wait (run k (suc n) (step n x) (consume (fst (fst x)) (snd x) k h))

    later : ∀ n x → O.Later n x
    later n x = run (fst w) n x (snd w)
      where w = bound e (λ j → time (fst (fst x)) (fst (fst (snd x)) j))

    private
      inside : ∀ n x → Here n x → (j : J) →
        Σ (carrier (fst (fst x))) (λ a → inl a ≡ fst (fst (snd x)) j)
      inside n x (here h) j = extract (fst (fst x)) (fst (fst (snd x)) j) (h j)

      restore : ∀ A (a : J → carrier A) (u : Injective a)
        (f : J → carrier (pool A)) (h : ∀ j → inl (a j) ≡ f j) →
        (v : Injective f) (q : ∀ j → label (pool A) (f j) ≡ y j) →
        include A ((a , u) , λ j → ap (label (pool A)) (h j) ∙ q j) ≡ ((f , v) , q)
      restore A a u f h = hom-ind (λ j → inl (a j))
        (λ f h → (v : Injective f) (q : ∀ j → label (pool A) (f j) ≡ y j) →
          include A ((a , u) , λ j → ap (label (pool A)) (h j) ∙ q j) ≡ ((f , v) , q))
        (λ v q → proof y (pool A) (include A ((a , u) , q)) v) h

    embed : ∀ n → Marked → fst O.total n
    embed n z = (fst z , include (fst (fst z)) (snd z)) , here (λ _ → tt)

    recover : ∀ n → fst O.total n → Marked
    recover n z = fst (fst z) ,
      ((λ j → fst (a j)) , λ r s p → snd (fst m) r s (inv (snd (a r)) ∙ ap inl p ∙ snd (a s))) ,
      λ j → ap (label (pool (fst (fst (fst z))))) (snd (a j)) ∙ snd m j
      where
      a = inside n (fst z) (snd z)
      m = snd (fst z)

    private
      undo : ∀ n z → recover n (embed n z) ≡ z
      undo n z = ap (λ m → fst z , m)
        (proof y (fst (fst z)) (snd (recover n (embed n z))) (snd (fst (snd z))))

      redo : ∀ n z → embed n (recover n z) ≡ z
      redo n z = subtype (unique n) (ap (λ b → fst (fst z) , b)
        (restore A (λ j → fst (a j)) (snd (fst (snd (recover n z))))
          (fst (fst m)) (λ j → snd (a j)) (snd (fst m)) (snd m)))
        where
        A = fst (fst (fst z))
        a = inside n (fst z) (snd z)
        m = snd (fst z)

      transition : ∀ n z → snd O.total n (embed n z) ≡ embed (suc n) (advance z)
      transition n z = subtype (unique (suc n)) (ap (λ b → move (fst z) , b)
        (snd r ∙ inv (proof y (pool (copies A)) (snd (fst (embed (suc n) (advance z)))) (fst r))))
        where
        A = fst (fst z)
        r = snd (marked A) y (snd (fst (embed n z)))

      -- The marks in the pools are the marks in the stages themselves.
      module E = Change (telescope advance) O.total
        (λ n → iso (embed n) (recover n) (undo n) (redo n)) transition
      module G = O.From later

      -- Inserting the marks removes them from the telescope.
      module I = Change (telescope (λ x → move (plus x))) (telescope advance)
        (λ n → insertion) (λ n x → inv (square x))

    opaque
      acyclic : Acyclic (Σ parameter λ θ → Mark y (names θ))
      acyclic = acyclic-iso (asIso I.comparison then asIso E.comparison then G.comparison then
        asIso (Pb.compare cocone)) (acyclic-after plus)
