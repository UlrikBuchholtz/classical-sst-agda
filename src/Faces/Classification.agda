{-# OPTIONS --safe --without-K #-}

-- Preservation of every column test characterizes increasing selections.
module Faces.Classification where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; false; true)
open import HoTT.Equivalence using (Iso; iso)
open import HoTT.Sets using (IsSet; module Closure)
open import Faces.Columns using (_×_; Bits; Column; Test; Row; Checks; Tag; tag; _∘_)
open import Faces.Finite using (Fin; first; next)
open import Faces.Tests
open All
open Tag

private
  variable
    m n p t : Nat
    A B : Set

Ix : Nat → Set
Ix n = Fin (suc n)

_≺_ : Fin n → Fin n → Bool
first ≺ first = false
first ≺ next j = true
next i ≺ first = false
next i ≺ next j = i ≺ j

get : (n : Nat) → Ix n → Bits n → Bool
get zero first b = b
get (suc n) first v = fst v
get (suc n) (next i) v = get n i (snd v)

tab : (n : Nat) → (Ix n → Bool) → Bits n
tab zero f = f first
tab (suc n) f = f first , tab n (λ i → f (next i))

private
  tab-get : (n : Nat) (v : Bits n) → tab n (λ i → get n i v) ≡ v
  tab-get zero b = refl
  tab-get (suc n) (b , v) = pair refl (tab-get n v)

  get-tab : (n : Nat) (f : Ix n → Bool) (i : Ix n) → get n i (tab n f) ≡ f i
  get-tab zero f first = refl
  get-tab (suc n) f first = refl
  get-tab (suc n) f (next i) = get-tab n (λ j → f (next j)) i

  zeros : (n : Nat) → Bits n
  zeros zero = false
  zeros (suc n) = false , zeros n

  blank : (n : Nat) (i : Ix n) → get n i (zeros n) ≡ false
  blank zero first = refl
  blank (suc n) first = refl
  blank (suc n) (next i) = blank n i

  choose : Bool → Fin n → Fin (suc n)
  choose true i = first
  choose false i = next i

  -- A coordinate projection can be identified on one-hot inputs.
  locate : (n : Nat) → (Bits n → Bool) → Ix n
  locate zero f = first
  locate (suc n) f = choose (f (true , zeros n)) (locate n (λ v → f (false , v)))

  projection : (n : Nat) (i : Ix n) → locate n (get n i) ≡ i
  projection zero first = refl
  projection (suc n) first = refl
  projection (suc n) (next i) =
    ap (λ b → choose b (locate n (get n i))) (blank n i) ∙ ap next (projection n i)

  col : (n : Nat) → (Nat → Bits n) → Ix n → Column
  col n x i k = get n i (x k)

  -- Expose the two fields checked by the triangular tuple of proofs.
  diag : (n : Nat) (R : Test) (x : Nat → Bits n) → Checks n R x →
         (i : Ix n) → R true (col n x i) (col n x i) ≡ true
  diag zero R x h first = h
  diag (suc n) R x h first = fst h
  diag (suc n) R x h (next i) = diag n R (λ k → snd (x k)) (snd (snd h)) i

  row : (n : Nat) (R : Test) (c : Column) (x : Nat → Bits n) → Row n R c x →
        (j : Ix n) → R false c (col n x j) ≡ true
  row zero R c x h first = h
  row (suc n) R c x h first = fst h
  row (suc n) R c x h (next i) = row n R c (λ k → snd (x k)) (snd h) i

  off : (n : Nat) (R : Test) (x : Nat → Bits n) → Checks n R x →
        (i j : Ix n) → (i ≺ j) ≡ true → R false (col n x i) (col n x j) ≡ true
  off n R x h first first ()
  off (suc n) R x h first (next j) e = row n R (λ k → fst (x k)) (λ k → snd (x k)) (fst (snd h)) j
  off n R x h (next i) first ()
  off (suc n) R x h (next i) (next j) e = off n R (λ k → snd (x k)) (snd (snd h)) i j e

  mk-row : (n : Nat) (R : Test) (c : Column) (x : Nat → Bits n) →
           ((i : Ix n) → R false c (col n x i) ≡ true) → Row n R c x
  mk-row zero R c x r = r first
  mk-row (suc n) R c x r = r first , mk-row n R c (λ k → snd (x k)) (λ i → r (next i))

  mk : (n : Nat) (R : Test) (x : Nat → Bits n) →
       ((i : Ix n) → R true (col n x i) (col n x i) ≡ true) →
       ((i j : Ix n) → (i ≺ j) ≡ true → R false (col n x i) (col n x j) ≡ true) →
       Checks n R x
  mk zero R x d r = d first
  mk (suc n) R x d r =
    d first ,
    mk-row n R (λ k → fst (x k)) (λ k → snd (x k)) (λ i → r first (next i) refl) ,
    mk n R (λ k → snd (x k)) (λ i → d (next i)) (λ i j → r (next i) (next j))

  row-prop : (n : Nat) (R : Test) (c : Column) (x : Nat → Bits n) →
             (u v : Row n R c x) → u ≡ v
  row-prop zero R c x u v = prop u v
  row-prop (suc n) R c x u v =
    pair (prop (fst u) (fst v)) (row-prop n R c (λ k → snd (x k)) (snd u) (snd v))

  checks-prop : (n : Nat) (R : Test) (x : Nat → Bits n) →
                (u v : Checks n R x) → u ≡ v
  checks-prop zero R x u v = prop u v
  checks-prop (suc n) R x u v =
    pair (prop (fst u) (fst v))
      (pair (row-prop n R (λ k → fst (x k)) (λ k → snd (x k)) (fst (snd u)) (fst (snd v)))
            (checks-prop n R (λ k → snd (x k)) (snd (snd u)) (snd (snd v))))

  -- On the diagonal verify the proposed coordinate on every tuple.
  -- Above it only the strict inequality remains to be checked.
  sample : (t : Nat) → Column → Bits t → Bool
  sample t c v = c (encode t v)

  index : (t : Nat) → Column → Ix t
  index t c = locate t (sample t c)

  agrees : (t : Nat) → Column → Bits t → Bool
  agrees t c v = same (sample t c v) (get t (index t c) v)

  test : Nat → Test
  test t true c d = run (tuples t) (agrees t c)
  test t false c d = index t c ≺ index t d

Increasing : (Fin m → Fin n) → Set
Increasing {m} f = (i j : Fin m) → (i ≺ j) ≡ true → (f i ≺ f j) ≡ true

read : Tag p t → Ix p → Ix t
read {p} {t} u i = index t (col p (λ k → bits u (matrix t k)) i)

private
  same-yes : {b c : Bool} → b ≡ c → same b c ≡ true
  same-yes {b} refl = same-refl b

  order : {i j k l : Fin n} → i ≡ k → j ≡ l → (k ≺ l) ≡ true → (i ≺ j) ≡ true
  order refl refl h = h

  pick : (p t : Nat) → (Ix p → Ix t) → Bits t → Bits p
  pick p t f v = tab p (λ i → get t (f i) v)

  selected : (p t : Nat) (f : Ix p → Ix t) (x : Nat → Bits t) (i : Ix p) →
             ((k : Nat) → col p (λ a → pick p t f (x a)) i k ≡ col t x (f i) k)
  selected p t f x i k = get-tab p (λ j → get t (f j) (x k)) i

-- Select the triangular tuple directly. Each recursive tail of pick
-- reduces to the smaller pick, so the projections need no column casts.
module Literal (t : Nat) (R : Test) (x : Nat → Bits t) (h : Checks t R x) where
  take-row : (p : Nat) (f : Ix p → Ix t) (i : Ix t) →
             ((j : Ix p) → (i ≺ f j) ≡ true) →
             Row p R (col t x i) (λ a → pick p t f (x a))
  take-row zero f i e = off t R x h i (f first) (e first)
  take-row (suc p) f i e =
    off t R x h i (f first) (e first) , take-row p (λ j → f (next j)) i (λ j → e (next j))

  take-checks : (p : Nat) (f : Ix p → Ix t) → Increasing f →
                Checks p R (λ a → pick p t f (x a))
  take-checks zero f inc = diag t R x h (f first)
  take-checks (suc p) f inc =
    diag t R x h (f first) ,
    take-row p (λ j → f (next j)) (f first) (λ j → inc first (next j) refl) ,
    take-checks p (λ j → f (next j)) (λ i j → inc (next i) (next j))

direct : (f : Ix p → Ix t) → Increasing f → Tag p t
direct {p} {t} f inc = tag (pick p t f) (λ R x h → Literal.take-checks t R x h p f inc)

module Classification (ext : FunExt lzero lzero) where
  private
    input : (t : Nat) (i : Ix t) → index t (col t (matrix t) i) ≡ i
    input t i = ap (locate t) (funext ext (λ v → ap (get t i) (exhaustive t v))) ∙ projection t i

    diagonal : (t : Nat) (i : Ix t) (v : Bits t) → agrees t (col t (matrix t) i) v ≡ true
    diagonal t i v =
      same-yes (ap (get t i) (exhaustive t v) ∙ inv (ap (λ j → get t j v) (input t i)))

    valid : (t : Nat) → Checks t (test t) (matrix t)
    valid t = mk t (test t) (matrix t)
      (λ i → intro (tuples t) (agrees t (col t (matrix t) i)) (diagonal t i))
      (λ i j → order (input t i) (input t j))

    output : (u : Tag p t) → Checks p (test t) (λ k → bits u (matrix t k))
    output {t = t} u = tests u (test t) (matrix t) (valid t)

  strict : (u : Tag p t) → Increasing (read u)
  strict {p} {t} u = off p (test t) (λ k → bits u (matrix t k)) (output u)

  coordinate : (u : Tag p t) (i : Ix p) (v : Bits t) →
               get p i (bits u v) ≡ get t (read u i) v
  coordinate {p} {t} u i v =
    inv (ap (λ z → get p i (bits u z)) (exhaustive t v)) ∙
    same-sound (sample t c v) (get t (read u i) v) proof
    where
    x : Nat → Bits p
    x k = bits u (matrix t k)
    c : Column
    c = col p x i
    proof : agrees t c v ≡ true
    proof = elim (tuples t) (agrees t c) (diag p (test t) x (output u) i) v

  write : (f : Ix p → Ix t) → Increasing f → Tag p t
  write = direct

  private
    tag-path : (u v : Tag p t) → bits u ≡ bits v → u ≡ v
    tag-path {p} (tag b h) (tag .b k) refl =
      ap (tag b) (funext ext (λ R → funext ext (λ x → funext ext (λ z →
        checks-prop p R (λ k → b (x k)) (h R x z) (k R x z)))))

  write-read : (u : Tag p t) → write (read u) (strict u) ≡ u
  write-read {p} u = tag-path _ u (funext ext (λ v →
    ap (tab p) (funext ext (λ i → inv (coordinate u i v))) ∙ tab-get p (bits u v)))

  read-write : (f : Ix p → Ix t) (inc : Increasing f) → read (write f inc) ≡ f
  read-write {p} {t} f inc = funext ext (λ i →
    ap (index t) (funext ext (selected p t f (matrix t) i)) ∙ input t (f i))

  inc-prop : (f : Fin m → Fin n) (a b : Increasing f) → a ≡ b
  inc-prop f a b =
    funext ext (λ i → funext ext (λ j → funext ext (λ q → prop (a i j q) (b i j q))))

  selections : (p t : Nat) → Iso (Σ (Ix p → Ix t) Increasing) (Tag p t)
  selections p t = iso (λ z → write (fst z) (snd z)) back left write-read
    where
    back : Tag p t → Σ (Ix p → Ix t) Increasing
    back u = read u , strict u
    left : (x : Σ (Ix p → Ix t) Increasing) → back (write (fst x) (snd x)) ≡ x
    left (f , h) = lift (read-write f h)
      where
      lift : {g : Ix p → Ix t} {k : Increasing g} → g ≡ f →
             _≡_ {A = Σ (Ix p → Ix t) Increasing} (g , k) (f , h)
      lift {k = k} refl = ap (λ z → f , z) (inc-prop f k h)

  -- Compare actual masks by their action on vertex indices.
  read-compose : (s : Tag n t) (u : Tag p n) (i : Ix p) →
                 read (s ∘ u) i ≡ read s (read u i)
  read-compose {t = t} s u i =
    inv (projection t _) ∙
    ap (locate t) (funext ext λ v →
      inv (coordinate (s ∘ u) i v) ∙ coordinate u i (bits s v) ∙ coordinate s (read u i) v) ∙
    projection t _

  by-read : (u v : Tag p t) → ((i : Ix p) → read u i ≡ read v i) → u ≡ v
  by-read {p} {t} u v h = tag-path u v (funext ext λ z →
    inv (tab-get p (bits u z)) ∙
    ap (tab p) (funext ext λ i →
      coordinate u i z ∙ ap (λ j → get t j z) (h i) ∙ inv (coordinate v i z)) ∙
    tab-get p (bits v z))

  private
    recover-same : {x y : Bool} (p : x ≡ y) → same-sound x y (same-yes p) ≡ p
    recover-same {false} refl = refl
    recover-same {true} refl = refl

    bool-set : IsSet Bool
    bool-set {x} {y} p q =
      inv (recover-same p) ∙ ap (same-sound x y) (prop (same-yes p) (same-yes q)) ∙ recover-same q

    indices : (t : Nat) → IsSet (Ix t)
    indices t = Closure.Retract.set (get t) (locate t) (projection t)
                  (Closure.setΠ ext (λ _ → Bool) (λ _ → bool-set))

  tags-set : (p t : Nat) → IsSet (Tag p t)
  tags-set p t = Closure.Retract.set back to right
    (Closure.setΣ Increasing (Closure.setΠ ext (λ _ → Ix t) (λ _ → indices t))
      (λ f → Closure.prop-set (inc-prop f)))
    where open Iso (selections p t)
