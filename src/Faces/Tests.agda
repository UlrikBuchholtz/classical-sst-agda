{-# OPTIONS --safe --without-K #-}

-- Decidable tests on all bit tuples, and an exhaustive matrix of columns.
module Faces.Tests where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Faces.Columns using (_×_; Bits)

private
  variable
    m n p t : Nat
    A B : Set

pair : {x y : A} {u v : B} → x ≡ y → u ≡ v → _≡_ {A = A × B} (x , u) (y , v)
pair refl refl = refl

-- Equality to true is a proposition, by encoding its inhabitants.
data Unit : Set where
  star : Unit
data Empty : Set where

Truth : Bool → Set
Truth false = Empty
Truth true = Unit

_∧_ : Bool → Bool → Bool
false ∧ y = false
true ∧ y = y

canonical : (b : Bool) → Truth b → b ≡ true
canonical false ()
canonical true star = refl

truth : {b : Bool} → b ≡ true → Truth b
truth refl = star

recover : {b : Bool} (q : b ≡ true) → canonical b (truth q) ≡ q
recover refl = refl

unique : (b : Bool) (x y : Truth b) → x ≡ y
unique false ()
unique true star star = refl

prop : {b : Bool} (x y : b ≡ true) → x ≡ y
prop {b} x y = inv (recover x) ∙ ap (canonical b) (unique b (truth x) (truth y)) ∙ recover y

both : {a b : Bool} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
both refl refl = refl

split : (a b : Bool) → (a ∧ b) ≡ true → (a ≡ true) × (b ≡ true)
split false b ()
split true b q = refl , q

-- A finite universal test, also used below on finite ordinals.
record All (A : Set) : Set where
  constructor all
  field
    run : (A → Bool) → Bool
    intro : (f : A → Bool) → ((x : A) → f x ≡ true) → run f ≡ true
    elim : (f : A → Bool) → run f ≡ true → (x : A) → f x ≡ true
open All

bools : All Bool
bools = all (λ f → f false ∧ f true)
            (λ f h → both (h false) (h true))
            (λ f q → λ { false → fst (split _ _ q) ; true → snd (split _ _ q) })

tuples : (n : Nat) → All (Bits n)
tuples zero = bools
tuples (suc n) = all
  (λ f → run bools (λ b → run (tuples n) (λ v → f (b , v))))
  (λ f h → intro bools (λ b → run (tuples n) (λ v → f (b , v)))
            (λ b → intro (tuples n) (λ v → f (b , v)) (λ v → h (b , v))))
  (λ f h z → elim (tuples n) (λ v → f (fst z , v))
              (elim bools (λ b → run (tuples n) (λ v → f (b , v))) h (fst z)) (snd z))

same : Bool → Bool → Bool
same false false = true
same false true = false
same true false = false
same true true = true

-- Code the least significant bit first.
twice : Nat → Nat
twice zero = zero
twice (suc n) = suc (suc (twice n))

unpack : Nat → Bool × Nat
unpack zero = false , zero
unpack (suc zero) = true , zero
unpack (suc (suc k)) = fst (unpack k) , suc (snd (unpack k))

pack : Bool → Nat → Nat
pack false k = twice k
pack true k = suc (twice k)

un-pack : (b : Bool) (k : Nat) → unpack (pack b k) ≡ (b , k)
un-pack false zero = refl
un-pack true zero = refl
un-pack false (suc k) = ap (λ z → fst z , suc (snd z)) (un-pack false k)
un-pack true (suc k) = ap (λ z → fst z , suc (snd z)) (un-pack true k)

encode : (n : Nat) → Bits n → Nat
encode zero b = pack b zero
encode (suc n) (b , v) = pack b (encode n v)

matrix : (n : Nat) → Nat → Bits n
matrix zero k = fst (unpack k)
matrix (suc n) k = fst (unpack k) , matrix n (snd (unpack k))

exhaustive : (n : Nat) (v : Bits n) → matrix n (encode n v) ≡ v
exhaustive zero b = ap fst (un-pack b zero)
exhaustive (suc n) (b , v) =
  ap (λ z → fst z , matrix n (snd z)) (un-pack b (encode n v)) ∙ pair refl (exhaustive n v)

same-refl : (b : Bool) → same b b ≡ true
same-refl false = refl
same-refl true = refl

same-sound : (b c : Bool) → same b c ≡ true → b ≡ c
same-sound false false q = refl
same-sound false true ()
same-sound true false ()
same-sound true true q = refl
