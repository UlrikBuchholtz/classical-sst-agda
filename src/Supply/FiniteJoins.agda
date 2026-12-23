{-# OPTIONS --without-K #-}

-- Finite approximations to mere paths. Pair two equally deep labels by
-- nesting, then reserve one more join so arbitrary left labels agree
-- over a given path.
module Supply.FiniteJoins where

open import HoTT.Join public
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

private variable i : Level

E : ℕ → Set i → Set i
E zero A = A
E (suc r) A = E r A ⋆ E r A

label : {A : Set i} → (r : ℕ) → A → E r A
label zero x = x
label (suc r) x = jl (label r x)

mapE : {A B : Set i} → (r : ℕ) → (A → B) → E r A → E r B
mapE zero f = f
mapE (suc r) f = join-rec (λ x → jl (mapE r f x)) (λ y → jr (mapE r f y))
                           (λ x y → edge (mapE r f x , mapE r f y))

bump : ℕ → ℕ → ℕ
bump zero r = r
bump (suc k) r = suc (bump k r)

insert : {A : Set i} → (k r : ℕ) → E r A → E (bump k r) A
insert zero r v = v
insert (suc k) r v = jl (insert k r v)

extra height : ℕ → ℕ
extra zero = zero
extra (suc n) = bump (height n) (height n)
height n = suc (extra n)

private
  nest : (l r : ℕ) (A : Set i) → E l (E r A) ≡ E (bump l r) A
  nest zero r A = refl
  nest (suc l) r A = ap (λ Z → Z ⋆ Z) (nest l r A)

pair : {A B C : Set i} (r : ℕ) (f : A → B → C) →
       E r A → E r B → E (bump r r) C
pair {C = C} r f x y = tr (λ Z → Z) (nest r r C) (mapE r (λ a → mapE r (f a) y) x)

agree : {Y : Set i} (P : Y → Set i) {x y : Y} (p : x ≡ y)
        {u : P x} {v : P y} →
        _≡_ {A = Σ Y λ z → P z ⋆ P z} (x , jl u) (y , jl v)
agree P {x} refl {u} {v} = ap (λ z → x , z) (edge (u , v) ∙ inv (edge (v , v)))

-- A section on each half suffices to obtain a joined section.
private
  cross : {Y : Set i} (P : Y → Set i) {u v : Y} (p : u ≡ v)
          (l : P u) (r : P v) → tr (λ y → P y ⋆ P y) p (jl l) ≡ jr r
  cross P refl l r = edge (l , r)

cover : {Y : Set i} (P : (Y ⋆ Y) → Set i)
        (l : ∀ u → P (jl u)) (r : ∀ v → P (jr v)) → ∀ y → P y ⋆ P y
cover {Y = Y} P l r = back (Join.Dep.up Y Y (λ y → P y ⋆ P y))
  ((λ v → jr (r v)) , (λ u → jl (l u)) , λ z → cross P (edge z) (l (fst z)) (r (snd z)))
