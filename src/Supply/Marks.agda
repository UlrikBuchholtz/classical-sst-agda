{-# OPTIONS --without-K #-}

-- A mark is a finite list of different names together with its pins. Marks
-- can be cut out of a labelled set with decidable equality and put back.
-- A change of names carries a mark with its actual paths in Y.
module Supply.Marks where

open import HoTT.Logic public
open import HoTT.Univalence using (equiv-ind; identity)
open import Supply.Labels public
open import Faces.Finite public
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

private
  search : ∀ {i} {X : Set i} → Discrete X → ∀ n (f : Fin n → X) x → Dec (Fibre f x)
  search d zero f x = inr (λ { (() , _) })
  search d (suc n) f x with d (f first) x | search d n (λ k → f (next k)) x
  ... | inl p | _ = inl (first , p)
  ... | inr _ | inl (k , p) = inl (next k , p)
  ... | inr q | inr r = inr (λ { (first , p) → q p ; (next j , p) → r (j , p) })

  undo : ∀ {i} {X : Set i} {x y : X} (p : x ≡ y) → inv (inv p) ∙ refl ≡ p
  undo refl = refl

module Marking (i : Level) {j : Level} (Y : Set j) where
  open Labels i Y
  Mark : {J : Set} → (J → Y) → Lab → Set (i ⊔ j)
  Mark {J} y A = Σ (J ↪ carrier A) λ a → (j : J) → label A (fst a j) ≡ y j

  Shift : (A B : Lab) (e : carrier A ≃ carrier B)
          (h : ∀ a → label A a ≡ label B (fst e a)) → Set (lsuc i ⊔ j)
  Shift A B e h = Σ (A ≡ B) λ p → {J : Set} (y : J → Y) (m : Mark y A) →
    let a = fst (fst m) in Σ (Injective (λ j → fst e (a j))) λ k →
      tr (Mark y) p m ≡ (((λ j → fst e (a j)) , k) , (λ j → inv (h (a j)) ∙ snd m j))

  private
    module Initial (X : Set i) (f : X → Y) (s : IsSet X) where
      base : (t : IsSet X) → _≡_ {A = IsSet X} s t →
        Shift ((X , f) , s) ((X , f) , t) identity (λ _ → refl)
      base .s refl = refl , λ y m → snd (fst m) , refl

      along : (t : IsSet X) (g : X → Y) (h : ∀ x → f x ≡ g x) →
        Shift ((X , f) , s) ((X , g) , t) identity h
      along t g h = hom-ind f
        (λ g h → Shift ((X , f) , s) ((X , g) , t) identity h) (base t (set-prop s t)) h

      move : {Z : Set i} (e : X ≃ Z) (t : IsSet Z) (g : Z → Y)
        (h : ∀ x → f x ≡ g (fst e x)) →
        Shift ((X , f) , s) ((Z , g) , t) e h
      move e = equiv-ind
        (λ Z d → (t : IsSet Z) (g : Z → Y) (h : ∀ x → f x ≡ g (fst d x)) →
          Shift ((X , f) , s) ((Z , g) , t) d h) along e

  shift : (A B : Lab) (e : Iso (carrier A) (carrier B))
          (h : ∀ a → label A a ≡ label B (to e a)) → Shift A B (equiv e) h
  shift ((X , f) , s) ((Z , g) , t) e h = Initial.move X f s (equiv e) t g h

  proof : {J : Set} (y : J → Y) (A : Lab) (m : Mark y A) (v : Injective (fst (fst m))) →
          m ≡ ((fst (fst m) , v) , snd m)
  proof y A ((a , u) , p) v = ap (λ k → (a , k) , p)
    (fe λ r → fe λ t → fe λ q → injective-set a (snd A) u (u r t q) (v r t q))

  module Insert {J : Set} (y : J → Y) (s : IsSet J) (R : Lab) where
    add : Lab
    add = ((carrier R ⊎ J) , either (label R) y) , set-⊎ (snd R) s

    marked : Mark y add
    marked = (inr , λ _ _ p → inr-inj p) , λ _ → refl

  module Cut {J : Set} (y : J → Y) (A : Lab) (m : Mark y A) where
    a = fst (fst m)
    inj = snd (fst m)
    Hit = Fibre a

    complement : Lab
    complement = ((Σ (carrier A) λ x → ¬ (Hit x)) , (λ u → label A (fst u))) ,
      Closure.setΣ _ (snd A) (λ _ → Closure.prop-set neg-prop)

    same : {u v : carrier complement} → fst u ≡ fst v → u ≡ v
    same = subtype (λ _ → neg-prop)

    decide : Finite J → Discrete (carrier A) → ∀ x → Dec (Hit x)
    decide (n , e) d x with search d n (λ j → a (to e j)) x
    ... | inl (j , p) = inl (to e j , p)
    ... | inr q = inr (λ { (j , p) → q (back e j , ap a (right e j) ∙ p) })

    module Split (s : IsSet J) (test : ∀ x → Dec (Hit x)) where
      open Insert y s complement
      put : carrier add → carrier A
      put = either fst a

      unique : (u v : carrier add) → put u ≡ put v → u ≡ v
      unique (inl x) (inl z) p = ap inl (same p)
      unique (inl x) (inr j) p = absurd (snd x (j , inv p))
      unique (inr j) (inl x) p = absurd (snd x (j , p))
      unique (inr j) (inr k) p = ap inr (inj j k p)

      take : ∀ x → Dec (Hit x) → Fibre put x
      take x (inl (j , p)) = inr j , p
      take x (inr h) = inl (x , h) , refl

      e : Iso (carrier add) (carrier A)
      e = iso put (λ x → fst (take x (test x)))
        (λ u → unique _ _ (snd (take (put u) (test (put u))))) (λ x → snd (take x (test x)))

      labels : ∀ u → label add u ≡ label A (to e u)
      labels (inl x) = refl
      labels (inr j) = inv (snd m j)

      restore : Shift add A (equiv e) labels
      restore = shift add A e labels

      inverse : tr (Mark y) (fst restore) marked ≡ m
      inverse = snd (snd restore y marked) ∙
        inv (proof y A ((a , inj) , (λ j → inv (inv (snd m j)) ∙ refl))
                       (fst (snd restore y marked))) ∙
        ap (λ ps → (a , inj) , ps) (fe λ j → undo (snd m j))

  module DeleteInsert {J : Set} (y : J → Y) (s : IsSet J) (R : Lab) where
    open Insert y s R
    module C = Cut y add marked

    keep : carrier R → carrier C.complement
    keep x = inl x , λ { (j , ()) }

    recover : carrier C.complement → carrier R
    recover = λ { (inl x , _) → x ; (inr j , q) → absurd (q (j , refl)) }

    section : ∀ u → keep (recover u) ≡ u
    section = λ { (inl x , _) → C.same refl ; (inr j , q) → absurd (q (j , refl)) }

    delete-insert : C.complement ≡ R
    delete-insert = inv (labelled R C.complement (iso keep recover (λ _ → refl) section) (λ _ → refl))

