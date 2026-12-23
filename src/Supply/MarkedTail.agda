{-# OPTIONS --without-K #-}

-- The eventual subdiagram is levelwise equivalent to marking the
-- current block directly. Track the original generator and its pins.
module Supply.MarkedTail where

open import Supply.Marks
open import Supply.MarkedColimit
open import HoTT.Invariance using (module Change; module Seq; Sequence)
open import Construction.Supply using (module AtSupply)
open import Agda.Builtin.Unit using (tt)

private
  chain : ∀ {i} {A B C D : Set i} (e : A ≃ B) (f : Iso B C) (g : C ≃ D)
          (a : A) (b : B) (c : C) (d : D) →
          fst e a ≡ b → to f b ≡ c → fst g c ≡ d →
          to (asIso e then f then asIso g) a ≡ d
  chain e f g a ._ ._ ._ refl refl refl = refl

module Direct {i : Level} {Y : Set i} (D : Labels.Lab Y) {J : Set} (y : J → Y) where
  open Labels Y
  open Blocks D
  open Marking Y
  open Tail D
  open Placing D y

  include : ∀ A Z → Mark y A → Mark y (A ⊕ Z)
  include A Z ((a , u) , p) = ((λ j → inl (a j)) , (λ r s q → u r s (inl-inj q))) , p

  direct = λ n → Σ (C n) (λ x → Mark y (fst x))

  advance : ∀ n → direct n → direct (suc n)
  advance n z = move n (fst z) , include (fst (fst z)) B (snd z)

  diagram′ : Sequence (lsuc i)
  diagram′ = direct , advance

  module Delete (A Z : Lab) (m : Mark y A) where
    module Old = Cut y A m
    module New = Cut y (A ⊕ Z) (include A Z m)

    split : carrier New.complement → carrier (Old.complement ⊕ Z)
    split = λ { (inl x , q) → inl (x , λ h → q (fst h , ap inl (snd h))) ; (inr x , _) → inr x }

    merge : carrier (Old.complement ⊕ Z) → carrier New.complement
    merge = λ { (inl (x , q)) → inl x , (λ h → q (fst h , inl-inj (snd h)))
              ; (inr x) → inr x , λ { (j , ()) } }

    undo : ∀ u → split (merge u) ≡ u
    undo = λ { (inl x) → ap inl (Old.same refl) ; (inr x) → refl }

    redo : ∀ u → merge (split u) ≡ u
    redo = λ { (inl x , _) → New.same refl ; (inr x , _) → New.same refl }

    commute : New.complement ≡ Old.complement ⊕ Z
    commute = labelled New.complement (Old.complement ⊕ Z)
      (iso split merge redo undo) (λ { (inl x , _) → refl ; (inr x , _) → refl })

  deletion-square : (n : ℕ) (z : direct n) →
    Cut.complement y (fst (fst (advance n z))) (snd (advance n z)) ≡
    Cut.complement y (fst (fst z)) (snd z) ⊕ B
  deletion-square n z = Delete.commute (fst (fst z)) B (snd z)

  private
    restore : ∀ A (a : J → carrier A) (u : Injective a)
      (f : J → carrier (pool A)) (h : ∀ j → inl (a j) ≡ f j) →
      (v : Injective f) (q : ∀ j → label (pool A) (f j) ≡ y j) →
      include A (copies B)
        ((a , u) , (λ j → ap (label (pool A)) (h j) ∙ q j)) ≡ ((f , v) , q)
    restore A a u f h = hom-ind (λ j → inl (a j))
      (λ f h → (v : Injective f) (q : ∀ j → label (pool A) (f j) ≡ y j) →
        include A (copies B) ((a , u) , (λ j → ap (label (pool A)) (h j) ∙ q j)) ≡ ((f , v) , q))
      (λ v q → proof y (pool A) (include A (copies B) ((a , u) , q)) v) h

  embed : ∀ n → direct n → fst O.total n
  embed n z = (fst z , include (fst (fst z)) (copies B) (snd z)) , here (λ _ → tt)

  recover : ∀ n → fst O.total n → direct n
  recover n z = fst (fst z) ,
    ((λ j → fst (a j)) , (λ r s p → snd (fst m) r s (inv (snd (a r)) ∙ ap inl p ∙ snd (a s)))) ,
    (λ j → ap (label (pool (fst (fst (fst z))))) (snd (a j)) ∙ snd m j)
    where
    a = inside n (fst z) (snd z)
    m = snd (fst z)

  undo : ∀ n (z : direct n) → recover n (embed n z) ≡ z
  undo n z = ap (λ m → fst z , m) (proof y (fst (fst z)) (snd (recover n (embed n z))) (snd (fst (snd z))))

  redo : ∀ n (z : fst O.total n) → embed n (recover n z) ≡ z
  redo n z = subtype (unique n) (ap (λ b → fst (fst z) , b)
    (restore A (λ j → fst (a j)) (snd (fst (snd (recover n z))))
      (fst (fst m)) (λ j → snd (a j)) (snd (fst m)) (snd m)))
    where
    A = fst (fst (fst z))
    a = inside n (fst z) (snd z)
    m = snd (fst z)

  stages : ∀ n → Iso (direct n) (fst O.total n)
  stages n = iso (embed n) (recover n) (undo n) (redo n)

  square : ∀ n (z : direct n) →
    snd O.total n (embed n z) ≡ embed (suc n) (advance n z)
  square n z = subtype (unique (suc n)) (ap (λ b → move n (fst z) , b)
    (snd k ∙ inv (proof y (pool (A ⊕ B)) (snd (fst (embed (suc n) (advance n z)))) (fst k))))
    where
    A = fst (fst z)
    k = snd (marked A) y (snd (fst (embed n z)))

  module FiniteMarks (e : Finite J) where
    module E = Change diagram′ O.total stages square
    module G = O.From (later e)

    comparison : Iso (Seq.Colim diagram′) (AtSupply.Placed supply J y)
    comparison = asIso E.comparison then G.comparison then placements

    generator : ∀ n (z : direct n) →
      to comparison (Seq.ι diagram′ n z) ≡
      (Seq.ι sequence n (fst z) ,
       tr (Mark y) (inv (Seq.generator sequence cocone n (fst z)))
         (include (fst (fst z)) (copies B) (snd z)))
    generator n z = chain E.comparison G.comparison (P.compare cocone)
      (Seq.ι diagram′ n z) (Seq.ι O.total n (embed n z)) (Seq.ι diagram n (fst (embed n z))) _
      (E.generator n z) (G.generator n (embed n z))
      (P.generator cocone n (fst z) (snd (fst (embed n z))))
