{-# OPTIONS --without-K #-}

-- The single test on labelled sets: adjoining a fixed countable
-- block has acyclic colimit on the indicated components.
module Supply.LabelledBlocks where

open import HoTT.Truncation
open import HoTT.Sequential
open import HoTT.Acyclic using (Acyclic)
open import Supply.Labels public
open import Supply.BinaryBlocks using (Test; single; acyclic-binary)

module Blocks {i : Level} {Y : Set i} (D : Labels.Lab Y) where
  open Labels Y
  B = copies D

  block : ℕ → Lab
  block zero = B
  block (suc n) = block n ⊕ B

  binary : Lab → Lab → Lab
  binary A Z = A ⊕ (copies Z ⊕ B)

  collapse : ∀ n → block n ≡ B
  collapse zero = refl
  collapse (suc n) = ap (λ Z → Z ⊕ B) (collapse n) ∙ interleave D

  absorb : ∀ n → block n ⊕ B ≡ B
  absorb n = collapse (suc n)

  absorb-copies : ∀ n → copies (block n) ⊕ B ≡ B
  absorb-copies n = ap (λ Z → Z ⊕ B) (ap copies (collapse n) ∙ flatten D) ∙ interleave D

  axis : ∀ n A → binary A (block n) ≡ A ⊕ B
  axis n A = ap (A ⊕_) (absorb-copies n)

  diagonal : ∀ n A → binary A A ≡ binary (block n) A
  diagonal n A =
    inv (associate A (copies A) B) ∙ ap (_⊕ B) (insert A) ∙
    ap (copies A ⊕_) (inv (absorb n)) ∙ inv (associate (copies A) (block n) B) ∙
    ap (_⊕ B) (exchange (copies A) (block n)) ∙ associate (block n) (copies A) B

  C = λ n → Σ Lab λ A → ∥ block n ≡ A ∥

  point : ∀ n → C n
  point n = block n , ∣ refl ∣

  over : ∀ n {x y : C n} → fst x ≡ fst y → x ≡ y
  over n = subtype (λ _ → squash)

  connected : ∀ n (x : C n) → ∥ point n ≡ x ∥
  connected n x = map (over n {point n} {x}) (snd x)

  move : ∀ n → C n → C (suc n)
  move n x = (fst x ⊕ B) , map (ap (_⊕ B)) (snd x)

  pointing : ∀ n → move n (point n) ≡ point (suc n)
  pointing n = over (suc n) refl

  combine : ∀ n → C n → C n → C (suc n)
  combine n x y = binary (fst x) (fst y) ,
    map₂ (λ p q → ap (_⊕ B) p ∙ inv (axis n (fst x)) ∙ ap (binary (fst x)) q)
         (snd x) (snd y)

  test : ∀ n → Test (point n) (move n)
  test n = single (combine n) (λ x → over (suc n) (axis n (fst x)))
                              (λ x → over (suc n) (diagonal n (fst x)))

  sequence : Sequence (lsuc i)
  sequence = C , move

  acyclic-blocks : Acyclic (Seq.Colim sequence)
  acyclic-blocks = acyclic-binary sequence point pointing connected test
