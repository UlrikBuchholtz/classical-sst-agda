{-# OPTIONS --without-K #-}

-- Transfer acyclicity to the safe interface at any test level. Going
-- back only needs adequacy at the level of the suspension itself.
module Supply.Adequacy where

open import HoTT.Acyclic
open import Construction.Adequacy using (AdequateAt; sum)

adequate : ∀ {i j} {A : Set j} → Acyclic A → AdequateAt i A
adequate {A = A} c X = Acyclicity.diagonal A c

acyclic : ∀ {i} {A : Set i} → AdequateAt i A → Acyclic A
acyclic {A = A} a = Acyclicity.converse A (a Susp north south)
  where open Suspension A

acyclic-sum : ∀ {i j} {A : Set i} {B : A → Set j} →
              Acyclic A → ((x : A) → Acyclic (B x)) → Acyclic (Σ A B)
acyclic-sum a b = acyclic (sum ext ext (adequate a) (λ x → adequate (b x)))

-- Descend the meridian of B after restricting it along a retraction.
acyclic-retract : ∀ {i j} {A : Set i} {B : Set j} (s : B → A) (r : A → B) →
                  (∀ y → r (s y) ≡ y) → Acyclic A → Acyclic B
acyclic-retract {A = A} {B = B} s r h a = contract (fst w) (λ y → happly (snd w) (s y) ∙ ap merid (h y))
  where
  open Suspension B
  w = fst (Acyclicity.diagonal A a north south (λ x → merid (r x)))

acyclic-iso : ∀ {i j} {A : Set i} {B : Set j} → Iso A B → Acyclic A → Acyclic B
acyclic-iso e = acyclic-retract (back e) (to e) (right e)
