{-# OPTIONS --without-K #-}

-- Read a cocone along positive finite blocks and extend a null-homotopy
-- back to every stage.
module Supply.Blocks where

open import Supply.NullTransitions public
open import HoTT.Runs public

private
  assoc : ∀ {i} {Z : Set i} {w x y z : Z} (p : w ≡ x) (q : x ≡ y) (r : y ≡ z) →
          p ∙ q ∙ r ≡ p ∙ (q ∙ r)
  assoc refl q r = refl

module Blocks {i : Level} (D : Sequence i) (extra : ℕ → ℕ) where
  private
    X = fst D
    m = snd D

  target : ℕ → ℕ
  target n = end (suc n) (extra n)

  block : ∀ n → Run n (target n)
  block n = step (steps (suc n) (extra n))

  act : ∀ {n t} → Run n t → X n → X t
  act stay x = x
  act (step a) x = act a (m _ x)

  private
    u : ℕ → ℕ
    u zero = zero
    u (suc n) = target (u n)

    -- Remove one transition from a run followed by a positive block.
    cut : ∀ {n t} → Run n t → Run (suc n) (target t)
    cut {n} stay = steps (suc n) (extra n)
    cut {t = t} (step a) = append a (block t)

    prefix : ∀ n → Run n (u n)
    prefix zero = stay
    prefix (suc n) = cut (prefix n)

    selected : Sequence i
    selected = (λ k → X (u k)) , λ k → act (block (u k))

    module Read {j : Level} {Z : Set j} (c : Seq.Cone D Z) where
      v = fst c
      h = snd c

      walk : ∀ {n t} (a : Run n t) x → v n x ≡ v t (act a x)
      walk stay x = refl
      walk {n} (step a) x = h n x ∙ walk a (m n x)

      read : Seq.Cone selected Z
      read = (λ k → v (u k)) , λ k → walk (block (u k))

      module To (z : Z) where
        Paths : ℕ → Set (i ⊔ j)
        Paths n = (x : X n) → v n x ≡ z

        follow : ∀ {n t} → Run n t → Paths t → Paths n
        follow stay p = p
        follow {n} (step a) p = λ x → h n x ∙ follow a p (m n x)

        unfold : ∀ {n t} (a : Run n t) (p : Paths t) x →
                 follow a p x ≡ walk a x ∙ p (act a x)
        unfold stay p x = refl
        unfold {n} (step a) p x =
          ap (λ q → h n x ∙ q) (unfold a p (m n x)) ∙
          inv (assoc (h n x) (walk a (m n x)) (p (act a (m n x))))

        split : ∀ {n t w} (a : Run n t) (b : Run t w)
                (p : Paths t) (q : Paths w) → (∀ y → p y ≡ follow b q y) →
                ∀ x → follow a p x ≡ follow (append a b) q x
        split stay b p q e x = e x
        split {n} (step a) b p q e x = ap (λ r → h n x ∙ r) (split a b p q e (m n x))

        first : ∀ {n t} (a : Run n t) (p : Paths (target t)) x →
                follow (append a (block t)) p x ≡ h n x ∙ follow (cut a) p (m n x)
        first stay p x = refl
        first (step a) p x = refl

        module Extend (e : read ≡ Cones.point selected Z z) where
          comparison = to (Cones.paths selected Z read (Cones.point selected Z z)) e
          p = fst comparison

          along : ∀ k x → p k x ≡ follow (block (u k)) (p (suc k)) x
          along k x = inv (right-unit (p k x)) ∙ inv (snd comparison k x) ∙
                      inv (unfold (block (u k)) (p (suc k)) x)

          H : ∀ n → Paths n
          H n = follow (prefix n) (p n)

          compatible : ∀ n x → H n x ≡ h n x ∙ H (suc n) (m n x)
          compatible n x = split (prefix n) (block (u n)) (p n) (p (suc n)) (along n) x ∙
                           first (prefix n) (p (suc n)) x

          all : c ≡ Cones.point D Z z
          all = Cones.match D Z c (Cones.point D Z z) H
            (λ n x → inv (compatible n x) ∙ inv (right-unit (H n x)))

  module Diagonal {j : Level} (Z : Set j) (a : X zero)
    (ν : ∀ n (g : X (target n) → Z) b x → g (act (block n) x) ≡ g (act (block n) b)) where
    open Seq D
    private
      points : ∀ k → X (u k)
      points zero = a
      points (suc k) = act (block (u k)) (points k)

      opaque
        e : isEquiv (Cones.point selected Z)
        e = snd (equiv (Uniform.constants-iso selected Z
          (λ k → points (suc k)) (λ k g → ν (u k) g (points k))))

      module From (f : Colim → Z) where
        open Read (restrict f)
        z = fst (fst (e read))

        same : f ≡ (λ _ → z)
        same = reflect up (To.Extend.all z (inv (snd (fst (e read)))) ∙ inv (Cones.constant D Z z))

        law : (λ (_ : Colim) → f (ι zero a)) ≡ f
        law = ap (λ g _ → g (ι zero a)) same ∙ inv same

    diagonal : isEquiv (λ (z : Z) (_ : Colim) → z)
    diagonal = snd (equiv (iso (λ z _ → z) (λ f → f (ι zero a)) (λ _ → refl) From.law))
