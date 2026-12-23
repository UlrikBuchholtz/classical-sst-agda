{-# OPTIONS --safe --without-K #-}

-- Adequacy contracts the table of composition paths together with its squares.
module Construction.Move where

open import HoTT.Paths hiding (lift; cancel)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Faces.Columns using (Tag; _∘_)
open import Construction.Adequacy using (Adequate; AdequateAt)

private
  variable
    i j : Level

  second : {A : Set i} {D : A → Set j} {x y : A} {u : D x} {v : D y} →
           (e : _≡_ {A = Σ A D} (x , u) (y , v)) →
           tr D (inv (ap fst e)) v ≡ u
  second refl = refl

  -- With the name path fixed, only the suffix and its square vary.
  cancel : {A : Set i} {x y z : A} (p : x ≡ y) (t : x ≡ z) →
           isContr (Σ (y ≡ z) λ q → p ∙ q ≡ t)
  cancel refl t = (t , refl) , λ { (_ , refl) → refl }

-- If every placement determines a contractible total of a path and
-- its certificate, adequacy gives a common path with all certificates.
module Common {i j k : Level} (ext : FunExt j i) (extD : FunExt j k)
              {P : Set j} (adequate : AdequateAt i P)
              {X : Set i} {x y : X} (D : P → x ≡ y → Set k)
              (local : (p : P) → isContr (Σ (x ≡ y) (D p))) where
  private
    u : P → x ≡ y
    u p = fst (fst (local p))

    Fibre : Set (i ⊔ j)
    Fibre = Σ (x ≡ y) λ q → (λ (_ : P) → q) ≡ u
    Sections : Set (i ⊔ j ⊔ k)
    Sections = Σ (x ≡ y) λ q → (p : P) → D p q

    out : Fibre → Sections
    out (q , h) = q , λ p → tr (D p) (inv (happly h p)) (snd (fst (local p)))

    identify : (q : x ≡ y) (d : (p : P) → D p q) (p : P) →
               (q , d p) ≡ fst (local p)
    identify q d p = inv (snd (local p) (q , d p))

    comparison : (q : x ≡ y) (d : (p : P) → D p q) →
                 Σ ((λ (_ : P) → q) ≡ u) λ h →
                   happly h ≡ (λ p → ap fst (identify q d p))
    comparison q d = ext (λ p → ap fst (identify q d p))

    back : Sections → Fibre
    back (q , d) = q , fst (comparison q d)

    β : (v : Sections) → out (back v) ≡ v
    β (q , d) = ap (λ f → q , f) (funext extD λ p →
      ap (λ e → tr (D p) (inv e) (snd (fst (local p))))
         (happly (snd (comparison q d)) p) ∙ second (identify q d p))

  common : isContr Sections
  common = retract-contr back out β (adequate X x y u)

-- σ lists the remaining dimensions, starting with the current support.
-- At edges σ = suc. The update can take σ′ m = σ (suc m) definitionally.
-- Columns.Tag denotes a face mask, unrelated to the tags of supplied names.
module At (i : Level) (σ : Nat → Nat) where
  record Row : Set where
    constructor row
    field
      m d : Nat
      s : Tag (σ d) (σ m)
      l : Tag (σ zero) (σ d)
  open Row

  record Bank : Set (lsuc i) where
    field
      L : Nat → Set i
      F : ∀ {d m} → Tag (σ d) (σ m) → L m → L d

  module Raw (b : Bank) where
    open Bank b

    Path : (r : Row) → L (m r) → Set i
    Path r x = F (s r ∘ l r) x ≡ F (l r) (F (s r) x)

    Input : Set i
    Input = Σ Row λ r → L (m r)

    Table : Set i
    Table = (z : Input) → Path (fst z) (snd z)

    module Certified
      (Θ : Set (lsuc i)) (A : Θ → Nat → Set i) (α : (θ : Θ) {m : Nat} → A θ m → L m)
      (Cert : (r : Row) (θ : Θ) (a : A θ (m r)) → Path r (α θ a) → Set i)
      (unique : (r : Row) (θ : Θ) (a : A θ (m r)) →
                isContr (Σ (Path r (α θ a)) (Cert r θ a))) where
      Pl : (m : Nat) → L m → Set (lsuc i)
      Pl m x = Σ Θ λ θ → Σ (A θ m) λ a → α θ a ≡ x

      Move : Set (lsuc i)
      Move = Σ Table λ C → (r : Row) (θ : Θ) (a : A θ (m r)) →
               Cert r θ a (C (r , α θ a))

      -- J on the actual pin: both endpoints of q vary with the label.
      Pinned : (r : Row) (x : L (m r)) → Pl (m r) x → Path r x → Set i
      Pinned r .(α θ a) (θ , a , refl) q = Cert r θ a q

      local : (r : Row) (x : L (m r)) (p : Pl (m r) x) →
              isContr (Σ (Path r x) (Pinned r x p))
      local r .(α θ a) (θ , a , refl) = unique r θ a

      Entry : Input → Set (lsuc i)
      Entry z = Σ (Path (fst z) (snd z)) λ q →
                (p : Pl (m (fst z)) (snd z)) → Pinned (fst z) (snd z) p q

      pin : (v : Move) (r : Row) (x : L (m r)) (p : Pl (m r) x) →
            Pinned r x p (fst v (r , x))
      pin v r .(α θ a) (θ , a , refl) = snd v r θ a

      expand : Move → (z : Input) → Entry z
      expand v z = fst v z , pin v (fst z) (snd z)

      assemble : ((z : Input) → Entry z) → Move
      assemble h = (λ z → fst (h z)) , λ r θ a → snd (h (r , α θ a)) (θ , a , refl)

      module Construct (ext : FunExt (lsuc i) i) (ext′ : FunExt i (lsuc i))
                       (adequate : (m : Nat) (x : L m) → Adequate (Pl m x)) where
        entry-contr : (z : Input) → isContr (Entry z)
        entry-contr (r , x) = Common.common ext ext (adequate (m r) x) (Pinned r x) (local r x)

        entries-contr : isContr ((z : Input) → Entry z)
        entries-contr = (λ z → fst (entry-contr z)) ,
                        λ h → funext ext′ λ z → snd (entry-contr z) (h z)

        move-contr : isContr Move
        move-contr = retract-contr expand assemble (λ _ → refl) entries-contr

    -- Composition on every row is part of the state. Truncation and
    -- adequacy are separate hypotheses, needed at different steps.
    record System : Set (lsuc (lsuc i)) where
      field
        Θ : Set (lsuc i)
        A : Θ → Nat → Set i
        α : (θ : Θ) {m : Nat} → A θ m → L m
        f : (θ : Θ) {d m : Nat} → Tag (σ d) (σ m) → A θ m → A θ d
        ρ : (θ : Θ) {d m : Nat} (s : Tag (σ d) (σ m)) (a : A θ m) →
            α θ (f θ s a) ≡ F s (α θ a)
        c : (θ : Θ) {k d m : Nat} (s : Tag (σ d) (σ m)) (l : Tag (σ k) (σ d)) (a : A θ m) →
            f θ (s ∘ l) a ≡ f θ l (f θ s a)
        tet : (θ : Θ) {n k d m : Nat} (s : Tag (σ d) (σ m)) (l : Tag (σ k) (σ d))
              (t : Tag (σ n) (σ k)) (a : A θ m) →
              c θ (s ∘ l) t a ∙ ap (f θ t) (c θ s l a) ≡ c θ s (l ∘ t) a ∙ c θ l t (f θ s a)

    module Fixed (n : System) where
      open System n

      Cert : (r : Row) (θ : Θ) (a : A θ (m r)) → Path r (α θ a) → Set i
      Cert (row m d s l) θ a q =
        ρ θ (s ∘ l) a ∙ q ≡ ap (α θ) (c θ s l a) ∙ ρ θ l (f θ s a) ∙ ap (F l) (ρ θ s a)

      unique : (r : Row) (θ : Θ) (a : A θ (m r)) →
               isContr (Σ (Path r (α θ a)) (Cert r θ a))
      unique (row m d s l) θ a =
        cancel (ρ θ (s ∘ l) a) (ap (α θ) (c θ s l a) ∙ ρ θ l (f θ s a) ∙ ap (F l) (ρ θ s a))

      open Certified Θ A α Cert unique public

      square : (v : Move) (θ : Θ) {d m : Nat} (s : Tag (σ d) (σ m))
               (l : Tag (σ zero) (σ d)) (a : A θ m) →
               ρ θ (s ∘ l) a ∙ fst v (row m d s l , α θ a) ≡
               ap (α θ) (c θ s l a) ∙ ρ θ l (f θ s a) ∙ ap (F l) (ρ θ s a)
      square v θ {d} {m} s l a = snd v (row m d s l) θ a
