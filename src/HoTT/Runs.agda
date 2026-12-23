{-# OPTIONS --safe --without-K #-}

-- Adding at the source lets one remove the first step by computation.
module HoTT.Runs where

open import HoTT.Paths
open import Agda.Builtin.Nat public using (zero; suc) renaming (Nat to ℕ)

data Run : ℕ → ℕ → Set where
  stay : ∀ {n} → Run n n
  step : ∀ {n t} → Run (suc n) t → Run n t

end : ℕ → ℕ → ℕ
end n zero = n
end n (suc r) = end (suc n) r

end-suc : ∀ n r → end (suc n) r ≡ suc (end n r)
end-suc n zero = refl
end-suc n (suc r) = end-suc (suc n) r

end-zero : ∀ r → end zero r ≡ r
end-zero zero = refl
end-zero (suc r) = end-suc zero r ∙ ap suc (end-zero r)

steps : ∀ n r → Run n (end n r)
steps n zero = stay
steps n (suc r) = step (steps (suc n) r)

append : ∀ {n t w} → Run n t → Run t w → Run n w
append stay b = b
append (step a) b = step (append a b)
