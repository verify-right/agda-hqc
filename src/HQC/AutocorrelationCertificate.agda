{-# OPTIONS --safe --without-K #-}
module HQC.AutocorrelationCertificate where

open import Data.Bool.Base using (T; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _*_; _^_; _≤ᵇ_; _<ᵇ_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Unit.Base using (tt)
open import Probability.FixedWeight using (upto)

-- Division-free run-class numerators for the weight-67 HQC-1 slice.
class : ℕ → ℕ
class zero = 0
class (suc b) = 17669 * ((66 C b) * (17601 C b))

tail : ℕ
tail = upto (λ b → (if 25 ≤ᵇ (67 ∸ b) then 1 else 0) * class b) 42

certificate : T (((2 * 17668 * tail) * (2 ^ 128)) <ᵇ (17669 C 67))
certificate = tt

