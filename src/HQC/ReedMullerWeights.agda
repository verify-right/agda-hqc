{-# OPTIONS --safe --cubical-compatible #-}
-- Weights of duplicated first-order Reed–Muller codewords.
--
-- `translate`: the distance from codeword m₀ to codeword m₁ is the weight
-- of the codeword m₀ ⊕ m₁ (distance to the zero codeword), so the code is
-- linear and distances between codewords are weights.
--
-- `weight`: with r copies of RM(1, d), the codeword of slope s and constant
-- c has weight
--   r·2^(d−1)  if s ≠ 0,     r·2^d  if s = 0 and c = 1,     0  otherwise.
-- So the 2^(d+1) − 2 non-constant codewords all have weight r·2^(d−1)
-- (MacWilliams and Sloane, The Theory of Error-Correcting Codes, 1977,
-- Ch. 13, Theorem 3, for r = 1). In HQC (d = 7, r = 3 or 5) a competitor
-- of the sent codeword differs from it in 64r or 128r positions.
module HQC.ReedMullerWeights where

open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∨_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as N
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; sym)
open import HQC.ReedMuller

-- Coordinatewise sum of symbols.
_⊕_ : ∀ {d} → Symbol d → Symbol d → Symbol d
(s , c) ⊕ (t , e) = zipWith _xor_ s t , c xor e

zero-symbol : ∀ d → Symbol d
zero-symbol d = replicate d false , false

any : ∀ {d} → Vec Bool d → Bool
any [] = false
any (h ∷ s) = h ∨ any s

private
  phase-xor : ∀ h h′ c c′ → phase h c xor phase h′ c′ ≡ phase (h xor h′) (c xor c′)
  phase-xor false false false false = refl
  phase-xor false false false true = refl
  phase-xor false false true false = refl
  phase-xor false false true true = refl
  phase-xor false true false false = refl
  phase-xor false true false true = refl
  phase-xor false true true false = refl
  phase-xor false true true true = refl
  phase-xor true false false false = refl
  phase-xor true false false true = refl
  phase-xor true false true false = refl
  phase-xor true false true true = refl
  phase-xor true true false false = refl
  phase-xor true true false true = refl
  phase-xor true true true false = refl
  phase-xor true true true true = refl

  errors-replicate : ∀ r c c′ → errors (replicate r c) c′ ≡ errors (replicate r false) (c xor c′)
  errors-replicate zero c c′ = refl
  errors-replicate (suc r) false c′ = refl
  errors-replicate (suc r) true false = cong suc (errors-replicate r true false)
  errors-replicate (suc r) true true = errors-replicate r true true

translate : ∀ {d} r (m₀ m₁ : Symbol d) → distance (encode r m₀) m₁ ≡ distance (encode r (zero-symbol d)) (m₀ ⊕ m₁)
translate r ([] , c) ([] , c′) = errors-replicate r c c′
translate r (h ∷ s , c) (h′ ∷ s′ , c′) =
  cong₂ _+_ (translate r (s , c) (s′ , c′))
    (trans (translate r (s , phase h c) (s′ , phase h′ c′))
      (cong (λ b → distance (encode r (zero-symbol _)) (zipWith _xor_ s s′ , b)) (phase-xor h h′ c c′)))

-- The weight formula.
weight-of : ∀ d (r : ℕ) → Symbol d → ℕ
weight-of zero r (s , c) = if c then r else 0
weight-of (suc d) r (s , c) = if any s then r * 2 ^ d else (if c then r * 2 ^ suc d else 0)

private
  errors-zero : ∀ r c → errors (replicate r false) c ≡ (if c then r else 0)
  errors-zero zero false = refl
  errors-zero zero true = refl
  errors-zero (suc r) false = errors-zero r false
  errors-zero (suc r) true = cong suc (errors-zero r true)

  double : ∀ a → a + a ≡ 2 * a
  double a = cong (a +_) (sym (N.+-identityʳ a))

  -- r·2^d = r·2^(d−1) + r·2^(d−1) for d ≥ 1, written at d + 1.
  halves : ∀ r d → r * 2 ^ d + r * 2 ^ d ≡ r * 2 ^ suc d
  halves r d = trans (double (r * 2 ^ d)) (trans (sym (N.*-assoc 2 r (2 ^ d)))
    (trans (cong (_* 2 ^ d) (N.*-comm 2 r)) (N.*-assoc r 2 (2 ^ d))))

weight : ∀ d r (m : Symbol d) → distance (encode r (zero-symbol d)) m ≡ weight-of d r m
weight zero r ([] , c) = errors-zero r c
weight (suc zero) r (h ∷ [] , c) = goal h c
  where
  goal : ∀ h c → errors (replicate r false) c + errors (replicate r false) (phase h c) ≡ weight-of 1 r (h ∷ [] , c)
  goal false false = trans (cong₂ _+_ (errors-zero r false) (errors-zero r false)) refl
  goal false true = trans (cong₂ _+_ (errors-zero r true) (errors-zero r true))
    (trans (double r) (N.*-comm 2 r))
  goal true false = trans (cong₂ _+_ (errors-zero r false) (errors-zero r true)) (sym (N.*-identityʳ r))
  goal true true = trans (cong₂ _+_ (errors-zero r true) (errors-zero r false)) (trans (N.+-identityʳ r) (sym (N.*-identityʳ r)))
weight (suc (suc d)) r (h ∷ s , c) =
  trans (cong₂ _+_ (weight (suc d) r (s , c)) (weight (suc d) r (s , phase h c))) (goal h (any s) c)
  where
  -- The value depends on s only through any s.
  goal : ∀ h a c → (if a then r * 2 ^ d else (if c then r * 2 ^ suc d else 0))
                   + (if a then r * 2 ^ d else (if phase h c then r * 2 ^ suc d else 0))
                 ≡ (if h ∨ a then r * 2 ^ suc d else (if c then r * 2 ^ suc (suc d) else 0))
  goal false true c = halves r d
  goal true true c = halves r d
  goal false false false = refl
  goal false false true = halves r (suc d)
  goal true false false = refl
  goal true false true = N.+-identityʳ _

-- HQC's duplicated RM(1, 7) with 3 copies: the codewords of 128·3 = 384
-- bits have weights 0, 192 (all 254 non-constant ones) and 384.
private
  module Example where
    slope : Symbol 7
    slope = (false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ true ∷ []) , true

    ones : Symbol 7
    ones = replicate 7 false , true

    weights : _≡_ {A = ℕ × ℕ} (distance (encode 3 (zero-symbol 7)) slope , distance (encode 3 (zero-symbol 7)) ones) (192 , 384)
    weights = refl

    from-formula : weight-of 7 3 slope ≡ 192
    from-formula = refl
