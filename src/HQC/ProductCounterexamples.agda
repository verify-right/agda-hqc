{-# OPTIONS --safe --without-K #-}
-- Exact laws of sparse cyclic products against the model of ePrint
-- 2026/795 (HQC.FisherChain), for x, r₁, r₂, y independent and uniform
-- among weight-2 words of length p.
--
-- p = 5. Exactly, |x·r₁| is 2 or 4, each with probability 1/2: weight 0 is
-- impossible (also `HQC.WeightTwoPrime.prime-product-weight`). The chain of
-- Propositions 1–4 gives {0: 1/46, 2: 9/23, 4: 27/46}. After one rotation
-- |t| = 2 surely, so the model's mass at 0 is ρ(2, 2) = 1/46: Proposition 3
-- gives positive probability to the overlap u = 2, which never occurs.
--
-- p = 7. Exactly, |x·r₁| is 2 with probability 1/3 and 4 with probability
-- 2/3, but the law is not uniform given the weight: only 21 of the 35
-- weight-4 words occur, each 14 times out of 441. Proposition 5 needs one
-- summand uniform given its weight. Fed the exact weight law, it gives
-- Pr(|x·r₁ + r₂·y| = 0) = 17/945, while the exact value is 25/945 = 5/189.
--
-- Counts are over all ordered tuples of weight-2 words and are checked by
-- evaluation.
module HQC.ProductCounterexamples where

open import Data.Bool.Base using (Bool; true; false; _xor_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.Nat.Properties using (_≟_)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using (List; []; _∷_; filter; map; concatMap; upTo)
open import Data.Vec.Base as V using (Vec; tabulate)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Binary using (Word; _⊞_)
open import Probability.FixedWeight using (weight; vectors; count; count-map; count-cong; count-++)
open import HQC.FisherChain using (module Model; module Sum)
import HQC.WeightTwoProducts as WeightTwo

-- All weight-2 words of length n.
weightTwo : ∀ n → List (Word n)
weightTwo n = filter (λ v → weight v ≟ 2) (vectors n)

-- x·r for all ordered pairs of weight-2 words.
products : ∀ predN → List (Word (suc predN))
products predN = concatMap (λ x → map (x P.·_) (weightTwo _)) (weightTwo _)
  where module P = WeightTwo predN

-- Counts of weights 0, …, n in a list of words.
weights : ∀ {n} → List (Word n) → List ℕ
weights {n} ws = map (λ z → count (λ v → weight v ≡ᵇ z) ws) (upTo (suc n))

-- The number of words in the list equal to v.
copies : ∀ {n} → Word n → List (Word n) → ℕ
copies v = count (λ w → weight (w ⊞ v) ≡ᵇ 0)

-- a + b for all ordered pairs from two lists.
sums : ∀ {n} → List (Word n) → List (Word n) → List (Word n)
sums as bs = concatMap (λ a → map (a ⊞_) bs) as

------------------------------------------------------------------------
-- p = 5

-- 100 pairs: weight 2 fifty times, weight 4 fifty times, never 0.
exact-5 : weights (products 4) ≡ 0 ∷ 0 ∷ 50 ∷ 0 ∷ 50 ∷ 0 ∷ []
exact-5 = refl

module Five = Model 5 2

-- The model of Propositions 1–4 for ω = ω_r = 2.
model-5 : Five.chain 2 ≡ + 1 / 46 ∷ 0ℚ ∷ + 9 / 23 ∷ 0ℚ ∷ + 27 / 46 ∷ 0ℚ ∷ []
model-5 = refl

-- The model's mass at 0 is Proposition 3's ρ(2, 2) after one rotation.
overlap-5 : Five.ρ 1 2 2 ≡ + 1 / 46
overlap-5 = refl

-- The printed Proposition 2 has denominator 0 at the second rotation.
literal-5 : Five.literal-D₀ 1 ≡ 0
literal-5 = refl

------------------------------------------------------------------------
-- p = 7

-- 441 pairs: weight 2 in 147, weight 4 in 294.
exact-7 : weights (products 6) ≡ 0 ∷ 0 ∷ 147 ∷ 0 ∷ 294 ∷ 0 ∷ 0 ∷ 0 ∷ []
exact-7 = refl

private
  word : ∀ {n} → Vec Bool n → Word n
  word v i = V.lookup v i

-- Two words of weight 4 with different probabilities: X⁰+X¹+X²+X³ = (1 + X)(1 + X²)
-- occurs 14 times, X⁰+X¹+X²+X⁴ never.
not-exchangeable : copies (word (true V.∷ true V.∷ true V.∷ true V.∷ false V.∷ false V.∷ false V.∷ V.[])) (products 6) ≡ 14
                 × copies (word (true V.∷ true V.∷ true V.∷ false V.∷ true V.∷ false V.∷ false V.∷ V.[])) (products 6) ≡ 0
not-exchangeable = refl , refl

-- Weights of x·r₁ + r₂·y over all 441² = 194481 tuples.
private
  -- The same count on Vec, where the two lists are function arguments and
  -- evaluation shares them instead of recomputing each product per pair.
  vweight : ∀ {k} → Vec Bool k → ℕ
  vweight V.[] = 0
  vweight (b V.∷ v) = (if b then 1 else 0) + vweight v

  vsums : ∀ {k} → List (Vec Bool k) → List (Vec Bool k) → List (Vec Bool k)
  vsums L M = concatMap (λ a → map (V.zipWith _xor_ a) M) L

  vweight-tabulate : ∀ {k} (a b : Word k) → vweight (V.zipWith _xor_ (tabulate a) (tabulate b)) ≡ weight (a ⊞ b)
  vweight-tabulate {zero} a b = refl
  vweight-tabulate {suc k} a b = cong (λ w → (if a F.zero xor b F.zero then 1 else 0) + w)
    (vweight-tabulate (λ i → a (F.suc i)) (λ i → b (F.suc i)))

  bridge : ∀ {k} (as bs : List (Word k)) z →
    count (λ v → weight v ≡ᵇ z) (sums as bs) ≡ count (λ v → vweight v ≡ᵇ z) (vsums (map tabulate as) (map tabulate bs))
  bridge [] bs z = refl
  bridge (a ∷ as) bs z = trans (count-++ _ (map (a ⊞_) bs) (sums as bs))
    (trans (cong₂ _+_
      (trans (count-map _ (a ⊞_) bs) (sym (trans (count-map _ (V.zipWith _xor_ (tabulate a)) (map tabulate bs))
        (trans (count-map _ tabulate bs) (count-cong (λ b → cong (_≡ᵇ z) (vweight-tabulate a b)) bs)))))
      (bridge as bs z))
      (sym (count-++ _ (map (V.zipWith _xor_ (tabulate a)) (map tabulate bs)) _)))

-- Each count is one evaluation of the Vec form. The four counts add up to
-- 194481 = 441², so odd weights do not occur.
exact-sum-7-0 : count (λ v → weight v ≡ᵇ 0) (sums (products 6) (products 6)) ≡ 5145
exact-sum-7-0 = trans (bridge (products 6) (products 6) 0) refl

exact-sum-7-2 : count (λ v → weight v ≡ᵇ 2) (sums (products 6) (products 6)) ≡ 59682
exact-sum-7-2 = trans (bridge (products 6) (products 6) 2) refl

exact-sum-7-4 : count (λ v → weight v ≡ᵇ 4) (sums (products 6) (products 6)) ≡ 109074
exact-sum-7-4 = trans (bridge (products 6) (products 6) 4) refl

exact-sum-7-6 : count (λ v → weight v ≡ᵇ 6) (sums (products 6) (products 6)) ≡ 20580
exact-sum-7-6 = trans (bridge (products 6) (products 6) 6) refl

module Seven = Sum 7

-- The exact weight law of x·r₁ at p = 7: {2: 1/3, 4: 2/3}.
law-7 : List ℚ
law-7 = 0ℚ ∷ 0ℚ ∷ + 1 / 3 ∷ 0ℚ ∷ + 2 / 3 ∷ 0ℚ ∷ 0ℚ ∷ 0ℚ ∷ []

-- Proposition 5 applied to it.
proposition-5-7 : Seven.xorLaw law-7 law-7 ≡ + 17 / 945 ∷ 0ℚ ∷ + 314 / 945 ∷ 0ℚ ∷ + 506 / 945 ∷ 0ℚ ∷ + 4 / 35 ∷ 0ℚ ∷ []
proposition-5-7 = refl

-- The exact probability of weight 0 is 5145/194481 = 5/189 = 25/945.
exact-zero-7 : + 5145 / 194481 ≡ + 5 / 189
exact-zero-7 = refl
