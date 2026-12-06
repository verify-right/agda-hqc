{-# OPTIONS --safe --without-K #-}
-- Finite counterexamples to Propositions 3 and 5 of Annechini, Barenghi
-- and Pelosi, "On the Decoding Failure Rate of HQC", ePrint 2026/795,
-- at prime length p = 7 with weight-2 operands. Words are lists of 7 bits;
-- x·r is cyclic convolution over GF(2). All statements are exact counts
-- checked by evaluation.
--
-- Proposition 3 (ℓ = 2, ω_r = 2): for r uniform of weight 2 and two
-- distinct uniform rotations a₀ ≠ a₁, |supp(x^{a₀} r) ∩ supp(x^{a₁} r)|
-- is never 2 (`prop3-never-two`): a nonzero translation of the prime
-- cycle fixes no proper nonempty subset. The true law is 2/3, 1/3 on
-- {0, 1} (`prop3-zero`, `prop3-one`). Proposition 3's Fisher noncentral hypergeometric
-- law, with p₁ = 1/6 and p₀ = 1/3 (Proposition 2's even sum including the
-- i = 0 term; without it p₀ is 0/0), gives odds θ = 2/5 and probability
-- 4/25·(normalizer)⁻¹ = 2/177 > 0 to intersection 2. So Proposition 3 is
-- false as stated.
--
-- Proposition 5: X = x·r and Y = x′·r′ independent, all four factors
-- uniform of weight 2. Then (`prop5-same`, `prop5-zero`)
--   Pr[X = Y | wt X = wt Y = 4] = 1/21 (Proposition 5 implies 1/35),
--   Pr[X ⊕ Y = 0] = 5/189 (Proposition 5 gives 17/945).
-- The hypergeometric intersection step needs one operand uniform given
-- its weight; cyclic products are not.
module HQC.Eprint795Counterexamples where

open import Data.Bool.Base using (Bool; true; false; _xor_; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
open import Data.List.Base using (List; []; _∷_; map; concatMap; zipWith; replicate; foldr; upTo; length; filter)
open import Data.Bool.ListAction using (and)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (does)
open import Data.Nat.Properties using (_≟_)

Word = List Bool

-- All 7-bit words, and those of weight 2.
words : ℕ → List Word
words zero = [] ∷ []
words (suc k) = concatMap (λ w → (false ∷ w) ∷ (true ∷ w) ∷ []) (words k)

weight : Word → ℕ
weight = foldr (λ b n → if b then suc n else n) 0

weight-two : List Word
weight-two = filter (λ w → weight w ≟ 2) (words 7)

rotate : Word → Word
rotate [] = []
rotate (b ∷ w) = w Data.List.Base.++ (b ∷ [])
  where import Data.List.Base

rotations : ℕ → Word → Word
rotations zero w = w
rotations (suc k) w = rotations k (rotate w)

_⊕_ : Word → Word → Word
_⊕_ = zipWith _xor_

_∩_ : Word → Word → Word
_∩_ = zipWith _∧_

-- x·r = ⊕_{j ∈ supp x} rot_j r.
mul : Word → Word → Word
mul x r = go 0 x
  where
  go : ℕ → Word → Word
  go j [] = replicate 7 false
  go j (b ∷ x) = if b then rotations j r ⊕ go (suc j) x else go (suc j) x

same : Word → Word → Bool
same u v = and (zipWith (λ a b → if a then b else (if b then false else true)) u v)

count : ∀ {A : Set} → (A → Bool) → List A → ℕ
count p = foldr (λ a n → if p a then suc n else n) 0

sum : ∀ {A : Set} → (A → ℕ) → List A → ℕ
sum f = foldr (λ a n → f a + n) 0

-- Proposition 3: triples (r, a₀, a₁), a₀ ≠ a₁; 21·42 = 882 of them.
-- Number with intersection size k.
prop3 : ℕ → ℕ
prop3 k = sum (λ r → sum (λ a₀ → sum (λ a₁ →
  if does (a₀ ≟ a₁) then 0 else (if does (weight (rotations a₀ r ∩ rotations a₁ r) ≟ k) then 1 else 0))
  (upTo 7)) (upTo 7)) weight-two

prop3-never-two : prop3 2 ≡ 0
prop3-never-two = refl

prop3-zero : prop3 0 ≡ 588
prop3-zero = refl

prop3-one : prop3 1 ≡ 294
prop3-one = refl

-- Proposition 5: c X = #{(x, r) of weight 2 : x·r = X}, out of 441.
c : Word → ℕ
c X = sum (λ x → count (λ r → same (mul x r) X) weight-two) weight-two

-- Σ_{wt X = 4} c(X)² and Σ_{wt X = 4} c(X).
sq4 tot4 sq : ℕ
sq4 = sum (λ X → if does (weight X ≟ 4) then c X * c X else 0) (words 7)
tot4 = sum (λ X → if does (weight X ≟ 4) then c X else 0) (words 7)
sq = sum (λ X → c X * c X) (words 7)

-- Pr[X = Y | wt = 4] = sq4 / tot4² = 1/21, not 1/35.
prop5-same : 21 * sq4 ≡ tot4 * tot4
prop5-same = refl

-- Pr[X ⊕ Y = 0] = sq / 441² = 5/189, not 17/945.
prop5-zero : 189 * sq ≡ 5 * (441 * 441)
prop5-zero = refl

-- Proposition 3's Fisher weights C(y,u)·C(p−y,ω_r−u)·θ^u for y = 2,
-- θ = 2/5, scaled by 25: (250, 100, 4), so ρ(2, 2) = 4/354 = 2/177 > 0,
-- while the true count `prop3 2` is 0.
fisher-scaled : ℕ → ℕ
fisher-scaled 0 = 1 * 10 * 25
fisher-scaled 1 = 2 * 5 * (2 * 5)
fisher-scaled 2 = 1 * 1 * (2 * 2)
fisher-scaled _ = 0

fisher-total : fisher-scaled 0 + fisher-scaled 1 + fisher-scaled 2 ≡ 354
fisher-total = refl

fisher-two : fisher-scaled 2 ≡ 4
fisher-two = refl
