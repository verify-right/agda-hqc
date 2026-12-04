{-# OPTIONS --safe --without-K #-}
-- Small exact counterexamples to Propositions 2, 3 and 6 of Bitzer,
-- Deneuville, Munisamy, Purtipli, Ritterhoff and Wachter-Zeh, "HQC Beyond
-- the Standard: Ciphertext Compression and Refined DFR Analysis", ePrint
-- 2025/2259 (EUROCRYPT 2026), https://eprint.iacr.org/2025/2259.
--
-- Decoders follow the paper's §2: deterministic, translation invariant,
-- dec(c + e) = c + dec(e). Such a decoder is fixed by its fundamental
-- domain F = {e : dec(e) = 0}, a transversal of the code (`transversal`);
-- it is a nearest-codeword decoder when every f ∈ F is a minimum-weight
-- element of its coset (`nearest`). Both properties are checked by
-- evaluation over all words. The codes are duplicated first-order
-- Reed–Muller codes, the inner codes of HQC, at small length.
--
-- These examples refute the propositions as stated, for all decoders and
-- quantizers they quantify over. They say nothing about the numerical DFR
-- values of the paper's parameter sets.
module HQC.CompressionCounterexamples where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤ᵇ_; _<ᵇ_; _≡ᵇ_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.List.Base using (List; []; _∷_; map; filterᵇ; upTo; replicate; _++_)
open import Data.Bool.ListAction using (all; any)
open import Data.Vec.Base as V using (Vec)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Binary using (Word; _⊞_)
open import Probability.FixedWeight using (weight; vectors; count; total; odd; upto)
import HQC.Model2

------------------------------------------------------------------------
-- Words, codes and fundamental domains

word : ∀ {n} → Vec Bool n → Word n
word v i = V.lookup v i

same : ∀ {n} → Word n → Word n → Bool
same u v = weight (u ⊞ v) ≡ᵇ 0

member : ∀ {n} → Word n → List (Word n) → Bool
member v = any (same v)

-- Every word is c + f for exactly one c ∈ C and f ∈ F.
transversal : ∀ {n} → List (Word n) → List (Word n) → Bool
transversal {n} C F = all (λ v → count (λ c → member (v ⊞ c) F) C ≡ᵇ 1) (vectors n)

-- Every f ∈ F has minimum weight in its coset f + C.
nearest : ∀ {n} → List (Word n) → List (Word n) → Bool
nearest C F = all (λ f → all (λ c → weight f ≤ᵇ weight (f ⊞ c)) C) F

-- a/b for b > 0 given as suc b′.
ratio : ℕ → ℕ → ℚ
ratio a zero = 0ℚ
ratio a (suc b) = (+ a) / suc b

------------------------------------------------------------------------
-- Proposition 3: the half-tie bound
--
-- e uniform of weight w, ê uniform on F_Q, independent. The proposition
-- claims Pr[e + ê ∉ F] ≤ Σ_{c ≠ 0} (Pr E_c + ½ Pr T_c) with
-- E_c : d(c, e + ê) < |e + ê| and T_c : d(c, e + ê) = |e + ê|.
-- Take w = 0, the code RM(1,1) with each bit duplicated, and the
-- even-weight quantizer. Then e + ê = ê, and for ê = 1000 the only event is
-- the tie with c = 1100; the decoder breaks it towards c.

module Proposition3 where
  o = false
  l = true

  -- RM(1,1) duplicated: {0000, 1100, 0011, 1111}.
  code : List (Word 4)
  code = word (o V.∷ o V.∷ o V.∷ o V.∷ V.[]) ∷ word (l V.∷ l V.∷ o V.∷ o V.∷ V.[])
       ∷ word (o V.∷ o V.∷ l V.∷ l V.∷ V.[]) ∷ word (l V.∷ l V.∷ l V.∷ l V.∷ V.[]) ∷ []

  -- Coset leaders {0000, 0100, 0001, 0101}.
  domain : List (Word 4)
  domain = word (o V.∷ o V.∷ o V.∷ o V.∷ V.[]) ∷ word (o V.∷ l V.∷ o V.∷ o V.∷ V.[])
         ∷ word (o V.∷ o V.∷ o V.∷ l V.∷ V.[]) ∷ word (o V.∷ l V.∷ o V.∷ l V.∷ V.[]) ∷ []

  -- The even-weight code with leaders {0000, 1000}.
  quantizer : List (Word 4)
  quantizer = filterᵇ (λ v → not (odd (weight v))) (vectors 4)

  quantizer-domain : List (Word 4)
  quantizer-domain = word (o V.∷ o V.∷ o V.∷ o V.∷ V.[]) ∷ word (l V.∷ o V.∷ o V.∷ o V.∷ V.[]) ∷ []

  -- Both decoders are translation-invariant nearest-codeword decoders.
  decoders : (transversal code domain ∧ nearest code domain)
           ∧ (transversal quantizer quantizer-domain ∧ nearest quantizer quantizer-domain) ≡ true
  decoders = refl

  nonzero : List (Word 4)
  nonzero = filterᵇ (λ c → not (weight c ≡ᵇ 0)) code

  -- e = 0, ê uniform on the two leaders: e + ê is decoded wrongly half the time.
  failure : ratio (count (λ q → not (member q domain)) quantizer-domain) 2 ≡ + 1 / 2
  failure = refl

  strict tie : Word 4 → Word 4 → Bool
  strict c z = weight (z ⊞ c) <ᵇ weight z
  tie c z = weight (z ⊞ c) ≡ᵇ weight z

  -- The right-hand side of Proposition 3 is 1/4.
  bound : ratio (total (λ c → 2 * count (strict c) quantizer-domain + count (tie c) quantizer-domain) nonzero) 4 ≡ + 1 / 4
  bound = refl

------------------------------------------------------------------------
-- Proposition 2: independent lower and upper bounds
--
-- With Γ^lb(w) ≤ #{correctable inner errors of weight w} and
-- Γ^ub(w) ≥ #{uncorrectable ones}, the proposition claims that
--   Γ^lb_C(w) = Σ_{t ≤ t_RS} C(n_RS, t) Σ_{w₁+…+w_{n_RS} = w} Π_{i ≤ t} Γ^ub(wᵢ) Π_{i > t} Γ^lb(wᵢ)
-- is a lower bound on |F_C ∩ S_w|. Its proof (Appendix A) takes Γ^lb and
-- Γ^ub to be complementary counts of one set A ⊆ F_RM; with those counts
-- the sum is the number of weight-w words with at most t_RS blocks outside
-- A (`complementary`). With independent bounds it can exceed the shell
-- size (`independent`).

module Proposition2 where
  o = false
  l = true

  -- Σ over compositions w₁ + … + w_k = w of Π fᵢ(wᵢ).
  compositions : List (ℕ → ℕ) → ℕ → ℕ
  compositions [] w = if w ≡ᵇ 0 then 1 else 0
  compositions (f ∷ fs) w = upto (λ v → f v * compositions fs (w ∸ v)) w

  -- Equation (7) with n_RS blocks and radius t_RS.
  bound : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
  bound blocks radius lb ub w = upto (λ t → (blocks C t) * compositions (replicate t ub ++ replicate (blocks ∸ t) lb) w) radius

  -- Inner code RM(1,0) with each bit duplicated: {00, 11}, leaders {00, 10}.
  code domain : List (Word 2)
  code = word (o V.∷ o V.∷ V.[]) ∷ word (l V.∷ l V.∷ V.[]) ∷ []
  domain = word (o V.∷ o V.∷ V.[]) ∷ word (l V.∷ o V.∷ V.[]) ∷ []

  inner : transversal code domain ∧ nearest code domain ≡ true
  inner = refl

  correctable uncorrectable : ℕ → ℕ
  correctable w = count (λ v → (weight v ≡ᵇ w) ∧ member v domain) (vectors 2)
  uncorrectable w = count (λ v → (weight v ≡ᵇ w) ∧ not (member v domain)) (vectors 2)

  -- Words (v₁, v₂, v₃) of length 6 and weight w with at most one block
  -- outside the domain; these are decoded correctly by any outer code
  -- correcting one symbol error.
  fails : Word 2 → ℕ
  fails v = if member v domain then 0 else 1

  guaranteed : ℕ → ℕ
  guaranteed w = total (λ v₁ → total (λ v₂ → count (λ v₃ →
    (weight v₁ + weight v₂ + weight v₃ ≡ᵇ w) ∧ (fails v₁ + fails v₂ + fails v₃ ≤ᵇ 1)) (vectors 2)) (vectors 2)) (vectors 2)

  -- With complementary counts, Equation (7) counts these words exactly.
  complementary : map (bound 3 1 correctable uncorrectable) (upTo 7) ≡ map guaranteed (upTo 7)
  complementary = refl

  -- Γ^lb = exact correctable counts and Γ^ub(w) = C(2, w) satisfy the
  -- hypotheses, yet at w = 0 Equation (7) gives 4 > 1 = |S₀| and
  -- Equation (8) bounds the failure probability by 1 − 4 = −3.
  independent : _≡_ {A = ℕ × ℕ} (bound 3 1 correctable (λ w → 2 C w) 0 , 6 C 0) (4 , 1)
  independent = refl

------------------------------------------------------------------------
-- Proposition 6: the largest quantization weight is not the worst
--
-- Under Model 2 with radial quantization noise ê of weight at most w_max,
-- independent of the error, the proposition bounds the DFR by the failure
-- probability for ê uniform of weight exactly w_max. Its proof argues that
-- the failure probability given |ê| = ŵ is largest at ŵ = w_max. Take
-- Model 2 with n = 3, ω = ω_r = 1 (no truncation), the code RM(1,0) with
-- each bit tripled, {000, 111}, with majority decoding, and the same code
-- as quantizer. With w_max = 2 no quantization is rejected, ê is uniform on
-- {000, 100, 010, 001}, radial, and independent of the error.

module Proposition6 where
  o = false
  l = true
  module M = HQC.Model2 3 1 1

  code domain : List (Word 3)
  code = word (o V.∷ o V.∷ o V.∷ V.[]) ∷ word (l V.∷ l V.∷ l V.∷ V.[]) ∷ []
  domain = filterᵇ (λ v → weight v ≤ᵇ 1) (vectors 3)

  decoder : transversal code domain ∧ nearest code domain ≡ true
  decoder = refl

  -- Pr[e + q ∉ F] for q uniform in a list of words.
  risk : List (Word 3) → ℚ
  risk qs = ratio (total (λ e → total (λ q → if member (e ⊞ q) domain then 0 else M.error-mass e) qs) (vectors 3))
                  (M.total-mass * count (λ _ → true) qs)

  shell : ℕ → List (Word 3)
  shell j = filterᵇ (λ v → weight v ≡ᵇ j) (vectors 3)

  -- Failure probability for ê uniform of weight 0, 1, 2, 3.
  shell-risks : map (λ j → risk (shell j)) (upTo 4) ≡ + 2 / 9 ∷ + 20 / 27 ∷ + 7 / 27 ∷ + 7 / 9 ∷ []
  shell-risks = refl

  -- The actual DFR, ê uniform on the quantizer's domain, is 11/18. The
  -- proposition's bound with Γ^lb_w = |F ∩ S_w| (Proposition 2 with A = F)
  -- is Σ_w (1 − Γ^lb_w / C(3,w))·Pr[|e + ê′| = w] = Pr[e + ê′ ∉ F] for ê′
  -- uniform of weight 2, since F is a union of shells: 7/27 < 11/18.
  -- The maximum over the admitted weights 0, 1 is 20/27 ≥ 11/18.
  actual : risk domain ≡ + 11 / 18
  actual = refl
