{-# OPTIONS --safe --without-K #-}
-- HQC key generation (`hqc_pke_keygen`, reference v5.1.0 `hqc.c`) samples
-- y and then x, each of weight ω, with `vect_sample_fixed_weight1` from one
-- SHAKE256 stream. Each step reads a 24-bit candidate c, keeps it when
-- c < T = k·n, reduces it with `barrett_reduce`, and skips values already
-- in the support (`vector.c`).
--
-- Model (ideal randomness): the candidates are independent and uniform on
-- [0, 2²⁴); the stream is cut after F candidates. Results:
--
-- * `fibred`: each position has exactly k accepted candidates, so the
--   general results of `Probability.RejectionSampling` apply;
-- * `res-barrett`: the value used is the reference `barrett_reduce`;
-- * `law` (from `Probability.RejectionLaw.average`): conditional on
--   success, (y, x) is uniform on pairs of weight-ω words, so y and x are
--   independent and uniform on the slice. This is the key law assumed by
--   the failure analyses;
-- * `key-transfer`: for g ≥ 0, E_sampler[g] ≤ E_uniform[g] (exhaustion
--   counted as 0), so upper bounds proved for uniform keys hold for the
--   sampler;
-- * `hqc1/3/5-fuel`: with 18, 26, 31 candidates per position, the stream
--   runs out with probability at most 2⁻¹²⁸, 2⁻¹⁹², 2⁻²⁵⁶.
module HQC.KeygenSampler where

open import Data.Bool.Base using (Bool; true; false; _∧_) renaming (T to Holds)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; _%_; NonZero; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m%n<n; [m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-injective; toℕ<n; toℕ-fromℕ<)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Product.Base using (_×_; _,_)
open import Probability.FixedWeight using (Vector; weight; weight-cong)
open import Probability.RejectionSampling using (module Sampler; module Counts; ind; empty)
open import Probability.RejectionBounds using (module Worst; module Compare)
import Probability.RejectionLaw as RL
import Probability.WordSums as W
open import Data.Maybe.Base using (Maybe)
open import Data.Vec.Base using (Vec)
import HQC.Barrett as Barrett
open import HQC.KeygenRejection using (Threshold)

-- Counts over the naturals below L.
cnt : ℕ → (ℕ → Bool) → ℕ
cnt zero g = 0
cnt (suc L) g = ind (g 0) + cnt L (λ c → g (suc c))

weight-toℕ : ∀ L (p : ℕ → Bool) → weight {L} (λ d → p (toℕ d)) ≡ cnt L p
weight-toℕ zero p = refl
weight-toℕ (suc L) p = cong (ind (p 0) +_) (weight-toℕ L (λ c → p (suc c)))

cnt-split : ∀ a b g → cnt (a + b) g ≡ cnt a g + cnt b (λ c → g (a + c))
cnt-split zero b g = refl
cnt-split (suc a) b g = trans (cong (ind (g 0) +_) (cnt-split a b (λ c → g (suc c)))) (sym (NP.+-assoc (ind (g 0)) _ _))

cnt-cong : ∀ L {g h : ℕ → Bool} → (∀ c → c < L → g c ≡ h c) → cnt L g ≡ cnt L h
cnt-cong zero eq = refl
cnt-cong (suc L) eq = cong₂ _+_ (cong ind (eq 0 (s≤s z≤n))) (cnt-cong L (λ c c<L → eq (suc c) (s≤s c<L)))

cnt-none : ∀ L (g : ℕ → Bool) → (∀ c → g c ≡ false) → cnt L g ≡ 0
cnt-none zero g z = refl
cnt-none (suc L) g z rewrite z 0 = cnt-none L (λ c → g (suc c)) (λ c → z (suc c))

private
  beyond : ∀ T c → ((T + c) <ᵇ T) ≡ false
  beyond zero c = refl
  beyond (suc T) c = beyond T c

  below : ∀ {c T} → c < T → (c <ᵇ T) ≡ true
  below {c} {T} c<T = from-T (NP.<⇒<ᵇ c<T)
    where
    from-T : ∀ {b} → Holds b → b ≡ true
    from-T {true} _ = refl

module Candidates (n k T R : ℕ) .{{nz : NonZero n}} (exact : T ≡ k * n) where

  N = T + R

  -- c mod n as a position.
  val : ℕ → Fin n
  val c = fromℕ< (m%n<n c n)

  val-period : ∀ c → val (n + c) ≡ val c
  val-period c = toℕ-injective (trans (toℕ-fromℕ< _) (trans (cong (_% n) (trans (NP.+-comm n c) (cong (c +_) (sym (NP.*-identityˡ n)))))
                                   (trans ([m+kn]%n≡m%n c 1 n) (sym (toℕ-fromℕ< _)))))

  val-toℕ : ∀ (y : Fin n) → val (toℕ y) ≡ y
  val-toℕ y = toℕ-injective (trans (toℕ-fromℕ< _) (m<n⇒m%n≡m (toℕ<n y)))

  acc : Fin N → Bool
  acc d = toℕ d <ᵇ T

  res : Fin N → Fin n
  res d = val (toℕ d)

  period : ∀ j (P : Vector n) → cnt (j * n) (λ c → P (val c)) ≡ j * weight P
  period zero P = refl
  period (suc j) P = trans (cnt-split n (j * n) _) (cong₂ _+_ base
                       (trans (cnt-cong (j * n) (λ c _ → cong P (val-period c))) (period j P)))
    where
    base : cnt n (λ c → P (val c)) ≡ weight P
    base = trans (sym (weight-toℕ n (λ c → P (val c)))) (weight-cong (λ y → cong P (val-toℕ y)))

  fibred : Sampler.Fibred acc res k
  fibred P = begin
    weight (λ d → acc d ∧ P (res d))                        ≡⟨ weight-toℕ N (λ c → (c <ᵇ T) ∧ P (val c)) ⟩
    cnt (T + R) (λ c → (c <ᵇ T) ∧ P (val c))                ≡⟨ cnt-split T R _ ⟩
    cnt T (λ c → (c <ᵇ T) ∧ P (val c)) + cnt R (λ c → ((T + c) <ᵇ T) ∧ P (val (T + c)))
      ≡⟨ cong₂ _+_ (cnt-cong T (λ c c<T → cong (_∧ P (val c)) (below c<T)))
                   (cnt-none R _ (λ c → cong (_∧ P (val (T + c))) (beyond T c))) ⟩
    cnt T (λ c → P (val c)) + 0                             ≡⟨ NP.+-identityʳ _ ⟩
    cnt T (λ c → P (val c))                                 ≡⟨ cong (λ t → cnt t (λ c → P (val c))) exact ⟩
    cnt (k * n) (λ c → P (val c))                           ≡⟨ period k P ⟩
    k * weight P                                            ∎
    where open Relation.Binary.PropositionalEquality.≡-Reasoning
          import Relation.Binary.PropositionalEquality

  -- The reference computes the position with Barrett reduction.
  module Reference (μ : ℕ) (low : μ * n ≤ 2 ^ 32) (high : 2 ^ 32 < suc μ * n) (small : N ≤ 2 ^ 32) where
    res-barrett : ∀ d → toℕ (res d) ≡ Barrett.barrett (2 ^ 32) n μ low high (toℕ d)
    res-barrett d = trans (toℕ-fromℕ< _) (sym (Barrett.barrett-correct (2 ^ 32) n μ low high (toℕ d) (NP.<-≤-trans (toℕ<n d) small)))

  open Sampler acc res public hiding (outcomes; exhausted; good; bad)
  module L = RL.Law acc res {k = k} fibred

  -- y then x, each of weight ω.
  keygen : ∀ F → ℕ → Vec (Fin N) F → Maybe (List (Vector n))
  keygen F ω = run F empty ω (ω ∷ [])

  law : ∀ F ω g → L.Extensional₂ g →
    ΣV F (λ ws → L.value g (keygen F ω ws)) ≡
      Counts.outcomes N n k F 0 ω (ω ∷ []) * W.sum (λ y → W.sum (λ x → ind (L.ok ω ω y x) * g y x))
  law F ω g ext = L.average F ω ω g ext

  -- Discharge of the uniform-key assumption for nonnegative key functionals
  -- (for example the decryption-failure probability of the keys): the
  -- expectation over the reference sampler, counting exhaustion as 0, is at
  -- most the expectation over independent uniform y, x of weight ω.
  key-transfer : ∀ F ω g → L.Extensional₂ g →
    L.pairs ω ω * ΣV F (λ ws → L.value g (keygen F ω ws))
      ≤ N ^ F * W.sum (λ y → W.sum (λ x → ind (L.ok ω ω y x) * g y x))
  key-transfer F ω g ext = L.transfer F ω ω g ext

------------------------------------------------------------------------
-- Parameter sets.

module Level (n k T μ ω : ℕ) .{{nz : NonZero n}} (thr : Threshold k n T) (con : Barrett.Constants n μ) (T≤ : T ≤ 2 ^ 24) where
  open Candidates n k T (2 ^ 24 ∸ T) (Threshold.exact thr) public

  size : N ≡ 2 ^ 24
  size = NP.m+[n∸m]≡n T≤

  module Ref = Reference μ (Barrett.Constants.low con) (Barrett.Constants.high con)
                 (subst (_≤ 2 ^ 32) (sym size) (toWitness {a? = 2 ^ 24 NP.≤? 2 ^ 32} _))

  private
    instance
      nzN : NonZero N
      nzN = Data.Nat.Base.>-nonZero (subst (0 <_) (sym size) (NP.m^n>0 2 24))

    fits : k * n ≤ N
    fits = subst (_≤ N) (Threshold.exact thr) (NP.m≤m+n T _)

  open Compare N n k fits using (exhausted≤worst)
  open Counts N n k using (exhausted; good; bad)

  -- Worst skip count: ω − 1 positions already present.
  ρ = bad (ω ∸ 1)
  open Worst N ρ (NP.m∸n≤m N (good (ω ∸ 1))) using (worst; certify)

  -- Both supports with f candidates per position: if c·2ω·ρ^f ≤ N^f, the
  -- stream runs out with probability at most 1/c.
  fuel : ∀ c f → c * (ω + (ω + 0)) * ρ ^ f ≤ N ^ f →
    c * exhausted ((ω + (ω + 0)) * f) 0 ω (ω ∷ []) ≤ N ^ ((ω + (ω + 0)) * f)
  fuel c f check = NP.≤-trans (NP.*-monoʳ-≤ c (exhausted≤worst ω ((ω + (ω + 0)) * f) 0 ω (ω ∷ []) NP.≤-refl (NP.≤-refl ∷ [])))
                              (certify c (ω + (ω + 0)) f {{nzN}} check)

import HQC.KeygenRejection as KR

module HQC1 = Level 17669 949 16767881 243079 67 KR.hqc1 Barrett.hqc1 (toWitness {a? = 16767881 NP.≤? 2 ^ 24} _)
module HQC3 = Level 35851 467 16742417 119800 101 KR.hqc3 Barrett.hqc3 (toWitness {a? = 16742417 NP.≤? 2 ^ 24} _)
module HQC5 = Level 57637 291 16772367 74517 132 KR.hqc5 Barrett.hqc5 (toWitness {a? = 16772367 NP.≤? 2 ^ 24} _)

-- Skip counts ρ: 71969, 81499, 42970 of 2²⁴ (≈ 2^-7.86, 2^-7.69, 2^-8.61).
skips : HQC1.ρ ≡ 71969 × HQC3.ρ ≡ 81499 × HQC5.ρ ≡ 42970
skips = refl , refl , refl

-- Targets 2⁻¹²⁸, 2⁻¹⁹², 2⁻²⁵⁶ (security levels 1, 3, 5): 18, 26, 31
-- candidates per position, i.e. 2412, 5252, 8184 candidates (7236, 15756,
-- 24552 bytes of SHAKE256 output) for y and x together. Key generation is
-- the only rejection loop: decapsulation reruns it on the same seed, so it
-- exhausts exactly when key generation does, and the encryption sampler
-- reads a fixed number of words.
hqc1-fuel = HQC1.fuel (2 ^ 128) 18 (toWitness {a? = 2 ^ 128 * (67 + (67 + 0)) * HQC1.ρ ^ 18 NP.≤? HQC1.N ^ 18} _)
hqc3-fuel = HQC3.fuel (2 ^ 192) 26 (toWitness {a? = 2 ^ 192 * (101 + (101 + 0)) * HQC3.ρ ^ 26 NP.≤? HQC3.N ^ 26} _)
hqc5-fuel = HQC5.fuel (2 ^ 256) 31 (toWitness {a? = 2 ^ 256 * (132 + (132 + 0)) * HQC5.ρ ^ 31 NP.≤? HQC5.N ^ 31} _)
