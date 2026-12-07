{-# OPTIONS --safe --without-K #-}
-- HQC decryption failure under the actual encryption sampler, bounded by
-- joint block failures of uniform fixed-weight noise.
--
-- Fix keys h, x, y. For a triple p = ((r₁, r₂), e) let
--   g(p) = #{m : decrypting the encryption of m with coins p fails}.
-- Decryption returns encode m ⊕ noise(p) (`PKE.Core.residual`), so g(p)
-- depends on p only through noise(p) (`decrypt-noise`), and g gives equal
-- values on pointwise equal triples (`failing-respects`, from `noise-cong` and
-- `Concatenated.decode-cong`). Hence `EncryptionSampler.function-transfer`
-- applies to g. Under uniform weight-w triples the message average is
-- `MessageFailure.decryption-failure`, whose hypothesis concerns the noise
-- only. Together (`sampler-failure`):
--   C(t + 1, k′) · (10⁵·C(n, w))³ · Σ_{seed triples} g(sample)
--     ≤ (a·N^w)³ · C(n_RS, k′) · 256^(k − k′) · Q
-- whenever Σ_{weight-w triples p} Π_{j ∈ S} #Fⱼ(noise p) ≤ Q for every set S
-- of k′ RS positions. Dividing by the numbers of seeds and messages:
--   C(t + 1, k′) · Pr_{sampler, m}[fail] ≤ (a/10⁵)³ · C(n_RS, k′) · max_S E_uniform[Π_{j ∈ S} F̄ⱼ].
-- Assumption: the message is uniform and independent of the coins.
module HQC.SamplerFailure where

open import HQC.Byte hiding (product)
open import HQC.Field using (Distinct)
import HQC.ReedSolomon as RS
import HQC.ReedMuller as RM
import HQC.SyndromeDecoder as S
import HQC.OuterGuarantees as OG
import HQC.MessageAveraging as MA
import HQC.MessageFailure as MF
import HQC.WorstCase as WC
import HQC.Radius as Radius
import HQC.EncryptionEvents as EE
open import HQC.PKE using (module Core)
open import HQC.Sampler using (word; Upper)
open import HQC.Failure using (mass; ofℕ-count; module FB)
open import HQC.EncryptionSampler using (Triple; shells; function-transfer; cube; Transfers; Seeds)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; lookup)
open import Data.List.Base as L using (length)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≗_; refl; cong; trans; sym)
open import Relation.Nullary.Decidable using (does)
import Probability.FactorialMoments NP.+-*-commutativeSemiring as FM
open import Probability.Counting using (E; indicator)
open import Probability.FixedWeight using (choose; total; total-cong)
open import Probability.Floyd using (agree-sound)
open import Probability.SamplerTransfer using (module FloydTriple; Σ; Respects; elements)
open import Probability.Finite using (vectors≡; sum; E-list)
import Probability.Finite as Fin′

private
  -- C·L ≤ Y·B from L ≤ Y·K, K = M and C·M ≤ B, over variables so that
  -- no concrete constant (such as word = 2³²) is ever unfolded.
  chain : ∀ C L Y K M B → L ≤ Y * K → K ≡ M → C * M ≤ B → C * L ≤ Y * B
  chain C L Y K M B t refl m = NP.≤-trans (NP.*-monoʳ-≤ C t)
    (NP.≤-trans (NP.≤-reflexive (trans (sym (NP.*-assoc C Y K)) (trans (cong (_* K) (NP.*-comm C Y)) (NP.*-assoc Y C K))))
      (NP.*-monoʳ-≤ Y m))

  ∧-split : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-split {true} {true} _ = refl , refl

module Family (d : ℕ) (toSymbol : Byte → RM.Symbol d) (fromSymbol : RM.Symbol d → Byte)
              (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
              (offset : Vec Bool d → Fin (Radius.size d 1)) (l k copies : ℕ) where
  open OG.Family d toSymbol fromSymbol section offset l k copies using (t; module WithCode)
  open S.Code t k using (n; roots)

  module Code (g : Vec Byte (t + t)) (root : ∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽)
              (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i P.≢ 0𝔽) where
    open WithCode g root ds nz using (module Codec)
    open Codec using (encode; decode; decode-cong; Received)
    open MA.Family.Code d toSymbol fromSymbol section offset l k copies g root ds nz using (_⊕ʳ_)
    module M = MF.Family.Code d toSymbol fromSymbol section offset l k copies g root ds nz

    -- Ring length N = w + r with w = suc w′; keep selects the codeword coordinates.
    module Keys (w′ r : ℕ) (keep : Codec.Index → Fin (suc (w′ + r))) (h x y : Fin (suc (w′ + r)) → Bool) where
      open Core (w′ + r) keep using (noise; unmask; encryptWord; publicPart; residual)
      open FloydTriple word (suc w′) r using (E3)

      private
        equal : Vec Byte k → Vec Byte k → Bool
        equal a b = does (VP.≡-dec _≟_ a b)
          where import Data.Vec.Properties as VP

      -- Messages that fail under the noise word e.
      G : Received → ℕ
      G e = sum (vectors≡ MA.bytes k) (λ m → indicator (not (equal (decode (encode m ⊕ʳ e)) m)))

      G-cong : ∀ {e e′} → e ≗ e′ → G e ≡ G e′
      G-cong eq = Fin′.sum-cong (vectors≡ MA.bytes k)
        (λ m → cong (λ c → indicator (not (equal c m))) (decode-cong _ _ (λ i → cong (encode m i xor_) (eq i))))
        where open import Data.Bool.Base using (_xor_)

      -- Messages whose actual decryption fails with coins p.
      failing : Triple (suc w′) r → ℕ
      failing ((r₁ , r₂) , e) = sum (vectors≡ MA.bytes k)
        (λ m → indicator (not (equal (decode (unmask y (encryptWord h (publicPart h x y) (encode m) r₁ r₂ e))) m)))

      noise-of : Triple (suc w′) r → Received
      noise-of ((r₁ , r₂) , e) = noise x y r₁ r₂ e

      decrypt-noise : ∀ p → failing p ≡ G (noise-of p)
      decrypt-noise ((r₁ , r₂) , e) = Fin′.sum-cong (vectors≡ MA.bytes k)
        (λ m → cong (λ c → indicator (not (equal c m))) (decode-cong _ _ (residual h x y (encode m) r₁ r₂ e)))

      failing-respects : Respects E3 failing
      failing-respects {(r₁ , r₂) , e} {(r₁′ , r₂′) , e′} eq =
        let ab , ec = ∧-split eq
            a , b = ∧-split ab
        in trans (decrypt-noise ((r₁ , r₂) , e))
             (trans (G-cong (EE.noise-cong w′ r keep x y (agree-sound r₁ r₁′ a) (agree-sound r₂ r₂′ b) (agree-sound e e′ ec)))
                    (sym (decrypt-noise ((r₁′ , r₂′) , e′))))

      -- Uniform weight-w triples as weighted trials.
      triples = elements E3
      at = L.lookup triples
      weights : Fin (length triples) → ℕ
      weights i = indicator (shells (suc w′) r (at i))
      open M.Trials weights (λ i → noise-of (at i)) public using (joint)
      open M.Trials weights (λ i → noise-of (at i)) using (weight; failed; failures; decryption-failure)

      uniform-sum : total (λ p → indicator (shells (suc w′) r p) * failing p) (elements E3) ≡ E weights (λ i → G (noise-of (at i)))
      uniform-sum = trans (sym (E-list (λ p → indicator (shells (suc w′) r p)) failing (elements E3)))
        (Probability.Counting.E-cong {w = weights} (λ _ → refl) (λ i → decrypt-noise (at i)))
        where import Probability.Counting

      step1 : ∀ a → Upper (suc w′) r a → Transfers (suc w′) r a failing
      step1 a up = function-transfer (suc w′) r a up failing (λ {u} {v} → failing-respects {u} {v})

      step2 : total (λ p → indicator (shells (suc w′) r p) * failing p) (elements E3) ≡ mass weight failed
      step2 = trans uniform-sum (sym failures)

      step3 : ∀ k′ → k′ ≤ k → ∀ Q → (∀ s → FM.count s ≡ k′ → E weights (joint s) ≤ Q) →
        choose (suc t) k′ * mass weight failed ≤ choose n k′ * (256 ^ (k ∸ k′) * Q)
      step3 k′ k′≤k Q h′ = decryption-failure k′ k′≤k Q h′

      sampler-failure : ∀ a → Upper (suc w′) r a → ∀ k′ → k′ ≤ k → ∀ Q →
        (∀ s → FM.count s ≡ k′ → E weights (joint s) ≤ Q) →
        choose (suc t) k′ * (cube (100000 * choose (suc w′ + r) (suc w′)) * Seeds (suc w′) r failing)
          ≤ cube (a * word ^ suc w′) * (choose n k′ * (256 ^ (k ∸ k′) * Q))
      sampler-failure a up k′ k′≤k Q h′ =
        chain (choose (suc t) k′) _ (cube (a * word ^ suc w′)) (total (λ p → indicator (shells (suc w′) r p) * failing p) (elements E3)) (mass weight failed) (choose n k′ * (256 ^ (k ∸ k′) * Q))
          (step1 a up) step2 (step3 k′ k′≤k Q h′)

      -- A fixed-message version retains the joint unsafe-block sum. Unlike
      -- the message-average theorem it requires no random-message law.
      module FixedMessage (m : Vec Byte k) where
        module Worst = WC.Family.Code d toSymbol fromSymbol section offset l k copies g root ds nz
        open Worst.Trials weights (λ i → noise-of (at i)) m using (worst-case) renaming (failed to fixed-failed)

        actual : Triple (suc w′) r → ℕ
        actual ((r₁ , r₂) , e) = indicator
          (not (equal (decode (unmask y (encryptWord h (publicPart h x y) (encode m) r₁ r₂ e))) m))

        projected : Triple (suc w′) r → ℕ
        projected p = indicator (not (equal (decode (encode m ⊕ʳ noise-of p)) m))

        actual-projected : ∀ p → actual p ≡ projected p
        actual-projected ((r₁ , r₂) , e) =
          cong (λ z → indicator (not (equal z m)))
            (decode-cong _ _ (residual h x y (encode m) r₁ r₂ e))

        projected-cong : ∀ {p q} → noise-of p ≗ noise-of q → projected p ≡ projected q
        projected-cong eq = cong (λ z → indicator (not (equal z m)))
          (decode-cong _ _ (λ i → cong (encode m i xor_) (eq i)))
          where open import Data.Bool.Base using (_xor_)

        actual-respects : Respects E3 actual
        actual-respects {(r₁ , r₂) , e} {(r₁′ , r₂′) , e′} eq =
          let ab , ec = ∧-split eq
              a , b = ∧-split ab
          in trans (actual-projected ((r₁ , r₂) , e))
            (trans (projected-cong {p = ((r₁ , r₂) , e)} {q = ((r₁′ , r₂′) , e′)} (EE.noise-cong w′ r keep x y
              (agree-sound r₁ r₁′ a) (agree-sound r₂ r₂′ b) (agree-sound e e′ ec)))
              (sym (actual-projected ((r₁′ , r₂′) , e′))))

        uniform-actual : total (λ p → indicator (shells (suc w′) r p) * actual p) triples
          ≡ mass weights fixed-failed
        uniform-actual = trans (sym (E-list (λ p → indicator (shells (suc w′) r p)) actual triples))
          (Probability.Counting.E-cong {w = weights} (λ _ → refl) (λ i → actual-projected (at i)))
          where import Probability.Counting

        sampler-worst : ∀ a → Upper (suc w′) r a → ∀ k′ →
          choose (suc t) k′ * (cube (100000 * choose (suc w′ + r) (suc w′)) * Seeds (suc w′) r actual)
            ≤ cube (a * word ^ suc w′) *
              FM.conjunction-sum weights k′ (λ j i → Worst.unsafe (noise-of (at i)) j) (λ _ → true)
        sampler-worst a up k′ =
          chain (choose (suc t) k′) _ (cube (a * word ^ suc w′))
            (total (λ p → indicator (shells (suc w′) r p) * actual p) triples)
            (mass weights fixed-failed) _
            (function-transfer (suc w′) r a up actual (λ {u} {v} → actual-respects {u} {v}))
            uniform-actual (worst-case k′)

        -- A uniform bound on each selected joint event avoids evaluating the
        -- full conjunction sum separately for every block subset.
        sampler-worst-uniform : ∀ a → Upper (suc w′) r a → ∀ k′ Q →
          (∀ s → FM.count s ≡ k′ →
            mass weights (λ i → FM.conj (λ j i′ → Worst.unsafe (noise-of (at i′)) j) s i) ≤ Q) →
          choose (suc t) k′ * (cube (100000 * choose (suc w′ + r) (suc w′)) * Seeds (suc w′) r actual)
            ≤ cube (a * word ^ suc w′) * (choose n k′ * Q)
        sampler-worst-uniform a up k′ Q bound = NP.≤-trans (sampler-worst a up k′)
          (NP.*-monoʳ-≤ (cube (a * word ^ suc w′))
            (P.subst (λ z → FM.conjunction-sum weights k′ (λ j i → Worst.unsafe (noise-of (at i)) j) (λ _ → true) ≤ z * Q)
              (ofℕ-count (choose n k′))
              (FB.conjunction-sum-bound weights k′ _ (λ _ → true) Q bound)))
