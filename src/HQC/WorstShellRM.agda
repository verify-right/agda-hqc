{-# OPTIONS --safe --without-K #-}
-- Original decoder bound using the concrete RM shell proxy.
module HQC.WorstShellRM where

open import HQC.Byte using (Byte; 0𝔽; 1𝔽)
open import HQC.Field using (Distinct)
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
import HQC.ReedSolomon as RS
import HQC.SyndromeDecoder as S
import HQC.OuterGuarantees as OG
import HQC.Radius as Radius
import HQC.WorstShellBound as Generic
import HQC.UnsafeShellCoverage as Coverage
import HQC.RivalEnumeration as Enumeration
import HQC.ShellCapMajorant as ShellCap
import HQC.TieFairness
import Data.Nat.Base
import HQC.ReedMullerShellMajorant as Shell
open import HQC.ReedMullerFailure using (Competitor; competitors; symbol)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_)
open import Data.Bool.Base using (Bool)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length)
open import Data.Vec.Base using (Vec; _∷ʳ_; lookup; fromList)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Data.Product.Base using (Σ)
open import Data.Sum.Base using (_⊎_)
open import Probability.FixedWeight using (weight; choose)
import Probability.FixedWeight
import Data.Nat.Properties as N
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
import Probability.Weights N.+-*-commutativeSemiring as W
open import HQC.Failure using (mass)

module Family (toSymbol : Byte → RM.Symbol 7) (fromSymbol : RM.Symbol 7 → Byte)
  (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
  (offset : Vec Bool 7 → Fin (Radius.size 7 1)) (l k copies : ℕ) where
  module O = OG.Family 7 toSymbol fromSymbol section offset l k copies
  t = O.t
  open S.Code t k using (n; roots)

  module Code (g : Vec Byte (t + t)) (root : ∀ j → RS.eval (g ∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽)
    (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i ≢ 0𝔽) where
    module Codec = O.WithCode.Codec g root ds nz
    module GenericCode = Generic.Family.Code 7 toSymbol fromSymbol section offset l k copies g root ds nz

    module WithRivals (K : ℕ) (choices : Fin K → Competitor)
      (complete : ∀ c → c ≢ HQC.TieFairness.0ˢ → (c ≡ Enumeration.ones) ⊎ Σ (Fin K) (λ i → symbol (choices i) ≡ c)) where
      module Coverage′ = Coverage.General K choices complete

      block-weight : RM.Block 7 copies → ℕ
      block-weight b = weight (lookup (V.flatten b))

      block-hits : RM.Block 7 copies → Fin K → Bool
      block-hits b c = (32 * copies) Data.Nat.Base.≤ᵇ Probability.FixedWeight.common
        (V.codeword copies (symbol (choices c))) (lookup (V.flatten b))

      module Trials {z : ℕ} (w : Fin z → ℕ) (noise : Fin z → Codec.Received)
        (cutoff : ℕ) (cut≤all : cutoff ≤ 64 * copies) where
        module C = GenericCode.BlockTrials {r = K} w noise block-weight block-hits
          cutoff (64 * copies) cut≤all (Coverage′.coverage copies)
        open C public using (F; bound; unsafe-proxy)

    -- Use the checked list containing all 254 balanced competitors.
    module Listed = WithRivals (length competitors) (λ i → lookup (fromList competitors) i) Enumeration.complete
