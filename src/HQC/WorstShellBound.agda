{-# OPTIONS --safe --without-K #-}
-- A shell envelope for the original decoder's worst-message bound.
module HQC.WorstShellBound where

open import HQC.Byte using (Byte; 0𝔽; 1𝔽)
open import HQC.Field using (Distinct)
import HQC.ReedMuller as RM
import HQC.ReedSolomon as RS
import HQC.SyndromeDecoder as S
import HQC.OuterGuarantees as OG
import HQC.WorstCase as WC
import HQC.UnsafeRival as Unsafe
import HQC.Radius as Radius
import HQC.ShellCapMajorant as Shell
import HQC.ShellCostBound as ShellBound
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; _∷_; _∷ʳ_; lookup)
open import Data.Sum.Base using (_⊎_)
open import Data.Product.Base using (Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
import Relation.Binary.PropositionalEquality
open import Probability.FixedWeight using (choose)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
import Probability.Weights N.+-*-commutativeSemiring as W
open import HQC.Failure using (mass)

module Family (d : ℕ) (toSymbol : Byte → RM.Symbol d) (fromSymbol : RM.Symbol d → Byte)
  (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
  (offset : Vec Bool d → Fin (Radius.size d 1)) (l k copies : ℕ) where
  module O = OG.Family d toSymbol fromSymbol section offset l k copies
  t = O.t
  open S.Code t k using (n; roots)

  module Code (g : Vec Byte (t + t)) (root : ∀ j → RS.eval (g ∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽)
    (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i ≢ 0𝔽) where
    module Codec = O.WithCode.Codec g root ds nz
    module B = WC.Family.Code d toSymbol fromSymbol section offset l k copies g root ds nz

    -- The existing unsafe predicate is the standalone block predicate.
    opaque
      unsafe-as-block : ∀ e i → B.unsafe e i ≡ Unsafe.Block.unsafe (Codec.block e i)
      unsafe-as-block e i = refl

    module Trials {z r : ℕ} (w : Fin z → ℕ) (noise : Fin z → Codec.Received)
      (block-weight : Fin n → Fin z → ℕ) (hits : Fin n → Fin z → Fin r → Bool)
      (cutoff all-ones : ℕ) (cut≤all : cutoff ≤ all-ones)
      (cover : ∀ i ω → B.unsafe (noise ω) i ≡ true →
        (all-ones ≤ block-weight i ω) ⊎ Σ (Fin r) (λ c → hits i ω c ≡ true)) where

      module F (m : Vec Byte k) = B.Trials w noise m

      unsafe-proxy : ∀ k′ → FM.conjunction-sum w k′ (λ i ω → B.unsafe (noise ω) i) (λ _ → true) ≤
        W.E w (λ ω → FM.elementary k′ (λ i → Shell.majorant cutoff (block-weight i ω) (hits i ω)))
      unsafe-proxy k′ = N.≤-trans
        (ShellBound.hard-bound w (λ i ω → B.unsafe (noise ω) i) (λ _ → true)
          block-weight hits cutoff all-ones k′ cut≤all cover)
        (N.≤-reflexive (W.E-cong {w = w} {v = w} (λ _ → refl)
          (λ _ → N.*-identityˡ _)))

      -- The same right side bounds every fixed message: neither the
      -- majorants nor their joint law depend on the message.
      bound : ∀ m k′ → choose (suc t) k′ * mass w (F.failed m) ≤
        W.E w (λ ω → FM.elementary k′ (λ i → Shell.majorant cutoff (block-weight i ω) (hits i ω)))
      bound m k′ = N.≤-trans (F.worst-case m k′)
        (N.≤-trans (ShellBound.hard-bound w (λ i ω → B.unsafe (noise ω) i) (λ _ → true)
          block-weight hits cutoff all-ones k′ cut≤all cover)
          (N.≤-reflexive (W.E-cong {w = w} {v = w} (λ _ → Relation.Binary.PropositionalEquality.refl)
            (λ _ → N.*-identityˡ _))))

    -- Keep the block-level coverage proof abstract until after composing the
    -- decoder and factorial bounds. This also avoids reducing the block
    -- decoder while elaborating a concrete list of rivals.
    module BlockTrials {z r : ℕ} (w : Fin z → ℕ) (noise : Fin z → Codec.Received)
      (block-weight : RM.Block d copies → ℕ) (hits : RM.Block d copies → Fin r → Bool)
      (cutoff all-ones : ℕ) (cut≤all : cutoff ≤ all-ones)
      (cover : ∀ b → Unsafe.Block.unsafe b ≡ true →
        (all-ones ≤ block-weight b) ⊎ Σ (Fin r) (λ c → hits b c ≡ true)) where

      module R = Trials w noise (λ i ω → block-weight (Codec.block (noise ω) i))
        (λ i ω → hits (Codec.block (noise ω) i)) cutoff all-ones cut≤all
        (λ i ω unsafe → cover (Codec.block (noise ω) i)
          (Relation.Binary.PropositionalEquality.trans (Relation.Binary.PropositionalEquality.sym (unsafe-as-block (noise ω) i)) unsafe))
      open R public using (F; bound; unsafe-proxy)
