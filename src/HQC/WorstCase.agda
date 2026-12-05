{-# OPTIONS --safe --without-K #-}
-- Decryption failure for a FIXED message, bounded by message-independent
-- block events.
--
-- The inner decoder breaks ties by the smallest symbol, so whether block j
-- fails depends on the symbol sent (`HQC.Ties.loss-count`). Averaging over
-- messages (`HQC.MessageFailure`) therefore bounds the average, not the
-- maximum over messages that δ-correctness asks for (HQC v5.1, Def. 6.2.1).
--
-- Envelope: block j of a noise word e is *unsafe* (`unsafe e j`) when some
-- sent symbol x is decoded wrongly from c(x) ⊕ e_j. This depends on e only.
-- If block j fails for the symbol actually sent, it is unsafe (`fails-unsafe`).
-- Hence for every message m and every k (`worst-case`):
--   C(t + 1, k) · Σᵢ wᵢ·[decryption of m fails under eᵢ]
--     ≤ Σ_{|S| = k} Σᵢ wᵢ·[every block of S is unsafe under eᵢ],
-- a bound that holds for all m simultaneously. By `HQC.Ties`, a block is
-- unsafe iff its nearest codewords are not unique (a tie or a strictly
-- closer wrong codeword); ties are counted as failures, as a worst-case
-- bound must.
module HQC.WorstCase where

open import HQC.Byte hiding (product)
open import HQC.Field using (Distinct)
import HQC.ReedSolomon as RS
import HQC.ReedMuller as RM
import HQC.SyndromeDecoder as S
import HQC.OuterGuarantees as OG
import HQC.MessageAveraging as MA
import HQC.MaximumLikelihood as ML
import HQC.Radius as Radius
open import HQC.TieFairness using (_⊞_; tally; ind)
open import HQC.Failure using (mass; module Symbols; module FB)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _≡ᵇ_)
import Data.Nat.Base
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; lookup)
import Data.Vec.Properties as VP
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (does; dec-true)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; cong)
import Probability.FactorialMoments NP.+-*-commutativeSemiring as FM
open import Probability.Counting using (nonneg)
open import Probability.FixedWeight using (choose)

private
  -- tally f ≤ 2^(d+1), with equality only if f holds everywhere.
  tally-≤ : ∀ {d} (f : RM.Symbol d → Bool) → tally f ≤ 2 ^ suc d
  tally-≤ {zero} f = NP.+-mono-≤ (ind≤ (f _)) (ind≤ (f _))
    where ind≤ : ∀ b → ind b ≤ 1
          ind≤ false = Data.Nat.Base.z≤n
          ind≤ true = NP.≤-refl
  tally-≤ {suc d} f = P.subst (tally f ≤_) (P.cong (2 ^ suc d +_) (P.sym (NP.+-identityʳ (2 ^ suc d))))
    (NP.+-mono-≤ (tally-≤ (λ p → f (false V.∷ proj₁ p , proj₂ p))) (tally-≤ (λ p → f (true V.∷ proj₁ p , proj₂ p))))

  two : ∀ a b → ind a + ind b ≡ 2 → a ≡ true × b ≡ true
  two true true _ = refl , refl
  two true false ()
  two false true ()
  two false false ()

  full : ∀ {d} (f : RM.Symbol d → Bool) → tally f ≡ 2 ^ suc d → ∀ x → f x ≡ true
  full {zero} f eq (V.[] , false) = proj₁ (two (f (V.[] , false)) (f (V.[] , true)) eq)
  full {zero} f eq (V.[] , true) = proj₂ (two (f (V.[] , false)) (f (V.[] , true)) eq)
  full {suc d} f eq (h V.∷ s , b) = split h
    where
    L = tally (λ p → f (false V.∷ proj₁ p , proj₂ p))
    R = tally (λ p → f (true V.∷ proj₁ p , proj₂ p))
    N = 2 ^ suc d
    sum : L + R ≡ N + N
    sum = P.trans eq (P.cong (N +_) (NP.+-identityʳ N))
    -- L ≤ N, R ≤ N and L + R = N + N force L = R = N.
    left : L ≡ N
    left = NP.≤-antisym (tally-≤ {d} _) (NP.+-cancelʳ-≤ N N L (P.subst (_≤ L + N) sum (NP.+-monoʳ-≤ L (tally-≤ {d} _))))
    right : R ≡ N
    right = NP.+-cancelˡ-≡ N R N (P.trans (P.cong (_+ R) (P.sym left)) sum)
    split : ∀ h → f (h V.∷ s , b) ≡ true
    split false = full (λ p → f (false V.∷ proj₁ p , proj₂ p)) left (s , b)
    split true = full (λ p → f (true V.∷ proj₁ p , proj₂ p)) right (s , b)

module Family (d : ℕ) (toSymbol : Byte → RM.Symbol d) (fromSymbol : RM.Symbol d → Byte)
              (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
              (offset : Vec Bool d → Fin (Radius.size d 1)) (l k copies : ℕ) where
  open OG.Family d toSymbol fromSymbol section offset l k copies using (t; module WithCode)
  open S.Code t k using (n; roots)

  module Code (g : Vec Byte (t + t)) (root : ∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽)
              (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i P.≢ 0𝔽) where
    open WithCode g root ds nz using (recover; module Codec)
    open Codec using (encode; decode; inner; block; Received)
    open MA.Family.Code d toSymbol fromSymbol section offset l k copies g root ds nz
      using (_⊕ʳ_; fails; block-shift)

    -- Every sent symbol is decoded correctly from block j of e.
    safe : Received → Fin n → Bool
    safe e j = tally (λ x → does (RM.decode (block e j ⊞ RM.encode copies x) ML.≟ x)) ≡ᵇ 2 ^ suc d

    unsafe : Received → Fin n → Bool
    unsafe e j = not (safe e j)

    -- A block that fails for some sent byte is unsafe.
    fails-unsafe : ∀ e j u → fails e j u ≡ true → unsafe e j ≡ true
    fails-unsafe e j u f with safe e j in s
    ... | false = refl
    ... | true with () ← P.trans (P.sym f) (cong not (full _ (NP.≡ᵇ⇒≡ _ _ (P.subst Data.Bool.Base.T (P.sym s) _)) (toSymbol u)))
      where import Data.Bool.Base

    module Trials {z : ℕ} (w : Fin z → ℕ) (noise : Fin z → Received) (m : Vec Byte k) where
      equal : Vec Byte k → Vec Byte k → Bool
      equal a b = does (VP.≡-dec _≟_ a b)

      failed : Fin z → Bool
      failed i = not (equal (decode (encode m ⊕ʳ noise i)) m)

      SW BW : Fin n → Fin z → Bool
      SW j i = Symbols.wrong _≟_ (lookup (inner (encode m ⊕ʳ noise i)) j) (lookup (RS.encode g m) j)
      BW j i = unsafe (noise i) j

      private
        not-false : ∀ {a} → not a ≡ false → a ≡ true
        not-false {true} _ = refl

        -- A correctly decoded block gives a correct symbol.
        correct-symbol : ∀ j i → fails (noise i) j (lookup (RS.encode g m) j) ≡ false → SW j i ≡ false
        correct-symbol j i fe = cong not (dec-true (lookup (inner (encode m ⊕ʳ noise i)) j ≟ c) symbol)
          where
          open import Probability.Finite using (does-true)
          c = lookup (RS.encode g m) j
          decoded : RM.decode (block (encode m ⊕ʳ noise i) j) ≡ toSymbol c
          decoded = P.trans (cong RM.decode (block-shift m (noise i) j))
            (does-true (RM.decode (block (noise i) j ⊞ RM.encode copies (toSymbol c)) ML.≟ toSymbol c) (not-false fe))
          symbol : lookup (inner (encode m ⊕ʳ noise i)) j ≡ c
          symbol = P.trans (VP.lookup∘tabulate (λ i′ → fromSymbol (RM.decode (block (encode m ⊕ʳ noise i) i′))) j)
            (P.trans (cong fromSymbol decoded) (section c))

        -- A symbol is wrong only if its block is unsafe.
        symbol-block : ∀ j i → SW j i ≡ true → BW j i ≡ true
        symbol-block j i sw with fails (noise i) j (lookup (RS.encode g m) j) in fe
        ... | true = fails-unsafe (noise i) j _ fe
        ... | false with () ← P.trans (P.sym sw) (correct-symbol j i fe)

      -- For this message m and every k:
      -- C(t + 1, k)·Σᵢ wᵢ[m fails under eᵢ] ≤ Σ_{|S| = k} Σᵢ wᵢ[all blocks of S unsafe under eᵢ].
      worst-case : ∀ k′ → choose (suc t) k′ * mass w failed ≤ FM.conjunction-sum w k′ (λ j i → unsafe (noise i) j) (λ _ → true)
      worst-case k′ = NP.≤-trans
        (Symbols.decoder-factorial _≟_ equal (λ m′ → dec-true (VP.≡-dec _≟_ m′ m′) refl) (λ _ → m)
          (λ i → decode (encode m ⊕ʳ noise i)) w (λ i → inner (encode m ⊕ʳ noise i)) (λ _ → RS.encode g m) t
          (λ i → recover m (encode m ⊕ʳ noise i)) k′)
        (FB.conjunction-sum-mono (nonneg w) k′ {A = SW} {A′ = BW} symbol-block (λ _ e → e))
