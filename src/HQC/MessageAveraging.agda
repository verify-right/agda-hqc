{-# OPTIONS --safe --without-K #-}
-- Joint RM block failures of HQC decryption for a uniform message.
--
-- Decryption decodes the RM blocks of c ⊕ e, where c is the concatenated
-- encoding of the message m and e is the noise. Block i of c ⊕ e is
-- (block i of e) ⊞ RM(u) with u the RS symbol i of m (`block-shift`). So
-- whether block i decodes wrongly depends only on the noise and on u:
--   fails e i u = [RM.decode(block i of e ⊞ RM(u)) ≠ u].
-- The outer RS code corrects t errors with n = k + 2t, so every k-set of
-- symbol positions is an information set (`information`, from
-- `outer-correct` via agda-coding-theory `Coding.MDS.from-decoder`).
-- For every noise word e and every set S of at most k positions, a
-- uniform message therefore gives independent, uniform RS symbols on S
-- (`Coding.InformationSet.MDS.independent`):
--   256^(n − k) · Σ_m Π_{i ∈ S} [fails e i (RS(m)ᵢ)]
--     = Π_{i ∈ S} #{u : fails e i u} · Π_{i ∉ S} 256          (`joint-failure`).
-- Dividing by 256^n: Pr_m[all blocks of S fail] = Π_{i ∈ S} F_i(e), with
-- F_i(e) = #{u : fails e i u}/256. Given the noise, the block failures on
-- any k positions are independent. By `HQC.TieFairness`, F_i(e) = 0 when
-- 0 is the unique nearest RM codeword to block i of e and F_i(e) = 1/2
-- when exactly two RM codewords are nearest.
--
-- The message must be uniform and independent of the noise. This holds
-- for the PKE with fresh encryption coins. In the KEM the coins are
-- derived from the message by a hash, so the statement applies when the
-- hash is modelled as a random function.
module HQC.MessageAveraging where

open import HQC.Byte hiding (product)
open import HQC.Field using (Distinct)
import HQC.ReedSolomon as RS
import HQC.ReedMuller as RM
import HQC.Concatenated as C
import HQC.SyndromeDecoder as S
import HQC.OuterGuarantees as OG
import HQC.MaximumLikelihood as ML
import HQC.Radius as Radius
open import HQC.TieFairness using (_⊞_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not; _xor_; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate; replicate; zipWith)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Function.Base using (_∘_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable using (does)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; cong; cong₂)
open import Probability.Finite using (Finite; bool; vectors≡; vectors-size; redecide; sum; product)
open import Probability.Counting using (indicator)
import Coding.InformationSet
import Coding.MDS

-- The 256 bytes, with the byte equality of `HQC.Byte`.
bytes : Finite (P.setoid Byte)
bytes = redecide (vectors≡ bool 8) _≟_

private
  tabulate-xor : ∀ r c (E : Fin r → Bool) → tabulate (λ j → c xor E j) ≡ zipWith _xor_ (tabulate E) (replicate r c)
  tabulate-xor zero c E = refl
  tabulate-xor (suc r) c E = cong₂ _∷_ (BP.xor-comm c (E F.zero)) (tabulate-xor r c (E ∘ F.suc))

-- The RM encoding of u masked by a noise cube, gathered position by position.
shift-gather : ∀ {r} d (u : RM.Symbol d) (E : Vec Bool d → Fin r → Bool) →
  C.gather d (λ s → tabulate (λ j → C.value u s xor E s j)) ≡ C.gather d (λ s → tabulate (E s)) ⊞ RM.encode r u
shift-gather {r} zero ([] , c) E = cong RM.leaf (tabulate-xor r c (E []))
shift-gather (suc d) (h ∷ s′ , c) E = cong₂ RM.fork
  (shift-gather d (s′ , c) (λ s → E (false ∷ s))) (shift-gather d (s′ , RM.phase h c) (λ s → E (true ∷ s)))

module Family (d : ℕ) (toSymbol : Byte → RM.Symbol d) (fromSymbol : RM.Symbol d → Byte)
              (section : ∀ b → fromSymbol (toSymbol b) ≡ b)
              (offset : Vec Bool d → Fin (Radius.size d 1)) (l k copies : ℕ) where
  open OG.Family d toSymbol fromSymbol section offset l k copies using (t; module WithCode)
  open S.Code t k using (n; roots)

  module Code (g : Vec Byte (t + t)) (root : ∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽)
              (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i P.≢ 0𝔽) where
    open WithCode g root ds nz using (outer-correct; module Codec)
    open Codec using (encode; block; Received)

    -- Pointwise sum of received words.
    _⊕ʳ_ : Received → Received → Received
    (a ⊕ʳ b) x = a x xor b x

    -- Block i of c ⊕ e is (block i of e) ⊞ RM(symbol i).
    block-shift : ∀ m e i → block (encode m ⊕ʳ e) i ≡ block e i ⊞ RM.encode copies (toSymbol (lookup (RS.encode g m) i))
    block-shift m e i = shift-gather d (toSymbol (lookup (RS.encode g m) i)) (λ s j → e (i , j , s))

    -- Block i decodes wrongly when symbol u is sent under the noise e.
    fails : Received → Fin n → Byte → Bool
    fails e i u = not (does (RM.decode (block e i ⊞ RM.encode copies (toSymbol u)) ML.≟ toSymbol u))

    wrong-shift : ∀ m e i →
      not (does (RM.decode (block (encode m ⊕ʳ e) i) ML.≟ toSymbol (lookup (RS.encode g m) i))) ≡ fails e i (lookup (RS.encode g m) i)
    wrong-shift m e i = cong (λ b → not (does (RM.decode b ML.≟ toSymbol (lookup (RS.encode g m) i)))) (block-shift m e i)

    open Coding.InformationSet bytes using (q; ones; agree)

    -- Every k-set of RS positions is an information set.
    information : ∀ (s : Vec Bool n) → ones s ≡ k → ∀ {m m′} → agree s (RS.encode g m) (RS.encode g m′) ≡ true → m ≡ m′
    information = Coding.MDS.from-decoder bytes (RS.encode g) k t (NP.+-comm (t + t) k) (S.Code.decode t k) outer-correct

    module RS-MDS = Coding.InformationSet.MDS bytes (vectors≡ bytes k) (RS.encode g)
      (λ e → PW.≡⇒Pointwise-≡ (cong (RS.encode g) e)) k (NP.m≤n+m k (t + t)) (vectors-size bytes k) information

    -- Given the noise, the failures of at most k blocks are independent
    -- for a uniform message.
    joint-failure : ∀ (S : Vec Bool n) → ones S ≤ k → ∀ e →
      q ^ (n ∸ k) * sum (vectors≡ bytes k) (λ m → RS-MDS.masked S (λ i u → indicator (fails e i u)) (RS.encode g m))
        ≡ product bytes (λ i → if lookup S i then sum bytes (λ u → indicator (fails e i u)) else q)
    joint-failure S o e = RS-MDS.independent S o (λ i u → indicator (fails e i u)) (λ i → cong (λ u → indicator (fails e i u)))
