{-# OPTIONS --safe --without-K #-}
-- HQC decryption failure for a uniform message, bounded by the noise alone.
--
-- Trials i : Fin z carry weights wᵢ and noise words eᵢ; the message m is
-- uniform over the 256^k messages and independent of the trial. Let
--   #Fⱼ(e) = #{u : fails e j u}
-- count the RS symbols u for which RM block j fails under the noise e
-- (`HQC.MessageAveraging.fails`), and for a set S of RS positions let
--   joint S i = Π_{j ∈ S} #Fⱼ(eᵢ).
-- For every k′ ≤ k and every Q, if E_w[joint S] ≤ Q for every S with
-- |S| = k′, then (`decryption-failure`)
--   C(t + 1, k′) · Σᵢ wᵢ · #{m : decryption of m fails under eᵢ}
--     ≤ C(n, k′) · 256^(k − k′) · Q.
-- Dividing by 256^k · Σᵢ wᵢ: with F̄ⱼ = #Fⱼ/256,
--   C(t + 1, k′) · Pr[decryption fails] ≤ C(n, k′) · max_{|S| = k′} E[Π_{j ∈ S} F̄ⱼ(e)].
-- The proof composes the factorial Markov bound (`HQC.Failure.decoder-factorial`),
-- the implication from a wrong RS symbol to a failed RM block, the k-set
-- bound (`FactorialMoments.conjunction-sum-bound`) and, for each k′-set,
-- the independence of block failures given the noise (`joint-failure`).
-- No independence among the noise coordinates is assumed: the remaining
-- hypothesis is a statement about the noise distribution only.
module HQC.MessageFailure where

open import HQC.Byte hiding (product)
open import HQC.Field using (Distinct)
import HQC.ReedSolomon as RS
import HQC.ReedMuller as RM
import HQC.SyndromeDecoder as S
import HQC.OuterGuarantees as OG
import HQC.MessageAveraging as MA
import HQC.MaximumLikelihood as ML
import HQC.Radius as Radius
open import HQC.TieFairness using (_⊞_)
open import HQC.Failure using (mass; module Symbols; module FB; ofℕ-count)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _∸_; NonZero; ≢-nonZero)
import Data.Nat.Properties as NP
import Algebra.Properties.CommutativeSemigroup NP.*-commutativeSemigroup as Mul
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
import Data.Vec.Properties as VP
open import Data.List.Base as L using (List; cartesianProduct; length)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; dec-true)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; cong; cong₂; subst)
import Probability.FactorialMoments NP.+-*-commutativeSemiring as FM
open import Probability.Counting using (E; E-cong; E-scale; nonneg; indicator; Pr)
open import Probability.FixedWeight using (choose; total)
open import Probability.ListTotals using (total-cartesian; total-scale)
open import Probability.Finite using (fin; vectors≡; elements; sum; product; E-list; E-fin; total-swap; does-true)
import Coding.InformationSet

private
  product-cong : ∀ {k} {h h′ : Fin k → ℕ} → (∀ j → h j ≡ h′ j) → product MA.bytes h ≡ product MA.bytes h′
  product-cong {zero} e = refl
  product-cong {suc k} e = cong₂ _*_ (e F.zero) (product-cong (e ∘ F.suc))

  indicator-∧ : ∀ a b → indicator (a ∧ b) ≡ indicator a * indicator b
  indicator-∧ true b = P.sym (NP.+-identityʳ (indicator b))
  indicator-∧ false b = refl

  indicator-if : ∀ b a → indicator (if b then a else true) ≡ (if b then indicator a else 1)
  indicator-if true a = refl
  indicator-if false a = refl

-- The indicator of a conjunction over the set with mask s is a product.
conj-product : ∀ {N J} (A : Fin J → Fin N → Bool) (s : Fin J → Bool) ω →
  indicator (FM.conj A s ω) ≡ product MA.bytes (λ j → if s j then indicator (A j ω) else 1)
conj-product {J = zero} A s ω = refl
conj-product {J = suc J} A s ω =
  P.trans (indicator-∧ (if s F.zero then A F.zero ω else true) (FM.conj (λ j → A (F.suc j)) (λ j → s (F.suc j)) ω))
    (cong₂ _*_ (indicator-if (s F.zero) (A F.zero ω)) (conj-product (λ j → A (F.suc j)) (λ j → s (F.suc j)) ω))

open Coding.InformationSet MA.bytes using (q; ones; holes; ones+holes)

ones-tabulate : ∀ {J} (s : Fin J → Bool) → ones (tabulate s) ≡ FM.count s
ones-tabulate {zero} s = refl
ones-tabulate {suc J} s = cong ((if s F.zero then 1 else 0) +_) (ones-tabulate (s ∘ F.suc))

-- Positions outside S contribute q each.
product-gate : ∀ {n} (S : Vec Bool n) (a : Fin n → ℕ) →
  product MA.bytes (λ j → if lookup S j then a j else q) ≡ q ^ holes S * product MA.bytes (λ j → if lookup S j then a j else 1)
product-gate [] a = refl
product-gate (true ∷ S) a = P.trans (cong (a F.zero *_) (product-gate S (a ∘ F.suc)))
  (Mul.x∙yz≈y∙xz (a F.zero) (q ^ holes S) _)
product-gate (false ∷ S) a = P.trans (cong (q *_) (product-gate S (a ∘ F.suc)))
  (P.trans (P.sym (NP.*-assoc q (q ^ holes S) _)) (cong (q * q ^ holes S *_) (P.sym (NP.+-identityʳ _))))

q-256 : q ≡ 256
q-256 = refl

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
      using (_⊕ʳ_; fails; block-shift; joint-failure; module RS-MDS)

    -- #Fⱼ(e): symbols u for which block j fails under e.
    #F : Received → Fin n → ℕ
    #F e j = sum MA.bytes (λ u → indicator (fails e j u))

    module Trials {z : ℕ} (w : Fin z → ℕ) (noise : Fin z → Received) where
      -- Outcomes are pairs (message, trial).
      outcomes : List (Vec Byte k × Fin z)
      outcomes = cartesianProduct (elements (vectors≡ MA.bytes k)) (elements (fin z))

      at : Fin (length outcomes) → Vec Byte k × Fin z
      at = L.lookup outcomes

      weight : Fin (length outcomes) → ℕ
      weight ω = w (proj₂ (at ω))

      message : Fin (length outcomes) → Vec Byte k
      message ω = proj₁ (at ω)

      received : Fin (length outcomes) → Received
      received ω = encode (message ω) ⊕ʳ noise (proj₂ (at ω))

      equal : Vec Byte k → Vec Byte k → Bool
      equal a b = does (VP.≡-dec _≟_ a b)

      failed : Fin (length outcomes) → Bool
      failed ω = not (equal (decode (received ω)) (message ω))

      joint : (Fin n → Bool) → Fin z → ℕ
      joint s i = product MA.bytes (λ j → if s j then #F (noise i) j else 1)

      -- E over outcomes = E_w of the sum over messages.
      outcome-sum : ∀ (G : Vec Byte k → Fin z → ℕ) →
        E weight (λ ω → G (message ω) (proj₂ (at ω))) ≡ E w (λ i → sum (vectors≡ MA.bytes k) (λ m → G m i))
      outcome-sum G = begin
        E weight (λ ω → G (message ω) (proj₂ (at ω)))
          ≡⟨ E-list (λ x → w (proj₂ x)) (λ x → G (proj₁ x) (proj₂ x)) outcomes ⟩
        total (λ x → w (proj₂ x) * G (proj₁ x) (proj₂ x)) outcomes
          ≡⟨ total-cartesian _ (elements (vectors≡ MA.bytes k)) (elements (fin z)) ⟩
        total (λ m → total (λ i → w i * G m i) (elements (fin z))) (elements (vectors≡ MA.bytes k))
          ≡⟨ total-swap (λ m i → w i * G m i) (elements (vectors≡ MA.bytes k)) (elements (fin z)) ⟩
        total (λ i → total (λ m → w i * G m i) (elements (vectors≡ MA.bytes k))) (elements (fin z))
          ≡⟨ Probability.FixedWeight.total-cong (λ i → total-scale (w i) (λ m → G m i) (elements (vectors≡ MA.bytes k))) (elements (fin z)) ⟩
        total (λ i → w i * sum (vectors≡ MA.bytes k) (λ m → G m i)) (elements (fin z))
          ≡⟨ E-fin w (λ i → sum (vectors≡ MA.bytes k) (λ m → G m i)) ⟩
        E w (λ i → sum (vectors≡ MA.bytes k) (λ m → G m i)) ∎
        where open P.≡-Reasoning
              import Probability.FixedWeight

      -- The failure mass is Σᵢ wᵢ · #{m : decryption fails under eᵢ}.
      failures : mass weight failed ≡ E w (λ i → sum (vectors≡ MA.bytes k) (λ m → indicator (not (equal (decode (encode m ⊕ʳ noise i)) m))))
      failures = outcome-sum (λ m i → indicator (not (equal (decode (encode m ⊕ʳ noise i)) m)))

      -- Wrong RS symbols and failed RM blocks, per outcome.
      SW BW : Fin n → Fin (length outcomes) → Bool
      SW j ω = Symbols.wrong _≟_ (lookup (inner (received ω)) j) (lookup (RS.encode g (message ω)) j)
      BW j ω = fails (noise (proj₂ (at ω))) j (lookup (RS.encode g (message ω)) j)

      private
        contrapositive : ∀ {a b : Bool} → (b ≡ false → a ≡ false) → a ≡ true → b ≡ true
        contrapositive {b = true} h e = refl
        contrapositive {b = false} h e with () ← P.trans (P.sym e) (h refl)

        not-false : ∀ {a} → not a ≡ false → a ≡ true
        not-false {true} _ = refl

        -- A correctly decoded block gives a correct symbol.
        block-symbol : ∀ j ω → BW j ω ≡ false → SW j ω ≡ false
        block-symbol j ω e = cong not (dec-true (lookup (inner (received ω)) j ≟ c) symbol)
          where
          c = lookup (RS.encode g (message ω)) j
          decoded : RM.decode (block (received ω) j) ≡ toSymbol c
          decoded = P.trans (cong RM.decode (block-shift (message ω) (noise (proj₂ (at ω))) j))
            (does-true (RM.decode (block (noise (proj₂ (at ω))) j ⊞ RM.encode copies (toSymbol c)) ML.≟ toSymbol c) (not-false e))
          symbol : lookup (inner (received ω)) j ≡ c
          symbol = P.trans (VP.lookup∘tabulate (λ i → fromSymbol (RM.decode (block (received ω) i))) j)
            (P.trans (cong fromSymbol decoded) (section c))

      -- For a k′-set S: Pr[all blocks of S fail] = 256^(k − k′) · E_w[joint S].
      set-mass : ∀ k′ → k′ ≤ k → ∀ s → FM.count s ≡ k′ → Pr weight (FM.conj BW s) ≡ q ^ (k ∸ k′) * E w (joint s)
      set-mass k′ k′≤k s count = begin
        Pr weight (FM.conj BW s)
          ≡⟨ E-cong {w = weight} (λ _ → refl) (λ ω → conj-product BW s ω) ⟩
        E weight (λ ω → product MA.bytes (λ j → if s j then indicator (BW j ω) else 1))
          ≡⟨ outcome-sum (λ m i → product MA.bytes (λ j → if s j then indicator (fails (noise i) j (lookup (RS.encode g m) j)) else 1)) ⟩
        E w (λ i → sum (vectors≡ MA.bytes k) (λ m → product MA.bytes (λ j → if s j then indicator (fails (noise i) j (lookup (RS.encode g m) j)) else 1)))
          ≡⟨ E-cong {w = w} (λ _ → refl) per-trial ⟩
        E w (λ i → q ^ (k ∸ k′) * joint s i)
          ≡⟨ E-scale w (q ^ (k ∸ k′)) (joint s) ⟩
        q ^ (k ∸ k′) * E w (joint s) ∎
        where
        open P.≡-Reasoning
        S = tabulate s
        ones-S : ones S ≡ k′
        ones-S = P.trans (ones-tabulate s) count
        mask : ∀ j → lookup S j ≡ s j
        mask = VP.lookup∘tabulate s
        k≤n : k ≤ n
        k≤n = NP.m≤n+m k (t + t)
        holes-S : holes S ≡ (n ∸ k) + (k ∸ k′)
        holes-S = P.trans (P.sym (P.trans (cong (_∸ ones S) (P.sym (ones+holes S))) (NP.m+n∸m≡n (ones S) (holes S))))
          (P.trans (cong (n ∸_) ones-S) (P.trans (cong (_∸ k′) (P.sym (NP.m∸n+n≡m k≤n))) (NP.+-∸-assoc (n ∸ k) k′≤k)))
        instance
          nonzero : NonZero (q ^ (n ∸ k))
          nonzero = NP.m^n≢0 q (n ∸ k) {{≢-nonZero (λ ())}}
        per-trial : ∀ i → sum (vectors≡ MA.bytes k) (λ m → product MA.bytes (λ j → if s j then indicator (fails (noise i) j (lookup (RS.encode g m) j)) else 1))
                          ≡ q ^ (k ∸ k′) * joint s i
        per-trial i = NP.*-cancelˡ-≡ _ _ (q ^ (n ∸ k)) (begin
          q ^ (n ∸ k) * sum (vectors≡ MA.bytes k) (λ m → product MA.bytes (λ j → if s j then G j (lookup (RS.encode g m) j) else 1))
            ≡⟨ cong (q ^ (n ∸ k) *_) (Probability.Finite.sum-cong (vectors≡ MA.bytes k) (λ m → product-cong (λ j → cong (λ b → if b then G j (lookup (RS.encode g m) j) else 1) (P.sym (mask j))))) ⟩
          q ^ (n ∸ k) * sum (vectors≡ MA.bytes k) (λ m → RS-MDS.masked S G (RS.encode g m))
            ≡⟨ joint-failure S (NP.≤-trans (NP.≤-reflexive ones-S) k′≤k) (noise i) ⟩
          product MA.bytes (λ j → if lookup S j then #F (noise i) j else q)
            ≡⟨ product-gate S (#F (noise i)) ⟩
          q ^ holes S * product MA.bytes (λ j → if lookup S j then #F (noise i) j else 1)
            ≡⟨ cong₂ _*_ (P.trans (cong (q ^_) holes-S) (NP.^-distribˡ-+-* q (n ∸ k) (k ∸ k′)))
                 (product-cong (λ j → cong (λ b → if b then #F (noise i) j else 1) (mask j))) ⟩
          q ^ (n ∸ k) * q ^ (k ∸ k′) * joint s i
            ≡⟨ NP.*-assoc (q ^ (n ∸ k)) (q ^ (k ∸ k′)) (joint s i) ⟩
          q ^ (n ∸ k) * (q ^ (k ∸ k′) * joint s i) ∎)
          where
          G = λ j u → indicator (fails (noise i) j u)
          import Probability.Finite

      -- C(t + 1, k′) · Σᵢ wᵢ · #{m : fails} ≤ C(n, k′) · 256^(k − k′) · Q.
      decryption-failure : ∀ k′ → k′ ≤ k → ∀ Q → (∀ s → FM.count s ≡ k′ → E w (joint s) ≤ Q) →
        choose (suc t) k′ * mass weight failed ≤ choose n k′ * (q ^ (k ∸ k′) * Q)
      decryption-failure k′ k′≤k Q h = NP.≤-trans factorial (NP.≤-trans blocks sets)
        where
        factorial = Symbols.decoder-factorial _≟_ equal (λ m → dec-true (VP.≡-dec _≟_ m m) refl) message
          (λ ω → decode (received ω)) weight (λ ω → inner (received ω)) (λ ω → RS.encode g (message ω)) t
          (λ ω → recover (message ω) (received ω)) k′
        blocks = FB.conjunction-sum-mono (nonneg weight) k′ {A = SW} {A′ = BW} (λ j ω → contrapositive (block-symbol j ω)) (λ _ e → e)
        sets = subst (λ c → FM.conjunction-sum weight k′ BW (λ _ → true) ≤ c * (q ^ (k ∸ k′) * Q)) (ofℕ-count (choose n k′))
          (FB.conjunction-sum-bound weight k′ BW (λ _ → true) (q ^ (k ∸ k′) * Q)
            (λ s c → NP.≤-trans (NP.≤-reflexive (set-mass k′ k′≤k s c)) (NP.*-monoʳ-≤ (q ^ (k ∸ k′)) (h s c))))
