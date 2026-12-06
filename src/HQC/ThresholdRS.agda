{-# OPTIONS --safe --without-K #-}
-- A reference errors-and-erasures receiver for the HQC component codes.
-- Its outer step searches messages within the guaranteed radius.
module HQC.ThresholdRS where

open import HQC.Byte using (Byte; 0𝔽; 1𝔽; _≟_)
open import HQC.Field using (Distinct)
import HQC.SymbolDistance as SD
import HQC.ReedSolomon as RS
import HQC.SyndromeDecoder as S
import HQC.ReedMuller as RM
open import HQC.Concatenated using (symbol; pack; pack-symbol)
open import HQC.TieFairness using (_⊞_; 0ˢ)
open import HQC.ReedMullerReliability using (module BlockScores; module Transmit)
import HQC.MaximumLikelihood as ML
open import Coding.SyndromeSearch using (words; listed)
open import Coding.ReliabilityMargin
import Coding.ErrorsErasures _≟_ as EE
import Coding.ErrorsErasuresSearch _≟_ as BMD
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base as L using (List; cartesianProductWith)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-cartesianProductWith⁺)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
import Data.Vec.Properties as VP
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; subst; cong; trans)
open import Probability.Finite using (total-mono)
open import Probability.FixedWeight using (total)

private
  messages : ∀ k → List (Vec Byte k)
  messages zero = [] L.∷ L.[]
  messages (suc k) = cartesianProductWith _∷_ (words 8) (messages k)

  complete : ∀ {k} (m : Vec Byte k) → m ∈ messages k
  complete [] = here refl
  complete (b ∷ m) = ∈-cartesianProductWith⁺ _∷_ (listed b) (complete m)

  mask : Maybe (RM.Symbol 7) → _
  mask nothing = true
  mask (just _) = false

  byte : Maybe (RM.Symbol 7) → Byte
  byte nothing = 0𝔽
  byte (just x) = pack x

  local : ∀ a b → let err = if mask a then 0 else SD.miss (byte a) b in
    err + err + (if mask a then 1 else 0) ≤ cost ML._≟_ (symbol b) a
  local nothing b = N.≤-refl
  local (just x) b with x ML.≟ symbol b | pack x ≟ b
  ... | yes _ | yes _ = z≤n
  ... | yes h | no ne = ⊥-elim (ne (trans (cong pack h) (pack-symbol b)))
  ... | no _ | yes _ = z≤n
  ... | no _ | no _ = N.≤-refl

  shuffle : ∀ u v s z → (u + v) + (u + v) + (s + z) ≡ (u + u + s) + (v + v + z)
  shuffle = solve-∀

  failure-mass : ∀ {k} → ℕ → Vec Byte k → Maybe (Vec Byte k) → ℕ
  failure-mass w m nothing = w
  failure-mass w m (just a) with VP.≡-dec _≟_ a m
  ... | yes _ = 0
  ... | no _ = w

  tail-mass : ℕ → ℕ → ℕ → ℕ
  tail-mass w u d with u N.<? d
  ... | yes _ = 0
  ... | no _ = w

  pointwise : ∀ {k} w (m : Vec Byte k) a u d → (u < d → a ≡ just m) →
    failure-mass w m a ≤ tail-mass w u d
  pointwise w m a u d ok with u N.<? d
  ... | yes lt with refl ← ok lt with VP.≡-dec _≟_ m m
  ...     | yes _ = z≤n
  ...     | no ne = ⊥-elim (ne refl)
  pointwise w m nothing u d ok | no _ = N.≤-refl
  pointwise w m (just a) u d ok | no _ with VP.≡-dec _≟_ a m
  ...   | yes _ = z≤n
  ...   | no _ = N.≤-refl

private
  decision : ∀ {r} → ℕ → RM.Block 7 r → Maybe (RM.Symbol 7)
  decision zero y = just (RM.decode y)
  decision (suc t) y = Distances.partial (BlockScores.profile y) (suc t)

  limit : ∀ {r} → ℕ → RM.Block 7 r → ℕ
  limit zero e = hard-envelope ML._≟_ (BlockScores.profile e) (Distances.margin (BlockScores.profile e) 0ˢ)
  limit (suc t) e = envelope t (Distances.margin (BlockScores.profile e) 0ˢ)

  block-bound : ∀ {r} t (e : RM.Block 7 r) x →
    cost ML._≟_ x (decision t (e ⊞ RM.encode r x)) ≤ limit t e
  block-bound zero e x = Transmit.hard-cost-bound e x
  block-bound (suc t) e x = Transmit.block-cost-bound e x t

module Threshold (copies threshold : ℕ) where
  Block = RM.Block 7 copies
  decide : Block → Maybe (RM.Symbol 7)
  decide = decision threshold

  add : Block → Byte → Block
  add e b = e ⊞ RM.encode copies (symbol b)

  upper : Block → ℕ
  upper = limit threshold

  bound : ∀ {n} → Vec Block n → ℕ
  bound [] = 0
  bound (e ∷ es) = upper e + bound es

  budget≤ : ∀ {n} (es : Vec Block n) (cs : Vec Byte n) →
    let ys = V.map decide (V.zipWith add es cs) in
    EE.budget (V.map mask ys) (V.map byte ys) cs ≤ bound es
  budget≤ [] [] = z≤n
  budget≤ (e ∷ es) (b ∷ cs) = subst (_≤ bound (e ∷ es)) (sym (shuffle u v s z))
    (N.+-mono-≤ (N.≤-trans (local a b) (block-bound threshold e (symbol b))) (budget≤ es cs))
    where
    a = decide (add e b)
    ys = V.map decide (V.zipWith add es cs)
    u = if mask a then 0 else SD.miss (byte a) b
    v = EE.errors (V.map mask ys) (V.map byte ys) cs
    s = if mask a then 1 else 0
    z = EE.size (V.map mask ys)

  module Outer (t k : ℕ) where
    open S.Code t k using (p; n; roots)
    module Code (g : Vec Byte p) (root : ∀ i → RS.eval (g V.∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽)
      (ds : Distinct (S.powers n 1𝔽)) (nz : ∀ i → lookup (S.powers n 1𝔽) i ≢ 0𝔽) where
      module G = SD.Code.Geometry t k ds nz g root
      module Search = BMD.Search (RS.encode g) (suc p) (λ a b h → G.close-codewords a b (N.≤-pred h))
                                (messages k) complete

      decode : Vec Block n → Maybe (Vec Byte k)
      decode ys = Search.decode (V.map mask partials) (V.map byte partials)
        where partials = V.map decide ys

      correct : ∀ m es → bound es < suc p → decode (V.zipWith add es (RS.encode g m)) ≡ just m
      correct m es lt = Search.complete _ _ m (N.≤-<-trans (budget≤ es (RS.encode g m)) lt)

      -- Both sides are masses under the same finite joint noise law.
      -- Dividing by its positive total gives the probability inequality.
      module Law {Ω : Set} (samples : List Ω) (mass : Ω → ℕ) (noise : Ω → Vec Block n) where
        loss : Vec Byte k → Ω → ℕ
        loss m i = failure-mass (mass i) m (decode (V.zipWith add (noise i) (RS.encode g m)))

        unsafe : Ω → ℕ
        unsafe i = tail-mass (mass i) (bound (noise i)) (suc p)

        worst-message : ∀ m → total (loss m) samples ≤ total unsafe samples
        worst-message m = total-mono {u = loss m} {v = unsafe}
          (λ i → pointwise (mass i) m _ (bound (noise i)) (suc p) (correct m (noise i))) samples


-- Positive thresholds count from one.
module Blocks (copies thresholdPred : ℕ) = Threshold copies (suc thresholdPred)
