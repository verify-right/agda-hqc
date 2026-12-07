{-# OPTIONS --safe --without-K #-}
-- Transfer a two-key autocorrelation event through finite key sampling.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.AutocorrelationSampler (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (zero; _+_; _*_; _^_; _≤_; _≡ᵇ_; z≤n)
open import Data.Bool.Base using (Bool; false; true; _∧_; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; weight-cong; choose; vectors; count-total; fixed-weight-count; total-cong)
import Probability.Games as G
import Probability.WordSums as WS
open import Probability.RejectionSampling using (ind)
open import Probability.RejectionLaw using (Σw-scale)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
import HQC.KeygenSampler as KS
import Fourier.CyclicGroup (suc k) as Cyclic
open import HQC.Runs (suc k) using (n; autocorrelation)
import HQC.AutocorrelationTail as AT
open AT k prime using (module ShiftUnion)
open import Data.Nat.Combinatorics using (_C_)

-- Combine one strict and one weak rare-event certificate of the same size.
two-budgets : ∀ sample exhausted streams scale →
  sample * (2 * scale) Data.Nat.Base.< streams →
  (2 * scale) * exhausted ≤ streams →
  (sample + exhausted) * scale Data.Nat.Base.< streams
two-budgets sample exhausted streams scale bad-bound fuel-bound =
  N.*-cancelˡ-< 2 ((sample + exhausted) * scale) streams
    (Relation.Binary.PropositionalEquality.subst₂ Data.Nat.Base._<_ (left sample exhausted scale) (right streams)
      (N.+-mono-<-≤ bad-bound fuel-bound))
  where
  left : ∀ a b c → a * (2 * c) + (2 * c) * b ≡ 2 * ((a + b) * c)
  left = solve-∀
  right : ∀ x → x + x ≡ 2 * x
  right = solve-∀

module Event (w threshold : ℕ) where
  module U = ShiftUnion w threshold
  bad : Vector n → Bool
  bad = U.any-of (U.events U.nonzero-shifts)

  private
    autocorrelation-cong : ∀ d {x y : Vector n} → x ≗ y → autocorrelation d x ≡ autocorrelation d y
    autocorrelation-cong d eq = weight-cong (λ i → cong₂ _∧_ (eq i) (eq (Cyclic._⊕_ i d)))

    event-cong : ∀ d {x y : Vector n} → x ≗ y → U.event d x ≡ U.event d y
    event-cong d eq = cong (threshold Data.Nat.Base.≤ᵇ_) (autocorrelation-cong d eq)

    union-cong : ∀ ds {x y : Vector n} → x ≗ y → U.any-of (U.events ds) x ≡ U.any-of (U.events ds) y
    union-cong [] eq = refl
    union-cong (d ∷ ds) eq = cong₂ _∨_ (event-cong d eq) (union-cong ds eq)

  bad-cong : ∀ {x y : Vector n} → x ≗ y → bad x ≡ bad y
  bad-cong = union-cong U.nonzero-shifts

  bad-pair : Vector n → Vector n → ℕ
  bad-pair y x = ind (bad y ∨ bad x)

  private
    shell : Vector n → ℕ
    shell x = ind (weight x ≡ᵇ w)
    hit : Vector n → ℕ
    hit x = shell x * ind (bad x)
    size = WS.sum shell
    hits = WS.sum hit

    sum-mono : ∀ {m} {f g : Vector m → ℕ} → (∀ v → f v ≤ g v) → WS.sum f ≤ WS.sum g
    sum-mono {zero} le = le _
    sum-mono {suc m} le = N.+-mono-≤ (sum-mono (λ v → le (Probability.FixedWeight.cons false v)))
      (sum-mono (λ v → le (Probability.FixedWeight.cons true v)))

    point : ∀ p q a b → ind (p ∧ q) * ind (a ∨ b) ≤
      (ind p * ind a) * ind q + ind p * (ind q * ind b)
    point false q a b = z≤n
    point true false a b = z≤n
    point true true false false = z≤n
    point true true false true = N.≤-refl
    point true true true false = N.≤-refl
    point true true true true = N.m≤m+n 1 1

    pair-sum = WS.sum (λ y → WS.sum (λ x → ind ((weight y ≡ᵇ w) ∧ (weight x ≡ᵇ w)) * bad-pair y x))

    upper-expanded : pair-sum ≤ WS.sum (λ y → WS.sum (λ x → hit y * shell x + shell y * hit x))
    upper-expanded = sum-mono (λ y → sum-mono (λ x → point (weight y ≡ᵇ w) (weight x ≡ᵇ w) (bad y) (bad x)))

    sum-right : ∀ (f : Vector n → ℕ) c → WS.sum (λ x → f x * c) ≡ WS.sum f * c
    sum-right f c = trans (WS.sum-cong (λ x → N.*-comm (f x) c))
      (trans (Σw-scale c f) (N.*-comm c (WS.sum f)))

    expanded : WS.sum (λ y → WS.sum (λ x → hit y * shell x + shell y * hit x)) ≡ 2 * hits * size
    expanded = trans (WS.sum-cong (λ y → trans (WS.sum-+ (λ x → hit y * shell x) (λ x → shell y * hit x))
      (cong₂ _+_ (Σw-scale (hit y) shell) (Σw-scale (shell y) hit))))
      (trans (WS.sum-+ (λ y → hit y * size) (λ y → shell y * hits))
        (trans (cong₂ _+_ (sum-right hit size) (sum-right shell hits)) (finish hits size)))
      where
      finish : ∀ a b → a * b + b * a ≡ 2 * a * b
      finish = solve-∀

    size-eq : size ≡ choose n w
    size-eq = trans (sym (WS.total-vectors shell))
      (trans (sym (count-total (λ x → weight x ≡ᵇ w) (vectors n))) (fixed-weight-count n w))

    hits-eq : hits ≡ U.Pr bad
    hits-eq = sym (trans (total-cong pointwise (vectors n)) (WS.total-vectors hit))
      where
      pointwise : ∀ x → U.weights x * G.[ bad x ] ≡ hit x
      pointwise x with bad x
      ... | false = refl
      ... | true = refl

    pair-card : WS.sum {n} (λ y → WS.sum {n} (λ x → ind ((weight y ≡ᵇ w) ∧ (weight x ≡ᵇ w)))) ≡
      choose n w * choose n w
    pair-card = trans (WS.sum-cong {n} (λ y → trans (WS.sum-cong {n} (λ x → factor (weight y ≡ᵇ w) (weight x ≡ᵇ w)))
      (Σw-scale (shell y) shell)))
      (trans (sum-right shell size) (cong₂ _*_ size-eq size-eq))
      where
      factor : ∀ a b → ind (a ∧ b) ≡ ind a * ind b
      factor false b = refl
      factor true false = refl
      factor true true = refl

  -- The fixed-weight pair event is bounded by the two marginal counts.
  pair-upper : pair-sum ≤ 2 * hits * size
  pair-upper = N.≤-trans upper-expanded (N.≤-reflexive expanded)

  pair-upper-count : pair-sum ≤ 2 * U.Pr bad * choose n w
  pair-upper-count = Relation.Binary.PropositionalEquality.subst (pair-sum ≤_)
    (cong₂ (λ a b → 2 * a * b) hits-eq size-eq) pair-upper

  module Sampler (k₀ T R : ℕ) (exact : T ≡ k₀ * n) where
    module C = KS.Candidates n k₀ T R exact

    private
      ext : C.L.Extensional₂ bad-pair
      ext = (λ x {y} {y′} eq → cong (λ z → ind (z ∨ bad x)) (bad-cong eq)) ,
            (λ y {x} {x′} eq → cong (λ z → ind (bad y ∨ z)) (bad-cong eq))
        where open import Data.Product.Base using (_,_)

    -- Exhausted streams contribute zero; bound their mass separately.
    transfer : ∀ F →
      C.L.pairs w w * C.ΣV F (λ ws → C.L.value bad-pair (C.keygen F w ws)) ≤
      C.N ^ F * WS.sum (λ y → WS.sum (λ x → ind (C.L.ok w w y x) * bad-pair y x))
    transfer F = C.key-transfer F w bad-pair ext

    transfer-bounded : ∀ F →
      C.L.pairs w w * C.ΣV F (λ ws → C.L.value bad-pair (C.keygen F w ws)) ≤
      C.N ^ F * (2 * U.Pr bad * choose n w)
    transfer-bounded F = N.≤-trans (transfer F) (N.*-monoʳ-≤ (C.N ^ F) pair-upper-count)

    pair-cardinality : C.L.pairs w w ≡ choose n w * choose n w
    pair-cardinality = pair-card

    -- Cancel the positive shell size in the pair-transfer inequality.
    transfer-cancelled : ∀ F → w ≤ n →
      choose n w * C.ΣV F (λ ws → C.L.value bad-pair (C.keygen F w ws)) ≤
      C.N ^ F * (2 * U.Pr bad)
    transfer-cancelled F valid = N.*-cancelˡ-≤ (choose n w)
      {{Data.Nat.Base.>-nonZero (choose-positive n w valid)}}
      (Relation.Binary.PropositionalEquality.subst₂ _≤_
        (left (choose n w) sample) (right streams (U.Pr bad) (choose n w)) bound)
      where
      open import Probability.HypergeometricInverse using (choose-positive)
      sample = C.ΣV F (λ ws → C.L.value bad-pair (C.keygen F w ws))
      streams = C.N ^ F
      bound : (choose n w * choose n w) * sample ≤ streams * (2 * U.Pr bad * choose n w)
      bound = Relation.Binary.PropositionalEquality.subst (λ z → z * sample ≤ streams * (2 * U.Pr bad * choose n w))
        pair-cardinality (transfer-bounded F)
      left : ∀ a b → (a * a) * b ≡ a * (a * b)
      left = solve-∀
      right : ∀ a b c → a * (2 * b * c) ≡ c * (a * (2 * b))
      right = solve-∀

    private
      -- Compose a sampler count bound and a strict integer certificate.
      certify : ∀ shell-size sample streams hits scale →
        .{{Data.Nat.Base.NonZero streams}} →
        shell-size * sample ≤ streams * (2 * hits) →
        (2 * hits) * scale Data.Nat.Base.< shell-size →
        sample * scale Data.Nat.Base.< streams
      certify shell-size sample streams hits scale {{nz}} transfer′ numeric =
        N.*-cancelˡ-< shell-size (sample * scale) streams
          (N.≤-<-trans scaled-transfer scaled-certificate)
        where
        left : ∀ a b c → (a * b) * c ≡ a * (b * c)
        left = solve-∀
        right : ∀ a b c → (a * b) * c ≡ a * (b * c)
        right = solve-∀
        scaled-transfer : shell-size * (sample * scale) ≤ streams * ((2 * hits) * scale)
        scaled-transfer = Relation.Binary.PropositionalEquality.subst₂ _≤_
          (left shell-size sample scale) (right streams (2 * hits) scale)
          (N.*-monoˡ-≤ scale transfer′)
        scaled-certificate : streams * ((2 * hits) * scale) Data.Nat.Base.< shell-size * streams
        scaled-certificate = Relation.Binary.PropositionalEquality.subst
          (streams * ((2 * hits) * scale) Data.Nat.Base.<_)
          (N.*-comm streams shell-size) (N.*-monoʳ-< streams {{nz}} numeric)

    transfer-certificate : ∀ F → w ≤ n → .{{Data.Nat.Base.NonZero C.N}} → ∀ scale →
      (2 * U.Pr bad) * scale Data.Nat.Base.< choose n w →
      C.ΣV F (λ ws → C.L.value bad-pair (C.keygen F w ws)) * scale Data.Nat.Base.< C.N ^ F
    transfer-certificate F valid {{nz}} scale numeric =
      certify (choose n w) (C.ΣV F (λ ws → C.L.value bad-pair (C.keygen F w ws))) (C.N ^ F)
        (U.Pr bad) scale {{N.m^n≢0 C.N F {{nz}}}} (transfer-cancelled F valid) numeric

-- Connect the opaque run-tail count to the sampler transfer before
-- specializing the cycle length.
module DivisionSampler (w′ r threshold : ℕ) (split : k ≡ w′ + r)
  (proper : suc w′ Data.Nat.Base.< n) where
  module E = Event (suc w′) threshold
  module Tail = AT k prime
  module D = Tail.DivisionFree w′ r threshold split proper

  module Sampler (k₀ T R : ℕ) (exact : T ≡ k₀ * n) where
    module S = E.Sampler k₀ T R exact

    transfer-opaque : ∀ F → .{{Data.Nat.Base.NonZero S.C.N}} → ∀ scale →
      (2 * D.all-shifts-count) * scale Data.Nat.Base.< (n C suc w′) →
      S.C.ΣV F (λ ws → S.C.L.value E.bad-pair (S.C.keygen F (suc w′) ws)) * scale Data.Nat.Base.< S.C.N ^ F
    transfer-opaque F {{nz}} scale numeric = S.transfer-certificate F (N.<⇒≤ proper) {{nz}} scale
      (Relation.Binary.PropositionalEquality.subst
        (λ z → (2 * z) * scale Data.Nat.Base.< choose n (suc w′)) D.all-shifts-count-def
        (Relation.Binary.PropositionalEquality.subst ((2 * D.all-shifts-count) * scale Data.Nat.Base.<_)
          (sym (Probability.FixedWeight.choose≡C n (suc w′))) numeric))

    module Certified (scale : ℕ)
      (numeric : (2 * D.all-shifts-count) * scale Data.Nat.Base.< (n C suc w′)) where
      bound : ∀ F → .{{Data.Nat.Base.NonZero S.C.N}} →
        S.C.ΣV F (λ ws → S.C.L.value E.bad-pair (S.C.keygen F (suc w′) ws)) * scale Data.Nat.Base.< S.C.N ^ F
      bound F {{nz}} = transfer-opaque F {{nz}} scale numeric

      module WithFuel (half F exhausted : ℕ) (scale-eq : scale ≡ 2 * half)
        (fuel-bound : scale * exhausted ≤ S.C.N ^ F) where
        combined : .{{Data.Nat.Base.NonZero S.C.N}} →
          (S.C.ΣV F (λ ws → S.C.L.value E.bad-pair (S.C.keygen F (suc w′) ws)) + exhausted) * half
            Data.Nat.Base.< S.C.N ^ F
        combined {{nz}} = two-budgets (S.C.ΣV F (λ ws → S.C.L.value E.bad-pair (S.C.keygen F (suc w′) ws))) exhausted (S.C.N ^ F) half
          (Relation.Binary.PropositionalEquality.subst
            (λ z → S.C.ΣV F (λ ws → S.C.L.value E.bad-pair (S.C.keygen F (suc w′) ws)) * z Data.Nat.Base.< S.C.N ^ F)
            scale-eq (bound F {{nz}}))
          (Relation.Binary.PropositionalEquality.subst (λ z → z * exhausted ≤ S.C.N ^ F) scale-eq fuel-bound)
