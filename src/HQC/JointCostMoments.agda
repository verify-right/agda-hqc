{-# OPTIONS --safe --without-K #-}
-- Factorial moments for two Boolean costs on each block.
module HQC.JointCostMoments where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as N
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (choose)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
import Probability.Weights N.+-*-commutativeSemiring as W

-- Concatenate event families, retaining repeated events as distinct slots.
append : ∀ {A : Set} {m n} → (Fin m → A) → (Fin n → A) → Fin (m + n) → A
append {m = zero} a b j = b j
append {m = suc m} a b zero = a zero
append {m = suc m} a b (suc j) = append (λ i → a (suc i)) b j

count-append : ∀ {m n} (a : Fin m → Bool) (b : Fin n → Bool) →
  FM.count (append a b) ≡ FM.count a + FM.count b
count-append {zero} a b = refl
count-append {m = suc m} a b with a zero
... | false = count-append (λ i → a (suc i)) b
... | true = cong suc (count-append (λ i → a (suc i)) b)

-- The cost C = count A + count B has a factorial moment equal to the
-- positive sum over joint events from the concatenated families. No
-- independence or containment hypothesis is required; G gates every term.
gated-cost-moment : ∀ {n m} (w : W.Weights n)
  (A B : Fin m → Fin n → Bool) (G : Fin n → Bool) k →
  W.E w (λ ω → (W.indicator (G ω)) * FM.ofℕ (choose (FM.count (λ i → A i ω) + FM.count (λ i → B i ω)) k)) ≡
  FM.conjunction-sum w k (λ i ω → append (λ j → A j ω) (λ j → B j ω) i) G
gated-cost-moment {n} {m} w A B G k = trans (W.E-cong {n} {w = w} {v = w} (λ _ → refl) (λ ω →
  cong ((W.indicator (G ω)) *_) (trans
    (cong (λ z → FM.ofℕ (choose z k)) (sym (count-append (λ i → A i ω) (λ i → B i ω))))
    (FM.choose-count (append (λ i → A i ω) (λ i → B i ω)) k))))
  (FM.conjunction-sum-expectation {n} {J = m + m} w k (λ i ω → append (λ j → A j ω) (λ j → B j ω) i) G)

open import Data.Nat.Base using (_≤_; _<ᵇ_; z≤n)
open import Data.Bool.Base using (_∧_)
import Data.Empty
import Data.Unit.Base
import Relation.Binary.PropositionalEquality
open import Probability.Counting using (ordered; nonneg)
open import Probability.Order N.+-*-commutativeSemiring using (module Properties)
module P = Properties ordered
module FB = FM.Bounds ordered

-- A gated, division-free factorial bound. This is valid for any finite
-- nonnegative counting weights and keeps all joint event dependence.
gated-cost-bound : ∀ {n m} (w : W.Weights n)
  (A B : Fin m → Fin n → Bool) (G : Fin n → Bool) t k →
  FM.ofℕ (choose (suc t) k) * W.Pr w (λ ω → G ω ∧ (t <ᵇ (FM.count (λ i → A i ω) + FM.count (λ i → B i ω)))) ≤
  FM.conjunction-sum w k (λ i ω → append (λ j → A j ω) (λ j → B j ω) i) G
gated-cost-bound {n} w A B G t k = N.≤-trans (P.markov {w = w} f event (FM.ofℕ (choose (suc t) k))
  (nonneg w) (λ _ → z≤n) large)
  (N.≤-reflexive (gated-cost-moment w A B G k))
  where
  cost = λ ω → FM.count (λ i → A i ω) + FM.count (λ i → B i ω)
  event = λ ω → G ω ∧ (t <ᵇ cost ω)
  f = λ ω → W.indicator (G ω) * FM.ofℕ (choose (cost ω) k)
  large : ∀ ω → event ω ≡ true → FM.ofℕ (choose (suc t) k) ≤ f ω
  false≢true : false ≡ true → Data.Empty.⊥
  false≢true ()
  large ω eq with G ω | t <ᵇ cost ω in test
  ... | false | false = Data.Empty.⊥-elim (false≢true eq)
  ... | false | true = Data.Empty.⊥-elim (false≢true eq)
  ... | true | false = Data.Empty.⊥-elim (false≢true eq)
  ... | true | true = N.≤-trans (FB.ofℕ-mono (FM.choose-mono k (N.<ᵇ⇒< t (cost ω) (Relation.Binary.PropositionalEquality.subst Data.Bool.Base.T (sym test) Data.Unit.Base.tt))))
    (N.≤-reflexive (sym (N.*-identityˡ (FM.ofℕ (choose (cost ω) k)))))

-- Monotonicity of the elementary symmetric polynomial in each argument.
elementary-mono : ∀ {m} k (x y : Fin m → ℕ) → (∀ i → x i ≤ y i) →
  FM.elementary k x ≤ FM.elementary k y
elementary-mono zero x y le = N.≤-refl
elementary-mono {zero} (suc k) x y le = N.≤-refl
elementary-mono {suc m} (suc k) x y le = N.+-mono-≤
  (elementary-mono (suc k) (λ i → x (suc i)) (λ i → y (suc i)) (λ i → le (suc i)))
  (N.*-mono-≤ (le zero) (elementary-mono k (λ i → x (suc i)) (λ i → y (suc i)) (λ i → le (suc i))))

private
  append-indicator : ∀ {m n} (a : Fin m → Bool) (b : Fin n → Bool) j →
    W.indicator (append a b j) ≡ append (λ i → W.indicator (a i)) (λ i → W.indicator (b i)) j
  append-indicator {zero} a b j = refl
  append-indicator {suc m} a b zero = refl
  append-indicator {suc m} a b (suc j) = append-indicator (λ i → a (suc i)) b j

  append-mono : ∀ {m n} (x u : Fin m → ℕ) (y v : Fin n → ℕ) →
    (∀ i → x i ≤ u i) → (∀ i → y i ≤ v i) → ∀ j → append x y j ≤ append u v j
  append-mono {zero} x u y v hx hy j = hy j
  append-mono {suc m} x u y v hx hy zero = hx zero
  append-mono {suc m} x u y v hx hy (suc j) = append-mono (λ i → x (suc i)) (λ i → u (suc i)) y v (λ i → hx (suc i)) hy j

-- Replace each Boolean event by any pointwise nonnegative integer
-- majorant. The positive polynomial is evaluated under the actual law.
gated-majorant-bound : ∀ {n m} (w : W.Weights n)
  (A B : Fin m → Fin n → Bool) (G : Fin n → Bool)
  (PA PB : Fin m → Fin n → ℕ) t k →
  (∀ i ω → W.indicator (A i ω) ≤ PA i ω) →
  (∀ i ω → W.indicator (B i ω) ≤ PB i ω) →
  FM.ofℕ (choose (suc t) k) * W.Pr w (λ ω → G ω ∧ (t <ᵇ (FM.count (λ i → A i ω) + FM.count (λ i → B i ω)))) ≤
  W.E w (λ ω → W.indicator (G ω) * FM.elementary k (append (λ i → PA i ω) (λ i → PB i ω)))
gated-majorant-bound {n} {m} w A B G PA PB t k ha hb = N.≤-trans
  (gated-cost-bound w A B G t k)
  (N.≤-trans (N.≤-reflexive (sym (FM.conjunction-sum-expectation {n} {J = m + m} w k events G)))
    (P.E-mono {w = w} (nonneg w) (λ ω → N.*-monoʳ-≤ (W.indicator (G ω))
      (elementary-mono k _ _ (λ j → N.≤-trans
        (N.≤-reflexive (append-indicator (λ i → A i ω) (λ i → B i ω) j))
        (append-mono (λ i → W.indicator (A i ω)) (λ i → PA i ω)
          (λ i → W.indicator (B i ω)) (λ i → PB i ω) (λ i → ha i ω) (λ i → hb i ω) j))))))
  where
  events = λ i ω → append (λ j → A j ω) (λ j → B j ω) i
