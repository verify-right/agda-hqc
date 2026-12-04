{-# OPTIONS --safe --without-K #-}
-- Weighted failure mass over finitely many outcomes with natural-number
-- weights, with arbitrary dependence among the sampled inputs. A positive
-- total mass permits division on both sides. The mass of an event is the
-- weight Pr of agda-probability's Probability.Counting.
module HQC.Failure where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Fin.Base as F using (Fin)
open import Data.Nat.Base using (ℕ; _≤_; _+_; zero)
open import Data.Vec.Base using (Vec; []; _∷_; head; tail; lookup)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
open import Probability.Counting using (Pr; Pr-mono; nonneg; E; markov; indicator; sum; E-+; E-cong; E-scale)

mass : ∀ {n} → (Fin n → ℕ) → (Fin n → Bool) → ℕ
mass = Pr

mass-mono : ∀ {n} w (f b : Fin n → Bool) →
  (∀ i → b i ≡ false → f i ≡ false) → mass w f ≤ mass w b
mass-mono w f b h = Pr-mono (nonneg w) included
  where
  included : ∀ i → f i ≡ true → b i ≡ true
  included i fi with b i in bi
  ... | true = refl
  ... | false with () ← trans (sym fi) (h i bi)

failure-bound : ∀ {M : Set} {n} (equal : M → M → Bool) (same : ∀ m → equal m m ≡ true)
  (sent got : Fin n → M) (w : Fin n → ℕ) (bad : Fin n → Bool) →
  (∀ i → bad i ≡ false → got i ≡ sent i) →
  mass w (λ i → not (equal (got i) (sent i))) ≤ mass w bad
failure-bound equal same sent got w bad recovers = mass-mono w _ bad λ i good →
  cong not (trans (cong (λ m → equal m (sent i)) (recovers i good)) (same (sent i)))

------------------------------------------------------------------------
-- Composition through a threshold decoder, without independence.

open import Data.Nat.Base using (suc; _*_; z≤n)
import Data.Nat.Properties as N
open import Data.Nat.Base using (_<ᵇ_)
open import Data.Bool.Base using (T)
import Relation.Binary.PropositionalEquality as Rel
open import Probability.FixedWeight using (choose)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM
open import Probability.Counting using (ordered)
module FB = FM.Bounds ordered

-- Over ℕ, k·1 = k.
ofℕ-count : ∀ k → FM.ofℕ k ≡ k
ofℕ-count zero = refl
ofℕ-count (suc k) = cong suc (ofℕ-count k)

open import Relation.Nullary.Decidable using (Dec; does; yes; no)
open import Relation.Nullary.Negation using (¬_)

-- Markov: (t + 1)·Pr[X > t] ≤ E[X] for any count X.
threshold-bound : ∀ {z} (w : Fin z → ℕ) (X : Fin z → ℕ) t →
  suc t * mass w (λ i → not (does (X i N.≤? t))) ≤ E w X
threshold-bound w X t = markov X _ (suc t) (nonneg w) (λ _ → z≤n) above
  where
  refute : ∀ {P : Set} (d : Dec P) → not (does d) ≡ true → ¬ P
  refute (no ¬p) _ = ¬p
  above : ∀ i → not (does (X i N.≤? t)) ≡ true → suc t ≤ X i
  above i e = N.≰⇒> (refute (X i N.≤? t) e)

module Symbols {A : Set} (_≟_ : DecidableEquality A) where
  open import Coding.HammingDistance _≟_ using (miss; distance)

  wrong : A → A → Bool
  wrong x y = not (does (x ≟ y))

  -- Expected Hamming distance is the sum of per-symbol error masses.
  expected-distance : ∀ {z n} (w : Fin z → ℕ) (u v : Fin z → Vec A n) →
    E w (λ i → distance (u i) (v i)) ≡ sum {n} (λ j → mass w (λ i → wrong (lookup (u i) j) (lookup (v i) j)))
  expected-distance {n = zero} w u v = trans (E-cong {w = w} {v = w} {f = λ i → distance (u i) (v i)} {g = λ _ → 0 * 0} (λ _ → refl) (λ i → empty (u i) (v i))) (E-scale w 0 (λ _ → 0))
    where
    empty : (x y : Vec A 0) → distance x y ≡ 0
    empty [] [] = refl
  expected-distance {n = suc n} w u v =
    trans (E-cong {w = w} {v = w} {f = λ i → distance (u i) (v i)} (λ _ → refl) (λ i → split (u i) (v i)))
      (trans (E-+ w (λ i → miss (head (u i)) (head (v i))) (λ i → distance (tail (u i)) (tail (v i)))) (cong₂ _+_ (E-cong {w = w} {v = w} (λ _ → refl) (λ i → indicator-miss (u i) (v i)))
        (trans (expected-distance w (λ i → tail (u i)) (λ i → tail (v i)))
          (sum-cong (λ j → E-cong {w = w} {v = w} (λ _ → refl) (λ i → cong indicator
            (cong₂ wrong (lookup-tail (u i) j) (lookup-tail (v i) j))))))))
    where
    split : (x y : Vec A (suc n)) → distance x y ≡ miss (head x) (head y) + distance (tail x) (tail y)
    split (a ∷ x) (b ∷ y) = refl
    indicator-miss : (x y : Vec A (suc n)) → miss (head x) (head y) ≡ indicator (wrong (lookup x F.zero) (lookup y F.zero))
    indicator-miss (a ∷ x) (b ∷ y) with a ≟ b
    ... | yes _ = refl
    ... | no _ = refl
    lookup-tail : (x : Vec A (suc n)) (j : Fin n) → lookup (tail x) j ≡ lookup x (F.suc j)
    lookup-tail (a ∷ x) j = refl
    sum-cong : ∀ {m} {f g : Fin m → ℕ} → (∀ j → f j ≡ g j) → sum f ≡ sum g
    sum-cong {zero} e = refl
    sum-cong {suc m} e = cong₂ _+_ (e F.zero) (sum-cong (λ j → e (F.suc j)))

  -- Hamming distance counts the wrong positions.
  distance-count : ∀ {n} (u v : Vec A n) → distance u v ≡ FM.count (λ j → wrong (lookup u j) (lookup v j))
  distance-count [] [] = refl
  distance-count (a ∷ u) (b ∷ v) with a ≟ b
  ... | yes _ = distance-count u v
  ... | no _ = cong suc (distance-count u v)

  -- If a decoder recovers whenever at most t symbols are wrong, then
  -- (t + 1)·Pr[failure] ≤ Σⱼ Pr[symbol j wrong].
  decoder-markov : ∀ {M : Set} {z n} (equal : M → M → Bool) (same : ∀ m → equal m m ≡ true)
    (sent got : Fin z → M) (w : Fin z → ℕ) (received codeword : Fin z → Vec A n) t →
    (∀ i → distance (received i) (codeword i) ≤ t → got i ≡ sent i) →
    suc t * mass w (λ i → not (equal (got i) (sent i)))
      ≤ sum {n} (λ j → mass w (λ i → wrong (lookup (received i) j) (lookup (codeword i) j)))
  decoder-markov equal same sent got w received codeword t recovers =
    N.≤-trans (N.*-monoʳ-≤ (suc t) (failure-bound equal same sent got w _ inside))
      (N.≤-trans (threshold-bound w X t) (N.≤-reflexive (expected-distance w received codeword)))
    where
    X = λ i → distance (received i) (codeword i)
    inside : ∀ i → not (does (X i N.≤? t)) ≡ false → got i ≡ sent i
    inside i e = recovers i (holds (X i N.≤? t) e)
      where
      holds : ∀ {P : Set} (d : Dec P) → not (does d) ≡ false → P
      holds (yes p) _ = p

  -- If a decoder recovers whenever at most t symbols are wrong, then for
  -- every k (Markov's inequality for C(#wrong, k)):
  --   C(t + 1, k)·Pr[failure] ≤ Σ_{|S| = k} Pr[every symbol in S wrong].
  -- k = 1 is `decoder-markov`. Symbols may depend on each other.
  decoder-factorial : ∀ {M : Set} {z n} (equal : M → M → Bool) (same : ∀ m → equal m m ≡ true)
    (sent got : Fin z → M) (w : Fin z → ℕ) (received codeword : Fin z → Vec A n) t →
    (∀ i → distance (received i) (codeword i) ≤ t → got i ≡ sent i) → ∀ k →
    choose (suc t) k * mass w (λ i → not (equal (got i) (sent i)))
      ≤ FM.conjunction-sum w k (λ j i → wrong (lookup (received i) j) (lookup (codeword i) j)) (λ _ → true)
  decoder-factorial equal same sent got w received codeword t recovers k =
    N.≤-trans (N.*-monoʳ-≤ (choose (suc t) k) (failure-bound equal same sent got w bad inside))
      (Rel.subst (λ c → c * mass w bad ≤ FM.conjunction-sum w k W (λ _ → true)) (ofℕ-count (choose (suc t) k))
        (FB.factorial-markov (nonneg w) W t k))
    where
    W = λ j i → wrong (lookup (received i) j) (lookup (codeword i) j)
    bad = λ i → t <ᵇ FM.count (λ j → W j i)
    inside : ∀ i → bad i ≡ false → got i ≡ sent i
    inside i e = recovers i (Rel.subst (_≤ t) (sym (distance-count (received i) (codeword i)))
      (N.≮⇒≥ (λ lt → Rel.subst T e (N.<⇒<ᵇ lt))))
