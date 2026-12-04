{-# OPTIONS --safe --without-K #-}
-- The second moment of the weight of a cyclic product, for a fixed key.
--
-- For x of length n and r uniform among the C(n, b) words of weight b,
-- let z = x·r (cyclic product over GF(2)) and
--   H(m) = Σ_{j ≤ b, j odd} C(m, j)·C(n − m, b − j)   (`odd-count n m b`),
-- the number of weight-b words with odd overlap with a word of weight m.
-- With c_d(x) = |{t : x_t ≠ x_{t+d}}| (`changes`),
--
--   2·Σ_{|r|=b} |z|² + n·Σ_d H(c_d(x)) = 2n²·H(|x|)          (`second-moment`).
--
-- Proof: |z|² = Σ_{i,j} [z_i ∧ z_j]; 2[z_i ∧ z_j] + [z_i ⊕ z_j] = [z_i] + [z_j];
-- z_i is the parity of |(x∘σᵢ) ∧ r| (`ErrorCoordinates.coordinate`), so
-- #{r : z_i} = H(|x|) and #{r : z_i ⊕ z_j} = H(|x∘σᵢ ⊕ x∘σⱼ|) = H(c_{j−i}(x));
-- finally j ↦ j − i reindexes the inner sum.
-- Dividing by C(n, b): E|z|² = n²·p − (n/2)·Σ_d H(c_d(x))/C(n, b), with
-- p = H(|x|)/C(n, b) = P(z_i = 1).
open import Data.Nat.Base using (ℕ; suc)
module HQC.SecondMoment (predN : ℕ) where

open import Data.Nat.Base using (zero; _+_; _*_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; _xor_; if_then_else_)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Permutation as P
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Probability.FixedWeight using (Vector; weight; common; vectors; count; total; weight-cong; weight-permute; count-cong; count-total; total-cong; total-+)
open import Probability.WordMoments using (odd-count; odd-overlap′; odd-common-xor; pair-count; weight-square; total-sum; sum-constant)
import Algebra.Properties.Semiring.Sum NP.+-*-semiring as Σ
open Σ using (sum)
import Fourier.CyclicGroup predN as Cyclic
open Cyclic using (_⊕_; neg)
open import HQC.ErrorCoordinates predN using (reflect; coordinate)
open import Coding.Binary using (R)
import Coding.CommutingShifts R as Shifts
module Shift = Shifts.GroupAction Cyclic.cyclic
import Fourier.Enumeration as Enumeration
import Algebra.Properties.AbelianGroup as AG
open import Algebra.Bundles using (AbelianGroup)

n = suc predN

-- c_d(x) = |{t : x_t ≠ x_{t+d}}|.
changes : Fin n → Vector n → ℕ
changes d x = weight (λ t → x t xor x (t ⊕ d))

private
  group : AbelianGroup _ _
  group = record { Carrier = Fin n ; _≈_ = _≡_ ; _∙_ = _⊕_ ; ε = F.zero ; _⁻¹ = neg
    ; isAbelianGroup = Enumeration.Group.laws Cyclic.cyclic }
  open AbelianGroup group using (assoc; inverseˡ; inverseʳ; identityʳ; identityˡ)
  open AG group using (⁻¹-involutive; ⁻¹-∙-comm)

  z : Vector n → Vector n → Vector n
  z x r = Shift.F.act x r

  -- Row i of the circulant matrix of x: k ↦ x(i − k).
  row : Vector n → Fin n → Vector n
  row x i k = x (Shift.shift k i)

  -- i − (i − t) = t and j − (i − t) = t + (j − i).
  back : ∀ i t → Shift.shift (Shift.shift t i) i ≡ t
  back i t = begin
    neg (neg t ⊕ i) ⊕ i ≡⟨ cong (_⊕ i) (sym (⁻¹-∙-comm (neg t) i)) ⟩
    (neg (neg t) ⊕ neg i) ⊕ i ≡⟨ assoc (neg (neg t)) (neg i) i ⟩
    neg (neg t) ⊕ (neg i ⊕ i) ≡⟨ cong₂ _⊕_ (⁻¹-involutive t) (inverseˡ i) ⟩
    t ⊕ F.zero ≡⟨ identityʳ t ⟩
    t ∎
    where open Relation.Binary.PropositionalEquality.≡-Reasoning
          import Relation.Binary.PropositionalEquality

  across : ∀ i j t → Shift.shift (Shift.shift t i) j ≡ t ⊕ (neg i ⊕ j)
  across i j t = begin
    neg (neg t ⊕ i) ⊕ j ≡⟨ cong (_⊕ j) (sym (⁻¹-∙-comm (neg t) i)) ⟩
    (neg (neg t) ⊕ neg i) ⊕ j ≡⟨ assoc (neg (neg t)) (neg i) j ⟩
    neg (neg t) ⊕ (neg i ⊕ j) ≡⟨ cong (_⊕ (neg i ⊕ j)) (⁻¹-involutive t) ⟩
    t ⊕ (neg i ⊕ j) ∎
    where open Relation.Binary.PropositionalEquality.≡-Reasoning
          import Relation.Binary.PropositionalEquality

-- |x∘σᵢ ⊕ x∘σⱼ| = c_{j−i}(x).
row-changes : ∀ x i j → weight (λ k → row x i k xor row x j k) ≡ changes (neg i ⊕ j) x
row-changes x i j = trans (sym (weight-permute (reflect i) (λ k → row x i k xor row x j k)))
  (weight-cong (λ t → cong₂ _xor_ (cong x (back i t)) (cong x (across i j t))))

-- #{r : |r| = b, z_i = 1} = H(|x|).
single : ∀ x b i → count (λ r → (weight r ≡ᵇ b) ∧ z x r i) (vectors n) ≡ odd-count n (weight x) b
single x b i = trans (count-cong (λ r → cong ((weight r ≡ᵇ b) ∧_) (coordinate x r i)) (vectors n))
  (trans (odd-overlap′ (row x i) b) (cong (λ m → odd-count n m b) (weight-permute (reflect i) x)))

-- #{r : |r| = b, z_i ⊕ z_j = 1} = H(c_{j−i}(x)).
pair : ∀ x b i j → count (λ r → (weight r ≡ᵇ b) ∧ (z x r i xor z x r j)) (vectors n) ≡ odd-count n (changes (neg i ⊕ j) x) b
pair x b i j = trans (count-cong (λ r → cong ((weight r ≡ᵇ b) ∧_)
    (trans (cong₂ _xor_ (coordinate x r i) (coordinate x r j)) (odd-common-xor (row x i) (row x j) r))) (vectors n))
  (trans (odd-overlap′ (λ k → row x i k xor row x j k) b) (cong (λ m → odd-count n m b) (row-changes x i j)))

private
  -- j ↦ j − i.
  translate : Fin n → P.Permutation n n
  translate i = P.permutation (λ j → neg i ⊕ j) (λ d → i ⊕ d) (λ d → there i d) (λ j → back′ i j)
    where
    there : ∀ i d → neg i ⊕ (i ⊕ d) ≡ d
    there i d = trans (sym (assoc (neg i) i d)) (trans (cong (_⊕ d) (inverseˡ i)) (identityˡ d))
    back′ : ∀ i j → i ⊕ (neg i ⊕ j) ≡ j
    back′ i j = trans (sym (assoc i (neg i) j)) (trans (cong (_⊕ j) (inverseʳ i)) (identityˡ j))

  reindex : ∀ (g : Fin n → ℕ) i → sum (λ j → g (neg i ⊕ j)) ≡ sum g
  reindex g i = sym (Σ.sum-permute g (translate i))

  -- Σ_i Σ_j f i j distributes over +, and constants factor out.
  double-+ : ∀ (f g : Fin n → Fin n → ℕ) → sum (λ i → sum (λ j → f i j + g i j)) ≡ sum (λ i → sum (f i)) + sum (λ i → sum (g i))
  double-+ f g = trans (Σ.sum-cong-≗ (λ i → Σ.∑-distrib-+ (f i) (g i))) (Σ.∑-distrib-+ (λ i → sum (f i)) (λ i → sum (g i)))

  double-scale : ∀ c (f : Fin n → Fin n → ℕ) → c * sum (λ i → sum (f i)) ≡ sum (λ i → sum (λ j → c * f i j))
  double-scale c f = trans (Σ.*-distribˡ-sum c (λ i → sum (f i))) (Σ.sum-cong-≗ (λ i → Σ.*-distribˡ-sum c (f i)))

  -- Σ_{|r|=b} |z|² = Σ_i Σ_j #{r : |r| = b, z_i ∧ z_j}.
  square-pairs : ∀ x b →
    total (λ r → if weight r ≡ᵇ b then weight (z x r) * weight (z x r) else 0) (vectors n)
      ≡ sum (λ i → sum (λ j → count (λ r → (weight r ≡ᵇ b) ∧ (z x r i ∧ z x r j)) (vectors n)))
  square-pairs x b = trans (total-cong (λ r → pointwise (weight r ≡ᵇ b) r) (vectors n))
    (trans (total-sum (λ r i → sum {n} (λ j → if (weight r ≡ᵇ b) ∧ (z x r i ∧ z x r j) then 1 else 0)) (vectors n))
      (Σ.sum-cong-≗ (λ i → trans (total-sum (λ r j → if (weight r ≡ᵇ b) ∧ (z x r i ∧ z x r j) then 1 else 0) (vectors n))
        (Σ.sum-cong-≗ (λ j → sym (count-total (λ r → (weight r ≡ᵇ b) ∧ (z x r i ∧ z x r j)) (vectors n)))))))
    where
    pointwise : ∀ c r → (if c then weight (z x r) * weight (z x r) else 0)
                      ≡ sum {n} (λ i → sum {n} (λ j → if c ∧ (z x r i ∧ z x r j) then 1 else 0))
    pointwise true r = weight-square (z x r)
    pointwise false r = sym (trans (Σ.sum-cong-≗ {n} (λ i → sum-constant n 0)) (trans (sum-constant n (n * 0)) (zeros′ n)))
      where
      zeros′ : ∀ m → m * (n * 0) ≡ 0
      zeros′ m = trans (cong (m *_) (NP.*-zeroʳ n)) (NP.*-zeroʳ m)

-- 2·Σ_{|r|=b} |x·r|² + n·Σ_d H(c_d(x)) = 2n²·H(|x|).
second-moment : ∀ x b →
  2 * total (λ r → if weight r ≡ᵇ b then weight (z x r) * weight (z x r) else 0) (vectors n)
    + n * sum (λ d → odd-count n (changes d x) b)
  ≡ 2 * (n * (n * odd-count n (weight x) b))
second-moment x b = begin
  2 * S + n * sum G
    ≡⟨ cong₂ _+_ (cong (2 *_) (square-pairs x b)) (sym (pairs-sum)) ⟩
  2 * sum (λ i → sum (Q i)) + sum (λ i → sum (Pr i))
    ≡⟨ cong (_+ sum (λ i → sum (Pr i))) (double-scale 2 Q) ⟩
  sum (λ i → sum (λ j → 2 * Q i j)) + sum (λ i → sum (Pr i))
    ≡⟨ sym (double-+ (λ i j → 2 * Q i j) Pr) ⟩
  sum (λ i → sum (λ j → 2 * Q i j + Pr i j))
    ≡⟨ Σ.sum-cong-≗ {n} (λ i → Σ.sum-cong-≗ {n} (λ j → each i j)) ⟩
  sum {n} (λ i → sum {n} (λ j → h + h))
    ≡⟨ trans (Σ.sum-cong-≗ {n} (λ i → sum-constant n (h + h))) (sum-constant n (n * (h + h))) ⟩
  n * (n * (h + h))
    ≡⟨ tidy n h ⟩
  2 * (n * (n * h)) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  c = λ r → weight r ≡ᵇ b
  S = total (λ r → if weight r ≡ᵇ b then weight (z x r) * weight (z x r) else 0) (vectors n)
  G = λ d → odd-count n (changes d x) b
  h = odd-count n (weight x) b
  Q Pr : Fin n → Fin n → ℕ
  Q i j = count (λ r → c r ∧ (z x r i ∧ z x r j)) (vectors n)
  Pr i j = count (λ r → c r ∧ (z x r i xor z x r j)) (vectors n)
  each : ∀ i j → 2 * Q i j + Pr i j ≡ h + h
  each i j = trans (pair-count c (λ r → z x r i) (λ r → z x r j) (vectors n)) (cong₂ _+_ (single x b i) (single x b j))
  pairs-sum : sum (λ i → sum (Pr i)) ≡ n * sum G
  pairs-sum = trans (Σ.sum-cong-≗ (λ i → trans (Σ.sum-cong-≗ (λ j → pair x b i j)) (reindex G i))) (sum-constant n (sum G))
  tidy : ∀ n h → n * (n * (h + h)) ≡ 2 * (n * (n * h))
  tidy = solve-∀

------------------------------------------------------------------------
-- Averaging over keys of weight a.

open import Probability.FixedWeight using (choose; fixed-weight-count)
open import Data.List.Base using (_∷_; [])
open import Probability.WordMoments using (xor-weight)
open import HQC.Runs predN using (autocorrelation; ends; split)

-- c_d(x) + 2·A_d(x) = 2|x|.
changes-autocorrelation : ∀ d x → changes d x + 2 * autocorrelation d x ≡ 2 * weight x
changes-autocorrelation d x = trans (xor-weight x (λ t → x (t ⊕ d)))
  (trans (cong (weight x +_) (trans (weight-cong (λ t → cong x (moved t))) (weight-permute (translate (neg d)) x))) (double (weight x)))
  where
  double : ∀ w → w + w ≡ 2 * w
  double = solve-∀
  moved : ∀ t → t ⊕ d ≡ neg (neg d) ⊕ t
  moved t = trans (Cyclic.comm t d) (cong (_⊕ t) (sym (⁻¹-involutive d)))

-- c_d(x) = 2·E_d(x), with E_d(x) = |{t : x_t ∧ ¬x_{t+d}}|.
changes-ends : ∀ d x → changes d x ≡ 2 * ends d x
changes-ends d x = NP.+-cancelʳ-≡ (2 * autocorrelation d x) (changes d x) (2 * ends d x)
  (trans (changes-autocorrelation d x) (trans (cong (2 *_) (split d x)) (reorder (autocorrelation d x) (ends d x))))
  where
  reorder : ∀ a e → 2 * (a + e) ≡ 2 * e + 2 * a
  reorder = solve-∀

-- Σ_{|r|=b} |x·r|².
square-sum : Vector n → ℕ → ℕ
square-sum x b = total (λ r → if weight r ≡ᵇ b then weight (z x r) * weight (z x r) else 0) (vectors n)

private
  gate : Bool → ℕ → ℕ
  gate p v = if p then v else 0

  gate-+ : ∀ p u v → gate p (u + v) ≡ gate p u + gate p v
  gate-+ true u v = refl
  gate-+ false u v = refl

  gate-* : ∀ p c v → gate p (c * v) ≡ c * gate p v
  gate-* true c v = refl
  gate-* false c v = sym (NP.*-zeroʳ c)

  gate-sum : ∀ p (f : Fin n → ℕ) → gate p (sum f) ≡ sum (λ d → gate p (f d))
  gate-sum true f = refl
  gate-sum false f = sym (trans (sum-constant n 0) (NP.*-zeroʳ n))

  total-scale : ∀ {A : Set} c (f : A → ℕ) xs → total (λ x → c * f x) xs ≡ c * total f xs
  total-scale c f [] = sym (NP.*-zeroʳ c)
  total-scale c f (x ∷ xs) = trans (cong (c * f x +_) (total-scale c f xs)) (sym (NP.*-distribˡ-+ c (f x) (total f xs)))

  total-constant : ∀ {A : Set} (p : A → Bool) K xs → total (λ x → gate (p x) K) xs ≡ K * count p xs
  total-constant p K [] = sym (NP.*-zeroʳ K)
  total-constant p K (x ∷ xs) = trans (cong (gate (p x) K +_) (total-constant p K xs)) (head (p x))
    where
    head : ∀ b → gate b K + K * count p xs ≡ K * ((if b then 1 else 0) + count p xs)
    head true = sym (trans (NP.*-distribˡ-+ K 1 (count p xs)) (cong (_+ K * count p xs) (NP.*-identityʳ K)))
    head false = refl

-- Averaged over keys x of weight a:
--   2·Σ_{|x|=a} Σ_{|r|=b} |x·r|² + n·Σ_d Σ_{|x|=a} H(c_d(x)) = 2n²·C(n, a)·H(a).
averaged : ∀ a b →
  2 * total (λ x → if weight x ≡ᵇ a then square-sum x b else 0) (vectors n)
    + n * sum (λ d → total (λ x → if weight x ≡ᵇ a then odd-count n (changes d x) b else 0) (vectors n))
  ≡ 2 * (n * (n * odd-count n a b)) * choose n a
averaged a b = begin
  2 * T + n * sum (λ d → total (λ x → gate (p x) (G d x)) (vectors n))
    ≡⟨ cong (λ u → 2 * T + n * u) (sym (total-sum (λ x d → gate (p x) (G d x)) (vectors n))) ⟩
  2 * T + n * total (λ x → sum (λ d → gate (p x) (G d x))) (vectors n)
    ≡⟨ cong₂ (λ u v → u + n * v) (sym (total-scale 2 (λ x → gate (p x) (square-sum x b)) (vectors n)))
         (total-cong (λ x → sym (gate-sum (p x) (λ d → G d x))) (vectors n)) ⟩
  total (λ x → 2 * gate (p x) (square-sum x b)) (vectors n) + n * total (λ x → gate (p x) (sum (λ d → G d x))) (vectors n)
    ≡⟨ cong (total (λ x → 2 * gate (p x) (square-sum x b)) (vectors n) +_) (sym (total-scale n _ (vectors n))) ⟩
  total (λ x → 2 * gate (p x) (square-sum x b)) (vectors n) + total (λ x → n * gate (p x) (sum (λ d → G d x))) (vectors n)
    ≡⟨ sym (total-+ _ _ (vectors n)) ⟩
  total (λ x → 2 * gate (p x) (square-sum x b) + n * gate (p x) (sum (λ d → G d x))) (vectors n)
    ≡⟨ total-cong (λ x → pointwise x (weight x ≡ᵇ a) refl) (vectors n) ⟩
  total (λ x → gate (p x) K) (vectors n)
    ≡⟨ total-constant p K (vectors n) ⟩
  K * count p (vectors n)
    ≡⟨ cong (K *_) (fixed-weight-count n a) ⟩
  K * choose n a ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  p = λ x → weight x ≡ᵇ a
  T = total (λ x → gate (p x) (square-sum x b)) (vectors n)
  G = λ d x → odd-count n (changes d x) b
  K = 2 * (n * (n * odd-count n a b))
  pointwise : ∀ x c → (weight x ≡ᵇ a) ≡ c →
    2 * gate (p x) (square-sum x b) + n * gate (p x) (sum (λ d → G d x)) ≡ gate (p x) K
  pointwise x false e rewrite e = trans (cong₂ _+_ (NP.*-zeroʳ 2) (NP.*-zeroʳ n)) refl
  pointwise x true e rewrite e = trans (second-moment x b)
    (cong (λ w → 2 * (n * (n * odd-count n w b))) (NP.≡ᵇ⇒≡ (weight x) a (subst T′ (sym e) _)))
    where
    open import Data.Bool.Base using () renaming (T to T′)
    open Relation.Binary.PropositionalEquality using (subst)

------------------------------------------------------------------------
-- The first moment.

open import Probability.WordMoments using (weight-sum)

-- Σ_{|r|=b} |x·r|.
weight-sum′ : Vector n → ℕ → ℕ
weight-sum′ x b = total (λ r → if weight r ≡ᵇ b then weight (z x r) else 0) (vectors n)

-- Σ_{|r|=b} |x·r| = n·H(|x|).
first-moment : ∀ x b → weight-sum′ x b ≡ n * odd-count n (weight x) b
first-moment x b = trans (total-cong (λ r → pointwise (weight r ≡ᵇ b) r) (vectors n))
  (trans (total-sum (λ r i → if (weight r ≡ᵇ b) ∧ z x r i then 1 else 0) (vectors n))
    (trans (Σ.sum-cong-≗ {n} (λ i → trans (sym (count-total (λ r → (weight r ≡ᵇ b) ∧ z x r i) (vectors n))) (single x b i)))
      (sum-constant n (odd-count n (weight x) b))))
  where
  pointwise : ∀ c r → (if c then weight (z x r) else 0) ≡ sum {n} (λ i → if c ∧ z x r i then 1 else 0)
  pointwise true r = weight-sum (z x r)
  pointwise false r = sym (trans (sum-constant n 0) (NP.*-zeroʳ n))

-- Σ_{|x|=a} Σ_{|r|=b} |x·r| = n·H(a)·C(n, a).
averaged-first : ∀ a b → total (λ x → if weight x ≡ᵇ a then weight-sum′ x b else 0) (vectors n) ≡ n * odd-count n a b * choose n a
averaged-first a b = trans (total-cong (λ x → pointwise x (weight x ≡ᵇ a) refl) (vectors n))
  (total-constant (λ x → weight x ≡ᵇ a) (n * odd-count n a b) (vectors n) ⟨trans⟩ cong (n * odd-count n a b *_) (fixed-weight-count n a))
  where
  _⟨trans⟩_ = trans
  pointwise : ∀ x c → (weight x ≡ᵇ a) ≡ c → gate (weight x ≡ᵇ a) (weight-sum′ x b) ≡ gate (weight x ≡ᵇ a) (n * odd-count n a b)
  pointwise x false e rewrite e = refl
  pointwise x true e rewrite e = trans (first-moment x b) (cong (λ w → n * odd-count n w b) (NP.≡ᵇ⇒≡ (weight x) a (subst T′ (sym e) _)))
    where
    open import Data.Bool.Base using () renaming (T to T′)
    open Relation.Binary.PropositionalEquality using (subst)
