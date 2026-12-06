{-# OPTIONS --safe --without-K #-}
-- One-coordinate character of the actual five-source HQC noise.
-- Related: Lemma 2 of https://eprint.iacr.org/2026/461.
open import Data.Nat.Base using (ℕ; suc)
module HQC.CoordinateFiveSource (predN : ℕ) where

open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (_xor_)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.List.Base using (cartesianProduct)
open import Data.Integer.Base using (+_; _*_; _-_)
open import Probability.FixedWeight using (choose)
open import Probability.WordMoments using (odd-count)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂)
open import Probability.Characters using (χ; xor-character)
import HQC.NoiseMoments predN as M
import HQC.RotationLaw predN as A

-- The first two product terms and the unrotated error are independently
-- enumerated; no independence between noise coordinates is assumed.
character-factor : ∀ a₁ b₁ a₂ b₂ b₃ (i : Fin (suc predN)) →
  χ (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ b₃) ≡
    (χ (λ s → M.term s i) (M.pairs a₁ b₁) * χ (λ s → M.term s i) (M.pairs a₂ b₂)) *
      χ (λ e → e i) (M.fixed b₃)
character-factor a₁ b₁ a₂ b₂ b₃ i =
  trans (xor-character (λ s → M.term (proj₁ s) i xor M.term (proj₂ s) i)
    (λ e → e i) (cartesianProduct (M.pairs a₁ b₁) (M.pairs a₂ b₂)) (M.fixed b₃))
    (cong (_* χ (λ e → e i) (M.fixed b₃))
      (xor-character (λ s → M.term s i) (λ s → M.term s i) (M.pairs a₁ b₁) (M.pairs a₂ b₂)))

-- Both product-source factors are the already established fixed-weight
-- hypergeometric characters, including the average over each secret key.
product-characters : ∀ a₁ b₁ a₂ b₂ b₃ (i : Fin (suc predN)) →
  χ (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ b₃) ≡
    ((+ choose M.n a₁ *
      (+ choose M.n b₁ - + 2 * + odd-count M.n a₁ b₁)) *
     (+ choose M.n a₂ *
      (+ choose M.n b₂ - + 2 * + odd-count M.n a₂ b₂))) *
      χ (λ e → e i) (M.fixed b₃)
product-characters a₁ b₁ a₂ b₂ b₃ i = trans (character-factor a₁ b₁ a₂ b₂ b₃ i)
  (cong (λ z → z * χ (λ e → e i) (M.fixed b₃)) (cong₂ _*_ (M.term-single a₁ b₁ i) (M.term-single a₂ b₂ i)))

open import Data.Nat.Base using (_≡ᵇ_)
open import Data.Integer.Base using (_+_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (length)
open import Probability.FixedWeight using (weight; vectors; count; fixed-weight-count)
open import Probability.Characters using (χ-count; length-filterᵇ; count-filterᵇ)
open import Probability.ConditionalParityPermutation using (forced-any-total)

-- A weight-(r+1) error word contains a given coordinate in C(n-1,r)
-- cases. This uses the finite fixed-weight law, not Bernoulli coordinates.
error-character : ∀ r (i : Fin (suc predN)) →
  χ (λ e → e i) (M.fixed (suc r)) ≡ + choose M.n (suc r) - + 2 * + choose predN r
error-character r i = trans (χ-by-count (λ e → e i) (M.fixed (suc r)))
  (cong₂ (λ size hits → + size - + 2 * + hits)
    (trans (length-filterᵇ (λ e → weight e ≡ᵇ suc r) (vectors M.n)) (fixed-weight-count M.n (suc r)))
    (trans (count-filterᵇ (λ e → weight e ≡ᵇ suc r) (λ e → e i) (vectors M.n)) (forced-any-total i r)))
  where
  χ-by-count : ∀ {A : Set} (p : A → Data.Bool.Base.Bool) xs →
    χ p xs ≡ + length xs - + 2 * + count p xs
  χ-by-count p xs = trans (sym (cancel (χ p xs) (+ 2 * + count p xs)))
    (cong (_- + 2 * + count p xs) (χ-count p xs))
    where
    cancel : ∀ c t → (c + t) - t ≡ c
    cancel = solve-∀

-- The exact signed count for five independent fixed-weight sources.
five-source-character : ∀ a₁ b₁ a₂ b₂ r (i : Fin (suc predN)) →
  χ (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ (suc r)) ≡
    ((+ choose M.n a₁ * (+ choose M.n b₁ - + 2 * + odd-count M.n a₁ b₁)) *
     (+ choose M.n a₂ * (+ choose M.n b₂ - + 2 * + odd-count M.n a₂ b₂))) *
       (+ choose M.n (suc r) - + 2 * + choose predN r)
five-source-character a₁ b₁ a₂ b₂ r i = trans (product-characters a₁ b₁ a₂ b₂ (suc r) i)
  (cong (((+ choose M.n a₁ * (+ choose M.n b₁ - + 2 * + odd-count M.n a₁ b₁)) *
    (+ choose M.n a₂ * (+ choose M.n b₂ - + 2 * + odd-count M.n a₂ b₂))) *_) (error-character r i))

open import Data.Nat.Base using () renaming (_*_ to _*ℕ_)
open import Probability.ListTotals using (length-cartesian)

-- The sample is a product of the five fixed-weight source lists.
fixed-length : ∀ a → length (M.fixed a) ≡ choose M.n a
fixed-length a = trans (length-filterᵇ (λ e → weight e ≡ᵇ a) (vectors M.n)) (fixed-weight-count M.n a)

pairs-length : ∀ a b → length (M.pairs a b) ≡ choose M.n a *ℕ choose M.n b
pairs-length a b = trans (length-cartesian (M.fixed a) (M.fixed b))
  (cong₂ _*ℕ_ (fixed-length a) (fixed-length b))

actual-length : ∀ a₁ b₁ a₂ b₂ b₃ → length (A.actual a₁ b₁ a₂ b₂ b₃) ≡
  ((choose M.n a₁ *ℕ choose M.n b₁) *ℕ (choose M.n a₂ *ℕ choose M.n b₂)) *ℕ choose M.n b₃
actual-length a₁ b₁ a₂ b₂ b₃ = trans
  (length-cartesian (cartesianProduct (M.pairs a₁ b₁) (M.pairs a₂ b₂)) (M.fixed b₃))
  (cong₂ _*ℕ_ (trans (length-cartesian (M.pairs a₁ b₁) (M.pairs a₂ b₂))
    (cong₂ _*ℕ_ (pairs-length a₁ b₁) (pairs-length a₂ b₂))) (fixed-length b₃))

-- The signed count and twice the number of one-coordinates add to the
-- total number of samples, without division or nonzero assumptions.
five-source-count : ∀ a₁ b₁ a₂ b₂ r (i : Fin (suc predN)) →
  (((+ choose M.n a₁ * (+ choose M.n b₁ - + 2 * + odd-count M.n a₁ b₁)) *
     (+ choose M.n a₂ * (+ choose M.n b₂ - + 2 * + odd-count M.n a₂ b₂))) *
       (+ choose M.n (suc r) - + 2 * + choose predN r)) +
    + 2 * + count (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ (suc r)) ≡
  + (((choose M.n a₁ *ℕ choose M.n b₁) *ℕ (choose M.n a₂ *ℕ choose M.n b₂)) *ℕ choose M.n (suc r))
five-source-count a₁ b₁ a₂ b₂ r i = trans
  (cong (_+ + 2 * + count (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ (suc r)))
    (sym (five-source-character a₁ b₁ a₂ b₂ r i)))
  (trans (χ-count (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ (suc r)))
    (cong +_ (actual-length a₁ b₁ a₂ b₂ (suc r))))

open import Data.Nat.Base using (zero; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; lookup)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Probability.HypergeometricInverse using (choose-positive)
import Probability.ConditionalList as CL
import Probability.Rational as R
import Data.Rational.Base as Q

-- A positive length gives a nonempty view of an arbitrary list.
list-view : ∀ {A : Set} (xs : List A) → 0 < length xs →
  Σ A (λ x → Σ (List A) (λ rest → xs ≡ x ∷ rest))
list-view [] ()
list-view (x ∷ xs) _ = x , xs , refl

module UniformSample (a₁ b₁ a₂ b₂ r : ℕ)
  (ha₁ : a₁ ≤ M.n) (hb₁ : b₁ ≤ M.n) (ha₂ : a₂ ≤ M.n) (hb₂ : b₂ ≤ M.n) (he : suc r ≤ M.n) where

  samples = A.actual a₁ b₁ a₂ b₂ (suc r)
  size = ((choose M.n a₁ *ℕ choose M.n b₁) *ℕ (choose M.n a₂ *ℕ choose M.n b₂)) *ℕ choose M.n (suc r)
  size-positive : 0 < size
  size-positive = NP.*-mono-<
    (NP.*-mono-< (NP.*-mono-< (choose-positive M.n a₁ ha₁) (choose-positive M.n b₁ hb₁))
      (NP.*-mono-< (choose-positive M.n a₂ ha₂) (choose-positive M.n b₂ hb₂)))
    (choose-positive M.n (suc r) he)
  view = list-view samples (subst (0 <_) (sym (actual-length a₁ b₁ a₂ b₂ (suc r))) size-positive)
  first = proj₁ view
  rest = proj₁ (proj₂ view)
  enumeration = proj₂ (proj₂ view)
  distribution = R.uniform (length rest)

  -- This is the normalized law of a uniformly chosen source tuple.
  probability-count : ∀ (i : Fin M.n) →
    R.Pr (R.weights distribution) (λ j → A.actual-word (lookup (first ∷ rest) j) i) Q.* R.ofℕ size ≡
      R.ofℕ (count (λ s → A.actual-word s i) samples)
  probability-count i = trans
    (cong (R.Pr (R.weights distribution) (λ j → A.actual-word (lookup (first ∷ rest) j) i) Q.*_)
      (cong R.ofℕ (trans (sym (actual-length a₁ b₁ a₂ b₂ (suc r))) (cong length enumeration))))
    (trans (CL.uniform-count first rest (λ s → A.actual-word s i))
      (sym (cong R.ofℕ (cong (count (λ s → A.actual-word s i)) enumeration))))

open import Data.Nat.Base using (_∸_)
import Data.Integer.Properties as ZP
open import Probability.FixedWeight using (absorption)

-- Binomial absorption rewrites the fixed-weight error character in the
-- `(n − 2w)/n` form used by the parity-bias monotonicity theorem.
error-scaled-bias : ∀ r (i : Fin M.n) → 2 *ℕ suc r ≤ M.n →
  + M.n * χ (λ e → e i) (M.fixed (suc r)) ≡
    + (M.n ∸ (2 *ℕ suc r)) * + choose M.n (suc r)
error-scaled-bias r i bound = trans (cong (+ M.n *_) (error-character r i))
  (trans (algebra₁ (+ M.n) (+ choose M.n (suc r)) (+ choose predN r))
    (trans (cong (λ z → + M.n * + choose M.n (suc r) - + 2 * z) (sym absorptionℤ))
      (trans (algebra₂ (+ M.n) (+ suc r) (+ choose M.n (suc r)))
        (cong (_* + choose M.n (suc r)) difference))))
  where
  absorptionℤ : + suc r * + choose M.n (suc r) ≡ + M.n * + choose predN r
  absorptionℤ = trans (sym (ZP.pos-* (suc r) (choose M.n (suc r))))
    (trans (cong +_ (absorption predN r)) (ZP.pos-* M.n (choose predN r)))
  algebra₁ : ∀ n c d → n * (c - + 2 * d) ≡ n * c - + 2 * (n * d)
  algebra₁ = solve-∀
  algebra₂ : ∀ n e c → n * c - + 2 * (e * c) ≡ (n - + 2 * e) * c
  algebra₂ = solve-∀
  difference : + M.n - + 2 * + suc r ≡ + (M.n ∸ (2 *ℕ suc r))
  difference = trans (cong (+ M.n -_) (sym (ZP.pos-* 2 (suc r)))) (ZP.⊖-≥ bound)

open import Probability.ParityBias using (bias-num; numerator)
open import Probability.ParityMonotone using (odd-terms)

-- A nonnegative product parity character is its natural bias numerator.
product-bias : ∀ a b → 2 *ℕ odd-terms M.n a b ≤ choose M.n b →
  + choose M.n b - + 2 * + odd-count M.n a b ≡ + bias-num M.n a b
product-bias a b bound = trans
  (cong (+ choose M.n b -_) (sym (ZP.pos-* 2 (odd-count M.n a b))))
  (trans (ZP.m-n≡m⊖n (choose M.n b) (2 *ℕ odd-count M.n a b)) (ZP.⊖-≥ bound))

-- Averaging over the two independent fixed-weight secret keys contributes
-- their shell sizes; the remaining factors are exactly the numerator of
-- the composite bias used in the length-monotonicity theorem.
scaled-character-bias : ∀ a₁ b₁ a₂ b₂ r (i : Fin M.n) →
  2 *ℕ odd-terms M.n a₁ b₁ ≤ choose M.n b₁ →
  2 *ℕ odd-terms M.n a₂ b₂ ≤ choose M.n b₂ →
  2 *ℕ suc r ≤ M.n →
  + M.n * χ (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ (suc r)) ≡
    + ((choose M.n a₁ *ℕ choose M.n a₂) *ℕ choose M.n (suc r)) *
      + numerator M.n a₁ a₂ b₂ b₁ (suc r)
scaled-character-bias a₁ b₁ a₂ b₂ r i h₁ h₂ he =
  trans (cong (+ M.n *_) (product-characters a₁ b₁ a₂ b₂ (suc r) i))
  (trans (reorder (+ M.n) (+ choose M.n a₁) (+ choose M.n a₂)
      (+ choose M.n b₁ - + 2 * + odd-count M.n a₁ b₁)
      (+ choose M.n b₂ - + 2 * + odd-count M.n a₂ b₂) (χ (λ e → e i) (M.fixed (suc r))))
      (trans (cong₂ _*_ (cong₂ _*_ (cong (+ choose M.n a₁ *_) (product-bias a₁ b₁ h₁))
        (cong (+ choose M.n a₂ *_) (product-bias a₂ b₂ h₂))) (error-scaled-bias r i he))
        (trans (reorder-final (+ choose M.n a₁) (+ bias-num M.n a₁ b₁)
          (+ choose M.n a₂) (+ bias-num M.n a₂ b₂) (+ (M.n ∸ (2 *ℕ suc r))) (+ choose M.n (suc r)))
          (cong₂ _*_ (embed3 (choose M.n a₁) (choose M.n a₂) (choose M.n (suc r)))
            (embed3 (bias-num M.n a₁ b₁) (bias-num M.n a₂ b₂) (M.n ∸ (2 *ℕ suc r)))))))
  where
  reorder : ∀ n a b x y e → n * ((a * x) * (b * y) * e) ≡ ((a * x) * (b * y)) * (n * e)
  reorder = solve-∀
  reorder-final : ∀ a x b y w c → ((a * x) * (b * y)) * (w * c) ≡ ((a * b) * c) * ((x * y) * w)
  reorder-final = solve-∀
  embed3 : ∀ a b c → (+ a * + b) * + c ≡ + ((a *ℕ b) *ℕ c)
  embed3 a b c = trans (cong (_* + c) (sym (ZP.pos-* a b))) (sym (ZP.pos-* (a *ℕ b) c))

open import Data.Nat.Base using () renaming (_+_ to _+ℕ_)

-- A natural-number version of the scaled character identity. It is the
-- denominator-cleared bridge from the actual coordinate count to the bias.
scaled-count-bias : ∀ a₁ b₁ a₂ b₂ r (i : Fin M.n) →
  2 *ℕ odd-terms M.n a₁ b₁ ≤ choose M.n b₁ →
  2 *ℕ odd-terms M.n a₂ b₂ ≤ choose M.n b₂ →
  2 *ℕ suc r ≤ M.n →
  let key = (choose M.n a₁ *ℕ choose M.n a₂) *ℕ choose M.n (suc r)
      total = ((choose M.n a₁ *ℕ choose M.n b₁) *ℕ (choose M.n a₂ *ℕ choose M.n b₂)) *ℕ choose M.n (suc r)
      hits = count (λ s → A.actual-word s i) (A.actual a₁ b₁ a₂ b₂ (suc r))
  in key *ℕ numerator M.n a₁ a₂ b₂ b₁ (suc r) +ℕ (2 *ℕ M.n) *ℕ hits ≡ M.n *ℕ total
scaled-count-bias a₁ b₁ a₂ b₂ r i h₁ h₂ he = ZP.+-injective (trans left
  (trans (cong (_+ ((+ 2 * + M.n) * + hits)) (sym (scaled-character-bias a₁ b₁ a₂ b₂ r i h₁ h₂ he)))
    (trans (rearrange (+ M.n) (χ event samples) (+ hits))
      (trans (cong (+ M.n *_) (χ-count event samples))
        (trans (cong (λ z → + M.n * + z) (actual-length a₁ b₁ a₂ b₂ (suc r))) (sym (ZP.pos-* M.n total)))))))
  where
  samples = A.actual a₁ b₁ a₂ b₂ (suc r)
  event = λ s → A.actual-word s i
  hits = count event samples
  key = (choose M.n a₁ *ℕ choose M.n a₂) *ℕ choose M.n (suc r)
  num = numerator M.n a₁ a₂ b₂ b₁ (suc r)
  total = ((choose M.n a₁ *ℕ choose M.n b₁) *ℕ (choose M.n a₂ *ℕ choose M.n b₂)) *ℕ choose M.n (suc r)
  left : + (key *ℕ num +ℕ (2 *ℕ M.n) *ℕ hits) ≡ + key * + num + ((+ 2 * + M.n) * + hits)
  left = trans (ZP.pos-+ (key *ℕ num) ((2 *ℕ M.n) *ℕ hits))
    (cong₂ _+_ (ZP.pos-* key num) (trans (ZP.pos-* (2 *ℕ M.n) hits) (cong (_* + hits) (ZP.pos-* 2 M.n))))
  rearrange : ∀ n c h → n * c + ((+ 2 * n) * h) ≡ n * (c + + 2 * h)
  rearrange = solve-∀

open import Probability.HypergeometricInverse using (ofℕ-add; ofℕ-mul)

module NormalizedBias (a₁ b₁ a₂ b₂ r : ℕ)
  (ha₁ : a₁ ≤ M.n) (hb₁ : b₁ ≤ M.n) (ha₂ : a₂ ≤ M.n) (hb₂ : b₂ ≤ M.n) (he : suc r ≤ M.n) where
  module U = UniformSample a₁ b₁ a₂ b₂ r ha₁ hb₁ ha₂ hb₂ he
  key = (choose M.n a₁ *ℕ choose M.n a₂) *ℕ choose M.n (suc r)
  num = numerator M.n a₁ a₂ b₂ b₁ (suc r)
  hits : Fin M.n → ℕ
  hits i = count (λ s → A.actual-word s i) U.samples
  probability : Fin M.n → Q.ℚ
  probability i = R.Pr (R.weights U.distribution) (λ j → A.actual-word (lookup (U.first ∷ U.rest) j) i)

  -- A division-free identity for the actual normalized coordinate law.
  probability-bias : ∀ i →
    2 *ℕ odd-terms M.n a₁ b₁ ≤ choose M.n b₁ →
    2 *ℕ odd-terms M.n a₂ b₂ ≤ choose M.n b₂ →
    2 *ℕ suc r ≤ M.n →
    R.ofℕ key Q.* R.ofℕ num Q.+ R.ofℕ (2 *ℕ M.n) Q.* (probability i Q.* R.ofℕ U.size) ≡
      R.ofℕ M.n Q.* R.ofℕ U.size
  probability-bias i h₁ h₂ hw = trans
    (cong (λ z → R.ofℕ key Q.* R.ofℕ num Q.+ R.ofℕ (2 *ℕ M.n) Q.* z) (U.probability-count i))
    (trans (sym (trans (ofℕ-add (key *ℕ num) ((2 *ℕ M.n) *ℕ hits i))
      (cong₂ Q._+_ (ofℕ-mul key num) (ofℕ-mul (2 *ℕ M.n) (hits i)))))
      (trans (cong R.ofℕ (scaled-count-bias a₁ b₁ a₂ b₂ r i h₁ h₂ hw)) (ofℕ-mul M.n U.size)))

  -- Cancel the positive secret/error shell factor. The resulting equation
  -- states that 1 − 2p is the composite bias, without dividing by its
  -- denominator.
  open import Probability.ParityBias using (denominator)
  import Data.Rational.Properties as QP
  import Data.Nat.Tactic.RingSolver as NS
  import Data.Rational.Tactic.RingSolver as QS

  den = denominator M.n a₁ a₂ b₂ b₁ (suc r)
  key-positive : 0 < key
  key-positive = NP.*-mono-< (NP.*-mono-< (choose-positive M.n a₁ ha₁) (choose-positive M.n a₂ ha₂))
    (choose-positive M.n (suc r) he)
  key-rational-positive : Q.Positive (R.ofℕ key)
  key-rational-positive with key | key-positive
  ... | suc k | _ = R.ofℕ-suc-positive k

  size-factor : U.size ≡ key *ℕ (choose M.n b₁ *ℕ choose M.n b₂)
  size-factor = rearrange-size (choose M.n a₁) (choose M.n b₁) (choose M.n a₂) (choose M.n b₂) (choose M.n (suc r))
    where
    rearrange-size : ∀ a b c d e → ((a *ℕ b) *ℕ (c *ℕ d)) *ℕ e ≡ ((a *ℕ c) *ℕ e) *ℕ (b *ℕ d)
    rearrange-size = NS.solve-∀

  den-factor : R.ofℕ den ≡ (R.ofℕ (choose M.n b₁) Q.* R.ofℕ (choose M.n b₂)) Q.* R.ofℕ M.n
  den-factor = trans (ofℕ-mul (choose M.n b₁ *ℕ choose M.n b₂) M.n)
    (cong (Q._* R.ofℕ M.n) (ofℕ-mul (choose M.n b₁) (choose M.n b₂)))

  normalized-bias : ∀ i →
    2 *ℕ odd-terms M.n a₁ b₁ ≤ choose M.n b₁ →
    2 *ℕ odd-terms M.n a₂ b₂ ≤ choose M.n b₂ →
    2 *ℕ suc r ≤ M.n →
    R.ofℕ num Q.+ (R.ofℕ 2 Q.* probability i) Q.* R.ofℕ den ≡ R.ofℕ den
  normalized-bias i h₁ h₂ hw = cancel (trans
    (cong (λ z → qkey Q.* (R.ofℕ num Q.+ (R.ofℕ 2 Q.* probability i) Q.* z)) den-factor)
    (trans (rearrange qkey (R.ofℕ num) (R.ofℕ 2) (R.ofℕ M.n) (probability i) d)
      (trans (cong (λ z → qkey Q.* R.ofℕ num Q.+ z) (cong₂ Q._*_ (sym (ofℕ-mul 2 M.n))
        (cong (probability i Q.*_) (sym size-rational))))
        (trans (probability-bias i h₁ h₂ hw)
          (trans (cong (R.ofℕ M.n Q.*_) size-rational)
            (trans (right qkey (R.ofℕ M.n) d) (cong (qkey Q.*_) (sym den-factor))))))))
    where
    qkey = R.ofℕ key
    d = R.ofℕ (choose M.n b₁) Q.* R.ofℕ (choose M.n b₂)
    size-rational : R.ofℕ U.size ≡ qkey Q.* d
    size-rational = trans (cong R.ofℕ size-factor)
      (trans (ofℕ-mul key (choose M.n b₁ *ℕ choose M.n b₂))
        (cong (qkey Q.*_) (ofℕ-mul (choose M.n b₁) (choose M.n b₂))))
    rearrange : ∀ k a two n p d →
      k Q.* (a Q.+ (two Q.* p) Q.* (d Q.* n)) ≡
        k Q.* a Q.+ (two Q.* n) Q.* (p Q.* (k Q.* d))
    rearrange = QS.solve-∀
    right : ∀ k n d → n Q.* (k Q.* d) ≡ k Q.* (d Q.* n)
    right = QS.solve-∀
    inverse = Q.1/_ qkey {{QP.pos⇒nonZero qkey {{key-rational-positive}}}}
    remove : ∀ x → inverse Q.* (qkey Q.* x) ≡ x
    remove x = trans (sym (QP.*-assoc inverse qkey x))
      (trans (cong (Q._* x) (QP.*-inverseˡ qkey {{QP.pos⇒nonZero qkey {{key-rational-positive}}}})) (QP.*-identityˡ x))
    cancel : ∀ {x y} → qkey Q.* x ≡ qkey Q.* y → x ≡ y
    cancel {x} {y} eq = trans (sym (remove x)) (trans (cong (inverse Q.*_) eq) (remove y))

-- The normalized experiment depends on the weight bounds only as proofs.
probability-proof-independent : ∀ a₁ b₁ a₂ b₂ r
  (ha₁ ha₁′ : a₁ ≤ M.n) (hb₁ hb₁′ : b₁ ≤ M.n)
  (ha₂ ha₂′ : a₂ ≤ M.n) (hb₂ hb₂′ : b₂ ≤ M.n) (he he′ : suc r ≤ M.n) i →
  NormalizedBias.probability a₁ b₁ a₂ b₂ r ha₁ hb₁ ha₂ hb₂ he i ≡
  NormalizedBias.probability a₁ b₁ a₂ b₂ r ha₁′ hb₁′ ha₂′ hb₂′ he′ i
probability-proof-independent a₁ b₁ a₂ b₂ r ha₁ ha₁′ hb₁ hb₁′ ha₂ ha₂′ hb₂ hb₂′ he he′ i =
  trans (cong (λ h → NormalizedBias.probability a₁ b₁ a₂ b₂ r h hb₁ ha₂ hb₂ he i) (NP.≤-irrelevant ha₁ ha₁′))
  (trans (cong (λ h → NormalizedBias.probability a₁ b₁ a₂ b₂ r ha₁′ h ha₂ hb₂ he i) (NP.≤-irrelevant hb₁ hb₁′))
  (trans (cong (λ h → NormalizedBias.probability a₁ b₁ a₂ b₂ r ha₁′ hb₁′ h hb₂ he i) (NP.≤-irrelevant ha₂ ha₂′))
  (trans (cong (λ h → NormalizedBias.probability a₁ b₁ a₂ b₂ r ha₁′ hb₁′ ha₂′ h he i) (NP.≤-irrelevant hb₂ hb₂′))
    (cong (λ h → NormalizedBias.probability a₁ b₁ a₂ b₂ r ha₁′ hb₁′ ha₂′ hb₂′ h i) (NP.≤-irrelevant he he′)))))

-- Equal numerical weights and arbitrary proofs of their bounds give the
-- same normalized probability; useful when composing adjacent steps.
probability-weight-cong : ∀ a₁ a₂ {b b′ r r′} → b ≡ b′ → r ≡ r′ →
  (ha₁ : a₁ ≤ M.n) (hb₁ : b ≤ M.n) (ha₂ : a₂ ≤ M.n) (hb₂ : b ≤ M.n) (he : suc r ≤ M.n) →
  (ha₁′ : a₁ ≤ M.n) (hb₁′ : b′ ≤ M.n) (ha₂′ : a₂ ≤ M.n) (hb₂′ : b′ ≤ M.n) (he′ : suc r′ ≤ M.n) →
  ∀ i → NormalizedBias.probability a₁ b a₂ b r ha₁ hb₁ ha₂ hb₂ he i ≡
    NormalizedBias.probability a₁ b′ a₂ b′ r′ ha₁′ hb₁′ ha₂′ hb₂′ he′ i
probability-weight-cong a₁ a₂ refl refl ha₁ hb₁ ha₂ hb₂ he ha₁′ hb₁′ ha₂′ hb₂′ he′ i =
  probability-proof-independent a₁ _ a₂ _ _ ha₁ ha₁′ hb₁ hb₁′ ha₂ ha₂′ hb₂ hb₂′ he he′ i
