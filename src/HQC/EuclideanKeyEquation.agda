{-# OPTIONS --safe --without-K #-}
module HQC.EuclideanKeyEquation where

open import HQC.Byte
import HQC.ReedSolomon as RS
private module R = RS.L
open import HQC.PolynomialAction
open import HQC.PolynomialEuclid using (Combination)
open import HQC.TruncatedSeries using (conv; sample)
open import HQC.BMRegisters using (prefix)
open import HQC.Field using (Distinct)
open import HQC.Evaluator using (checks)
import HQC.BMLocator as BM
import HQC.SyndromeDecoder as S
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s; s≤s⁻¹)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; lookup; head; map; padRight)
open import Data.Product.Base using (proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; _≗_; sym; trans; refl; cong; cong₂)

private
  at-add : ∀ {m n} (a : Vec Byte m) (b : Vec Byte n) j → at (add a b) j ≡ at a j ⊕ at b j
  at-add a b j = trans (sym (impulse (add a b) j)) (trans (add-law a b (delta j) 0) (cong₂ _⊕_ (impulse a j) (impulse b j)))

  at-scale : ∀ {m} a (p : Vec Byte m) j → at (map (a ⊗_) p) j ≡ a ⊗ at p j
  at-scale a p j = trans (sym (impulse (map (a ⊗_) p) j)) (trans (scale-law a p (delta j) 0) (cong (a ⊗_) (impulse p j)))

-- Convolution and the polynomial ring product have identical coefficients.
product-coefficient : ∀ {n m} (a : Vec Byte n) (b : Vec Byte m) j →
  at (proj₂ (productP a b)) j ≡ conv a (at b) j
product-coefficient [] b j = refl
product-coefficient (a ∷ p) b zero = trans (at-add (map (a ⊗_) b) (0𝔽 ∷ proj₂ (productP p b)) 0)
  (cong (_⊕ 0𝔽) (at-scale a b 0))
product-coefficient (a ∷ p) b (suc j) = trans (at-add (map (a ⊗_) b) (0𝔽 ∷ proj₂ (productP p b)) (suc j))
  (cong₂ _⊕_ (at-scale a b (suc j)) (product-coefficient p b j))

private
  compose-coeff : ∀ {n m} (a : Vec Byte n) (b : Vec Byte m) j →
    act (pack a) (act (pack b) (delta j)) 0 ≡ conv a (at b) j
  compose-coeff a b j = trans (sym (product-law a b (delta j) 0))
    (trans (impulse (proj₂ (productP a b)) j) (product-coefficient a b j))

  causal : ∀ {n} (p : Vec Byte n) {f g : Stream} j → (∀ i → i ≤ j → f i ≡ g i) → conv p f j ≡ conv p g j
  causal [] j eq = refl
  causal (a ∷ p) zero eq = cong (λ v → (a ⊗ v) ⊕ 0𝔽) (eq 0 z≤n)
  causal (a ∷ p) (suc j) eq = cong₂ _⊕_ (cong (a ⊗_) (eq (suc j) N.≤-refl)) (causal p j (λ i le → eq i (N.m≤n⇒m≤1+n le)))

  before : ∀ n f j → j < n → at (prefix n f) j ≡ f j
  before (suc n) f zero lt = refl
  before (suc n) f (suc j) (s≤s lt) = before n (λ i → f (suc i)) j lt

  zero-input : ∀ {n} (p : Vec Byte n) j → conv p (λ _ → 0𝔽) j ≡ 0𝔽
  zero-input [] j = refl
  zero-input (a ∷ p) zero rewrite R.zeroʳ a = refl
  zero-input (a ∷ p) (suc j) rewrite R.zeroʳ a | zero-input p j = refl

  above : ∀ {n} (p : Vec Byte n) j → n ≤ j → at p j ≡ 0𝔽
  above [] j le = refl
  above (a ∷ p) (suc j) (s≤s le) = above p j le

-- The other Euclidean input is X^L. Its first L coefficients vanish.
power-of-X : (n : ℕ) → Vec Byte (suc n)
power-of-X zero = 1𝔽 ∷ []
power-of-X (suc n) = 0𝔽 ∷ power-of-X n

private
  below-X : ∀ n j → j < n → at (power-of-X n) j ≡ 0𝔽
  below-X (suc n) zero lt = refl
  below-X (suc n) (suc j) (s≤s lt) = below-X n j lt

-- A Bézout row r = p S + h X^L computes the first L coefficients
-- of p S, even though the full syndrome sequence is infinite.
bezout-prefix : ∀ {a b c} L y (r : Vec Byte a) (p : Vec Byte b) (h : Vec Byte c) →
  Combination (pack r) (pack p) (pack (prefix L y)) (pack h) (pack (power-of-X L)) →
  ∀ j → j < L → at r j ≡ conv p y j
bezout-prefix L y r p h bez j lt = trans (sym (impulse r j)) (trans (bez (delta j) 0)
  (trans (cong₂ _⊕_ (trans (compose-coeff p (prefix L y) j) (causal p j (λ i le → before L y i (N.≤-trans (s≤s le) lt))))
    (trans (compose-coeff h (power-of-X L) j) (trans (causal h j (λ i le → below-X L i (N.≤-trans (s≤s le) lt))) (zero-input h j))))
    (R.+-identityʳ (conv p y j))))

module Pattern {s} (xs es : Vec Byte s) (ds : Distinct xs) (nz : ∀ i → lookup xs i ≢ 0𝔽)
               (active : ∀ i → lookup es i ≢ 0𝔽) where
  y = checks xs es

  -- A normalized Euclidean row at the true error degree gives exactly
  -- the locator synthesized by HQC. Newton uniqueness supplies the link.
  euclid-agrees : ∀ {c} t (cap : s ≤ t) (r : Vec Byte s) (p : Vec Byte (suc s)) (h : Vec Byte c) →
    head p ≡ 1𝔽 → Combination (pack r) (pack p) (pack (prefix (t + t) y)) (pack h) (pack (power-of-X (t + t))) →
    S.locator t (sample y 0 (t + t)) ≡ padRight (s≤s cap) 0𝔽 p
  euclid-agrees t cap r p h norm bez = trans (B.locator-correct t cap) (cong (padRight (s≤s cap) 0𝔽) (sym (B.identify p norm rows)))
    where
    module B = BM.Pattern xs es ds nz active
    rows : ∀ j → j < s → conv p y (s + j) ≡ 0𝔽
    rows j lt = trans (sym (bezout-prefix (t + t) y r p h bez (s + j) (N.≤-trans (N.+-monoʳ-< s lt) (N.+-mono-≤ cap cap))))
      (above r (s + j) (N.m≤m+n s j))
