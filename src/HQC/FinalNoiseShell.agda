{-# OPTIONS --safe --without-K #-}
-- Exact local counting for a fixed-weight final XOR error source.
module HQC.FinalNoiseShell where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (_xor_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; zeros; common; Event; count; vectors; choose; hypergeometric)
open import Probability.WordMoments using (xor-weight)

-- Given y flips of one bits and x flips of zero bits, the resulting
-- weight satisfies this subtraction-free equation.
weight-after-flips : ∀ {n} (base flips : Vector n) x y →
  weight flips ≡ y + x → common base flips ≡ y →
  weight (λ i → base i xor flips i) + y ≡ weight base + x
weight-after-flips base flips x y flip-weight ov = N.+-cancelʳ-≡ y _ _
  (trans (left _ y) (trans (cong (λ z → weight (λ i → base i xor flips i) + 2 * z) (sym ov))
    (trans (xor-weight base flips) (trans (cong (weight base +_) flip-weight) (sym (right (weight base) x y))))))
  where
  left : ∀ a b → (a + b) + b ≡ a + 2 * b
  left = solve-∀
  right : ∀ a b c → (a + b) + c ≡ a + (c + b)
  right = solve-∀

-- This is the exact number of flip sets having those two counts.
flip-count : ∀ {n} (base : Vector n) x y →
  count (Event base (y + x) y) (vectors n) ≡ choose (weight base) y * choose (zeros base) x
flip-count base x y = hypergeometric base y x

open import Data.Nat.Base using (_∸_)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Probability.FixedWeight using (upto; count-cong; overlap-law)
open import Relation.Binary.PropositionalEquality using (subst)

private
  bool-ext : ∀ {p q : Bool} → (T p → T q) → (T q → T p) → p ≡ q
  bool-ext {false} {false} f g = refl
  bool-ext {false} {true} f g = ⊥-elim (g tt)
  bool-ext {true} {false} f g = ⊥-elim (f tt)
  bool-ext {true} {true} f g = refl

  compare : ∀ a b c u → a + u ≡ b → (a ≡ᵇ c) ≡ ((c + u) ≡ᵇ b)
  compare a b c u eq = bool-ext
    (λ h → N.≡⇒≡ᵇ (c + u) b (trans (cong (_+ u) (sym (N.≡ᵇ⇒≡ a c h))) eq))
    (λ h → N.≡⇒≡ᵇ a c (N.+-cancelʳ-≡ u a c (trans eq (sym (N.≡ᵇ⇒≡ (c + u) b h)))))

-- Exact histogram entry for the final weight after selecting f flips.
-- This is an integer count, so no independence of block flip counts is used.
kernel-count : ∀ {n} (base : Vector n) f out →
  count (λ e → (weight e ≡ᵇ f) ∧ (weight (λ i → base i xor e i) ≡ᵇ out)) (vectors n) ≡
  upto (λ y → if (out + 2 * y) ≡ᵇ (weight base + f)
    then choose (weight base) y * choose (zeros base) (f ∸ y) else 0) f
kernel-count {n} base f out = trans (count-cong point (vectors n))
  (overlap-law base f (λ y → (out + 2 * y) ≡ᵇ (weight base + f)))
  where
  point : ∀ e → ((weight e ≡ᵇ f) ∧ (weight (λ i → base i xor e i) ≡ᵇ out)) ≡
    ((weight e ≡ᵇ f) ∧ ((out + 2 * common base e) ≡ᵇ (weight base + f)))
  point e with weight e ≡ᵇ f in test
  ... | false = refl
  ... | true = compare (weight (λ i → base i xor e i)) (weight base + f) out (2 * common base e)
    (trans (xor-weight base e) (cong (weight base +_) (N.≡ᵇ⇒≡ (weight e) f (subst T (sym test) tt))))

open import Data.Bool.Base using (_∧_)
open import Probability.WordMoments using (common-xor)

-- The same identity holds inside any region, independently of other
-- regions. One shared flip vector retains all cross-region dependence.
region-after-flips : ∀ {n} (base flips region : Vector n) f v y →
  common flips region ≡ f → common base region ≡ v →
  common (λ i → base i ∧ flips i) region ≡ y →
  common (λ i → base i xor flips i) region + 2 * y ≡ v + f
region-after-flips base flips region f v y flip-region base-region both =
  trans (cong (λ z → common (λ i → base i xor flips i) region + 2 * z) (sym both))
    (trans (sym (common-xor base flips region)) (cong₂ _+_ base-region flip-region))
