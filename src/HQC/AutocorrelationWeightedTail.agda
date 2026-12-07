{-# OPTIONS --safe --without-K #-}
-- Weighted division-free bounds for cyclic run classes.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module HQC.AutocorrelationWeightedTail (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (zero; _+_; _*_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Combinatorics using (_C_)
open import Data.Bool.Base using (if_then_else_; true; false)
open import Data.Nat.Base using (_≤ᵇ_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (vectors; count; choose; choose≡C)
open import HQC.Runs (suc k) using (n)
open import HQC.RunCount k using (Shape; run-count)
import HQC.AutocorrelationTail k prime as AT
open AT using (run-class-upper)

-- If the run count is at least m, retain the factor on the left;
-- otherwise use the simpler numerator bound before multiplying by m.
weighted-class : ∀ w r b m → k ≡ w + r →
  m * count (Shape (suc w) (suc b)) (vectors n) ≤
  (if m ≤ᵇ suc b then 1 else m) * (n * ((w C b) * (r C b)))
weighted-class w r b m split with m ≤ᵇ suc b in test
... | true = subst (m * count (Shape (suc w) (suc b)) (vectors n) ≤_)
    (trans (cong (n *_) (cong₂ _*_ (choose≡C w b) (choose≡C r b))) (sym (N.*-identityˡ _)))
    (N.≤-trans (N.*-monoˡ-≤ (count (Shape (suc w) (suc b)) (vectors n))
      (N.≤ᵇ⇒≤ m (suc b) (subst Data.Bool.Base.T (sym test) tt)))
      (N.≤-reflexive (run-count w r b split)))
  where open import Relation.Binary.PropositionalEquality using (cong₂)
... | false = subst (m * count (Shape (suc w) (suc b)) (vectors n) ≤_)
    (cong (m *_) (cong (n *_) (cong₂ _*_ (choose≡C w b) (choose≡C r b))))
    (N.*-monoʳ-≤ m (run-class-upper w r b split))
  where open import Relation.Binary.PropositionalEquality using (cong₂)

module Bound (w r threshold m : ℕ) (split : k ≡ w + r)
  (proper : suc w Data.Nat.Base.< n) where
  open import Data.Nat.Base using (_∸_)
  open import Probability.FixedWeight using (upto)
  open import HQC.ZeroRuns k prime using (zero-run-class)
  open AT.ShiftUnion (suc w) threshold using (tail)

  class : ℕ → ℕ
  class zero = 0
  class (suc b) = (if m ≤ᵇ suc b then 1 else m) * (n * ((w C b) * (r C b)))

  gate : ℕ → ℕ
  gate b = if threshold ≤ᵇ (suc w ∸ b) then 1 else 0

  term-bound : ∀ b → m * (gate b * count (Shape (suc w) b) (vectors n)) ≤ gate b * class b
  term-bound zero rewrite zero-run-class w proper | N.*-zeroʳ (gate 0) | N.*-zeroʳ m = N.≤-refl
  term-bound (suc b) with threshold ≤ᵇ (suc w ∸ suc b)
  ... | false rewrite N.*-zeroʳ m = N.≤-refl
  ... | true rewrite N.*-identityˡ (count (Shape (suc w) (suc b)) (vectors n)) | N.*-identityˡ (class (suc b)) = weighted-class w r b m split

  private
    sum-bound : ∀ a → m * upto (λ b → gate b * count (Shape (suc w) b) (vectors n)) a ≤ upto (λ b → gate b * class b) a
    sum-bound zero = term-bound zero
    sum-bound (suc a) = subst (_≤ upto (λ b → gate b * class b) (suc a))
      (sym (N.*-distribˡ-+ m _ _)) (N.+-mono-≤ (sum-bound a) (term-bound (suc a)))

  weighted-tail : m * tail ≤ upto (λ b → gate b * class b) n
  weighted-tail = sum-bound n

  open AT.DivisionFree w r threshold split proper using (all-shifts-count; all-shifts-count-def; upto-truncate)
  private
    module U = AT.ShiftUnion (suc w) threshold
    open import Data.Nat.Tactic.RingSolver using (solve-∀)
    reorder : ∀ a b c → a * (b * c) ≡ b * (a * c)
    reorder = solve-∀

  weighted-all-shifts : m * all-shifts-count ≤ suc k * upto (λ b → gate b * class b) n
  weighted-all-shifts = N.≤-trans
    (subst (λ z → m * z ≤ suc k * (m * tail)) (sym all-shifts-count-def)
      (subst (m * U.Pr (U.any-of (U.events U.nonzero-shifts)) ≤_)
        (reorder m (suc k) tail) (N.*-monoʳ-≤ m U.all-shifts-tail)))
    (N.*-monoʳ-≤ (suc k) weighted-tail)

  private
    open import Data.Empty using (⊥-elim)
    open import Data.Bool.Base using (T)
    gate-zero : ∀ a j → (threshold ≤ᵇ (suc w ∸ suc a)) ≡ false → a Data.Nat.Base.< j →
      gate j * class j ≡ 0
    gate-zero a j guard a<j with threshold ≤ᵇ (suc w ∸ j) in test
    ... | false = refl
    ... | true = ⊥-elim (subst T guard (N.≤⇒≤ᵇ (N.≤-trans
      (N.≤ᵇ⇒≤ threshold (suc w ∸ j) (subst T (sym test) tt))
      (N.∸-monoʳ-≤ (suc w) a<j))))

  weighted-truncated : ∀ a d → n ≡ a + d →
    (threshold ≤ᵇ (suc w ∸ suc a)) ≡ false →
    m * all-shifts-count ≤ suc k * upto (λ b → gate b * class b) a
  weighted-truncated a d n≡ guard = N.≤-trans weighted-all-shifts
    (N.≤-reflexive (cong (suc k *_) (trans
      (cong (upto (λ b → gate b * class b)) n≡)
      (upto-truncate _ a d (λ j → gate-zero a j guard)))))
