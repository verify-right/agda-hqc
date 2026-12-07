{-# OPTIONS --safe --without-K #-}
-- Consequence of a short recurrence at one more nonzero error node.
module HQC.BMNoRoot where

open import HQC.Byte
open import HQC.Field using (Distinct; ring; isZero-nonzero)
import HQC.SyndromeDecoder as S
open import HQC.Moments using (moment; weight; positive-sparse-zero; cancel-factor)
open import HQC.KeyEquation using (apply; apply-moment; weigh)
open import HQC.BMRecurrence using (weight≤length; reciprocal; window)
import HQC.BMReciprocal as Reciprocal
open import HQC.PolynomialAction using (shift)
open import HQC.TruncatedSeries using (conv)
open import HQC.Evaluator using (checks)
import HQC.ReedSolomon as RS
private module R = RS.L
import Polynomial.Newton ring as Newton
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Fin.Base as F using (Fin; zero; suc; fromℕ)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; lookup; head; replicate)
import Data.Vec.Properties as VP
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)

-- A zero coordinate leaves at most n nonzero entries in a word of length n+1.
weight-with-zero : ∀ {n} (as : Vec Byte (suc n)) (i : Fin (suc n)) → lookup as i ≡ 0𝔽 → weight as ≤ n
weight-with-zero (a ∷ as) zero eq with a ≟ 0𝔽
... | yes _ = weight≤length as
... | no ne = ⊥-elim (ne eq)
weight-with-zero {suc n} (a ∷ as) (suc i) eq with a ≟ 0𝔽
... | yes _ = N.m≤n⇒m≤1+n (weight-with-zero as i eq)
... | no _ = s≤s (weight-with-zero as i eq)

private
  eval-zero : ∀ n x → RS.eval (replicate n 0𝔽) x ≡ 0𝔽
  eval-zero zero x = refl
  eval-zero (suc n) x rewrite eval-zero n x | R.zeroʳ x = refl

-- A monic degree-at-most-t recurrence for t+1 distinct nonzero active
-- nodes cannot vanish at any of those nodes.
no-root : ∀ {t} (q : Vec Byte (suc t)) (xs es : Vec Byte (suc t)) →
  Distinct xs → (∀ i → lookup xs i ≢ 0𝔽) → (∀ i → lookup es i ≢ 0𝔽) →
  RS.last q ≡ 1𝔽 →
  (∀ j → j < t → apply q (moment xs es) (suc j) ≡ 0𝔽) →
  ∀ i → RS.eval q (lookup xs i) ≢ 0𝔽
no-root {t} q xs es distinct nonzero active monic recurrence i root = one-not-zero contradiction
  where
  as = weigh (RS.eval q) xs es
  at-root : lookup as i ≡ 0𝔽
  at-root = trans (VP.lookup-zipWith (λ x a → a ⊗ RS.eval q x) i xs es)
    (trans (cong (lookup es i ⊗_) root) (R.zeroʳ (lookup es i)))
  allzero : as ≡ replicate (suc t) 0𝔽
  allzero = positive-sparse-zero xs as distinct nonzero t (weight-with-zero as i at-root)
    (λ j lt → trans (sym (apply-moment q xs es (suc j))) (recurrence j lt))
  roots : ∀ j → RS.eval q (lookup xs j) ≡ 0𝔽
  roots j = cancel-factor (RS.eval q (lookup xs j)) (lookup es j) (active j)
    (trans (R.*-comm (RS.eval q (lookup xs j)) (lookup es j)) (trans (sym (VP.lookup-zipWith (λ x a → a ⊗ RS.eval q x) j xs es))
      (trans (cong (λ v → lookup v j) allzero) (VP.lookup-replicate j 0𝔽))))
  left = Newton.recover xs (RS.units xs distinct) (λ _ → 0𝔽) q (λ j → sym (roots j))
  right = Newton.recover xs (RS.units xs distinct) (λ _ → 0𝔽) (replicate (suc t) 0𝔽)
    (λ j → sym (eval-zero (suc t) (lookup xs j)))
  last-zero : RS.last q ≡ 0𝔽
  last-zero = trans (sym (left (fromℕ t))) (trans (right (fromℕ t)) (VP.lookup-replicate (fromℕ t) 0𝔽))
  contradiction : 1𝔽 ≡ 0𝔽
  contradiction = trans (sym monic) last-zero
  one-not-zero : 1𝔽 ≢ 0𝔽
  one-not-zero ()

private
  last-snoc : ∀ {n} (p : Vec Byte n) a → RS.last (p ∷ʳ a) ≡ a
  last-snoc [] a = refl
  last-snoc (b ∷ p) a = last-snoc p a

  reciprocal-monic : ∀ {n} (p : Vec Byte (suc n)) → head p ≡ 1𝔽 → RS.last (reciprocal p) ≡ 1𝔽
  reciprocal-monic (a ∷ p) norm = trans (last-snoc (reciprocal p) a) norm

-- Convert the causal syndrome recurrence into the forward recurrence used
-- by no-root. The returned polynomial is the reciprocal of the register.
no-root-causal : ∀ {t} (p : Vec Byte (suc t)) (xs es : Vec Byte (suc t)) →
  Distinct xs → (∀ i → lookup xs i ≢ 0𝔽) → (∀ i → lookup es i ≢ 0𝔽) →
  head p ≡ 1𝔽 →
  (∀ j → j < t → conv p (checks xs es) (t Data.Nat.Base.+ j) ≡ 0𝔽) →
  ∀ i → RS.eval (reciprocal p) (lookup xs i) ≢ 0𝔽
no-root-causal {t} p xs es distinct nonzero active norm rows =
  no-root (reciprocal p) xs es distinct nonzero active (reciprocal-monic p norm)
    (λ j lt → trans (shift (reciprocal p) (moment xs es) j)
      (trans (sym (window p (checks xs es) j)) (rows j lt)))

-- The decoder tests the register at the inverse node.
no-root-inverse : ∀ {t} (p : Vec Byte (suc t)) (xs es : Vec Byte (suc t)) →
  Distinct xs → (∀ i → lookup xs i ≢ 0𝔽) → (∀ i → lookup es i ≢ 0𝔽) →
  head p ≡ 1𝔽 →
  (∀ j → j < t → conv p (checks xs es) (t Data.Nat.Base.+ j) ≡ 0𝔽) →
  ∀ i → RS.eval p (inverse (lookup xs i)) ≢ 0𝔽
no-root-inverse {t} p xs es distinct nonzero active norm rows i root =
  no-root-causal p xs es distinct nonzero active norm rows i
    (trans (Reciprocal.reciprocal-eval p (lookup xs i) (nonzero i))
      (trans (cong ((lookup xs i HQC.Moments.^ t) ⊗_) root)
        (R.zeroʳ (lookup xs i HQC.Moments.^ t))))

-- Such a register leaves every active error symbol unchanged in the
-- executable correction step, independently of numerator and derivative.
correct-symbol-unchanged : ∀ {t} (p z odd : Vec Byte (suc t)) (xs es : Vec Byte (suc t)) →
  Distinct xs → (∀ i → lookup xs i ≢ 0𝔽) → (∀ i → lookup es i ≢ 0𝔽) →
  head p ≡ 1𝔽 →
  (∀ j → j < t → conv p (checks xs es) (t Data.Nat.Base.+ j) ≡ 0𝔽) →
  ∀ i v → S.correctSymbol p z odd (lookup xs i) v ≡ v
correct-symbol-unchanged p z odd xs es distinct nonzero active norm rows i v
  rewrite isZero-nonzero (RS.eval p (inverse (lookup xs i)))
    (no-root-inverse p xs es distinct nonzero active norm rows i) = refl
