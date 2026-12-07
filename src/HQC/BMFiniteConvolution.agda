{-# OPTIONS --safe --without-K #-}
-- Finite convolution identities used by the Berlekamp–Massey invariant.
module HQC.BMFiniteConvolution where

open import HQC.Byte
open import HQC.PolynomialAction using (Stream)
open import HQC.TruncatedSeries using (conv; conv-cong)
open import HQC.TruncatedSeriesCommutation using (conv-commute)
open import HQC.BMRegisters using (pair; Beyond; prefix; realise)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _∸_; z≤n; s≤s; s≤s⁻¹)
import Data.Nat.Properties as N
import HQC.ReedSolomon as RS
private module R = RS.L
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong; cong₂; refl; subst)

-- Truncating two bounded coefficient streams preserves their action, so
-- their two convolution operators commute on every finite prefix.
pair-commute : ∀ d e (f g y : Stream) → Beyond d f → Beyond e g → ∀ j →
  pair f (pair g y) j ≡ pair g (pair f y) j
pair-commute d e f g y fd gd j =
  trans (sym (realise d f fd (pair g y) j))
    (trans (conv-cong (prefix d f) (λ i → sym (realise e g gd y i)) j)
      (trans (conv-commute (prefix d f) (prefix e g) y j)
        (trans (conv-cong (prefix e g) (λ i → realise d f fd y i) j)
          (realise e g gd (pair f y) j))))

-- A finite convolution coefficient vanishes if each contributing term
-- vanishes. No condition is imposed outside the index interval 0..j.
pair-zero-on : ∀ (f y : Stream) j →
  (∀ i → i ≤ j → f i ⊗ y (j ∸ i) ≡ 0𝔽) → pair f y j ≡ 0𝔽
pair-zero-on f y zero terms = cong (_⊕ 0𝔽) (terms 0 z≤n)
pair-zero-on f y (suc j) terms = cong₂ _⊕_ (terms 0 z≤n)
  (pair-zero-on (λ i → f (suc i)) y j (λ i le → terms (suc i) (s≤s le)))

-- When all non-head terms vanish, a normalized convolution returns its
-- input at the current position.
pair-head : ∀ (p y : Stream) j → p 0 ≡ 1𝔽 →
  (∀ i → suc i ≤ j → p (suc i) ⊗ y (j ∸ suc i) ≡ 0𝔽) → pair p y j ≡ y j
pair-head p y zero norm terms = trans (cong (_⊕ 0𝔽) (trans (cong (_⊗ y 0) norm) (R.*-identityˡ (y 0))))
  (R.+-identityʳ (y 0))
pair-head p y (suc j) norm terms = trans
  (cong₂ _⊕_ (trans (cong (_⊗ y (suc j)) norm) (R.*-identityˡ (y (suc j))))
    (pair-zero-on (λ i → p (suc i)) y j (λ i le → terms i (s≤s le))))
  (R.+-identityʳ (y (suc j)))

-- A known recurrence on a finite prefix forces the current discrepancy
-- to vanish once the candidate has already accumulated enough zero rows.
finite-discrepancy-zero : ∀ d t m end (f p y : Stream) →
  Beyond (suc d) f → Beyond (suc t) p → p 0 ≡ 1𝔽 →
  (∀ j → d ≤ j → j < m → pair f y j ≡ 0𝔽) →
  (∀ j → t ≤ j → j < end → pair p y j ≡ 0𝔽) →
  d + t ≤ m → m < end → pair f y m ≡ 0𝔽
finite-discrepancy-zero d t m end f p y fd pd norm fzero pzero enough m<end =
  trans (sym head) (trans (sym (pair-commute (suc d) (suc t) f p y fd pd m)) left)
  where
  left : pair f (pair p y) m ≡ 0𝔽
  left = pair-zero-on f (pair p y) m terms
    where
    terms : ∀ i → i ≤ m → f i ⊗ pair p y (m ∸ i) ≡ 0𝔽
    terms i i≤m with i N.≤? d
    ... | yes i≤d = trans (cong (f i ⊗_) (pzero (m ∸ i) lower (N.≤-<-trans (N.m∸n≤m m i) m<end))) (R.zeroʳ (f i))
      where
      lower : t ≤ m ∸ i
      lower = N.m+n≤o⇒m≤o∸n t (N.≤-trans (N.+-monoʳ-≤ t i≤d)
        (subst (_≤ m) (N.+-comm d t) enough))
    ... | no i≰d = trans (cong (_⊗ pair p y (m ∸ i)) (fd i (N.≰⇒> i≰d))) (R.zeroˡ (pair p y (m ∸ i)))

  head : pair p (pair f y) m ≡ pair f y m
  head = pair-head p (pair f y) m norm terms
    where
    terms : ∀ i → suc i ≤ m → p (suc i) ⊗ pair f y (m ∸ suc i) ≡ 0𝔽
    terms i i≤m with suc i N.≤? t
    ... | yes i≤t = trans (cong (p (suc i) ⊗_) (fzero (m ∸ suc i) lower upper)) (R.zeroʳ (p (suc i)))
      where
      lower : d ≤ m ∸ suc i
      lower = N.m+n≤o⇒m≤o∸n d (N.≤-trans (N.+-monoʳ-≤ d i≤t) enough)
      upper : m ∸ suc i < m
      upper = N.∸-monoʳ-< {m = m} {n = suc i} {o = 0} (s≤s z≤n) i≤m
    ... | no i≰t = trans (cong (_⊗ pair f y (m ∸ suc i)) (pd (suc i) (N.≰⇒> i≰t))) (R.zeroˡ (pair f y (m ∸ suc i)))

-- If the current discrepancy is nonzero, the shifted backup degree fits
-- within the degree of the known recurrence.
finite-fit : ∀ d b t m end (f p y : Stream) →
  Beyond (suc d) f → Beyond (suc t) p → p 0 ≡ 1𝔽 →
  (∀ j → d ≤ j → j < m → pair f y j ≡ 0𝔽) →
  (∀ j → t ≤ j → j < end → pair p y j ≡ 0𝔽) →
  m < end → d + b ≡ suc m → pair f y m ≢ 0𝔽 → b ≤ t
finite-fit d b t m end f p y fd pd norm fzero pzero m<end balance active =
  N.≮⇒≥ (λ t<b → active (finite-discrepancy-zero d t m end f p y fd pd norm fzero pzero
    (s≤s⁻¹ (N.≤-trans (N.+-monoʳ-< d t<b) (N.≤-reflexive balance))) m<end))
