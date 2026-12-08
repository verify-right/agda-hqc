{-# OPTIONS --safe --without-K #-}
-- A fixed wrong RM output is contained in one overlap event.
module HQC.Model2RivalFibre where

open import Data.Nat.Base using (ℕ; _*_; _≤_; _≤ᵇ_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; _∧_)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup; fromList)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst₂)
open import Relation.Nullary.Decidable using (does)
open import Probability.FixedWeight using (Vector; weight; common; vectors; count; overlap-law; weight-cong)
open import Probability.IncidenceSelection using (count-mono)
open import Probability.Finite using (does-true)
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
import HQC.MaximumLikelihood as ML
import HQC.UnsafeOverlap as Overlap
import HQC.ReedMullerUnflatten
import HQC.ShellReferenceHistogram as Hist
import HQC.ReedMullerShellHistogram
open import HQC.ReedMullerFailure using (Competitor; symbol)
open import HQC.TieFairness using (_⊞_; _⊕ˢ_; 0ˢ; ⊕-cancel; ⊕-self; shift)

-- A specified decoded output gives a nearest rival for the error block.
near-output : ∀ {d r} (e : RM.Block d r) (sent c : RM.Symbol d) →
  RM.decode (e ⊞ RM.encode r sent) ≡ (c ⊕ˢ sent) →
  RM.distance e c ≤ RM.distance e 0ˢ
near-output {r = r} e sent c decoded = subst₂ _≤_
  (trans (cong (RM.distance (e ⊞ RM.encode r sent)) decoded)
    (trans (shift e sent (c ⊕ˢ sent)) (cong (RM.distance e) (⊕-cancel c sent))))
  (trans (shift e sent sent) (cong (RM.distance e) (⊕-self sent)))
  (RM.nearest (e ⊞ RM.encode r sent) sent)

module Fibre (r shell : ℕ) (block : Vector (V.len 7 r) → RM.Block 7 r)
  (flat : ∀ e i → lookup (V.flatten (block e)) i ≡ e i)
  (sent : RM.Symbol 7) (rival : Competitor) where

  c = symbol rival
  support = V.codeword r c
  threshold = 32 * r

  fibre : Vector (V.len 7 r) → Bool
  fibre e = (weight e ≡ᵇ shell) ∧ does (RM.decode (block e ⊞ RM.encode r sent) ML.≟ (c ⊕ˢ sent))

  hit : Vector (V.len 7 r) → Bool
  hit e = (weight e ≡ᵇ shell) ∧ (threshold ≤ᵇ common support e)

  private
    truth : ∀ {b : Bool} → T b → b ≡ true
    truth {true} _ = refl

    left : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true
    left {true} {true} _ = refl

    right : ∀ {a b : Bool} → a ∧ b ≡ true → b ≡ true
    right {true} {true} _ = refl

    combine : ∀ {a b : Bool} → a ≡ true → b ≡ true → a ∧ b ≡ true
    combine refl refl = refl

    included : ∀ e → fibre e ≡ true → hit e ≡ true
    included e h = combine (left h) (truth (N.≤⇒≤ᵇ
      (subst₂ _≤_ refl (weight-cong (λ i → cong (support i Data.Bool.Base.∧_) (flat e i)))
        (Overlap.balanced-close r (block e) rival
          (near-output (block e) sent c (does-true (RM.decode (block e ⊞ RM.encode r sent) ML.≟ (c ⊕ˢ sent)) (right h)))))))

  -- This includes tie cases; it does not assume random tie-breaking.
  bound : count fibre (vectors (V.len 7 r)) ≤ Hist.histogram support shell threshold
  bound = N.≤-trans (count-mono fibre hit (vectors (V.len 7 r)) included)
    (N.≤-reflexive (overlap-law support shell (λ j → threshold ≤ᵇ j)))

  -- All balanced rivals have the same overlap histogram.
  weak-bound : count fibre (vectors (V.len 7 r)) ≤
    HQC.ReedMullerShellHistogram.balanced r shell threshold
  weak-bound = N.≤-trans bound (N.≤-reflexive (balanced-histogram rival))
    where
    open import Probability.WordMoments using (zeros-∸)
    balanced-histogram : ∀ p → Hist.histogram (V.codeword r (symbol p)) shell threshold ≡
      HQC.ReedMullerShellHistogram.balanced r shell threshold
    balanced-histogram ((s , nz) , bit) rewrite zeros-∸ (V.codeword r (s , bit)) | V.non-constant-weight r s bit nz = refl

-- The vector-to-block reconstruction discharges the representation premise.
module Concrete (r shell : ℕ) (sent : RM.Symbol 7) (rival : Competitor) =
  Fibre r shell (HQC.ReedMullerUnflatten.block {d = 7} {r = r})
    (HQC.ReedMullerUnflatten.flat {d = 7} {r = r}) sent rival

open import Data.Nat.Base using (_<_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Probability.FixedWeight using (count-none)
import HQC.RivalEnumeration as Enumeration

-- Below half the all-ones weight, its output fibre is empty.
module Ones (r shell : ℕ) (below : shell < 64 * r) (sent : RM.Symbol 7) where
  block = HQC.ReedMullerUnflatten.block {d = 7} {r = r}
  fibre : Vector (V.len 7 r) → Bool
  fibre e = (weight e ≡ᵇ shell) ∧
    does (RM.decode (block e ⊞ RM.encode r sent) ML.≟ (Enumeration.ones ⊕ˢ sent))

  private
    left : ∀ {a b : Bool} → a ∧ b ≡ true → a ≡ true
    left {true} {true} _ = refl
    right : ∀ {a b : Bool} → a ∧ b ≡ true → b ≡ true
    right {true} {true} _ = refl

    absent : ∀ e → fibre e ≡ false
    absent e with fibre e in test
    ... | false = refl
    ... | true = ⊥-elim (N.<-irrefl refl (N.<-≤-trans below at-least))
      where
      shell-eq : weight e ≡ shell
      shell-eq = N.≡ᵇ⇒≡ (weight e) shell (subst T (sym (left test)) tt)
      output-eq : RM.decode (block e ⊞ RM.encode r sent) ≡ (Enumeration.ones ⊕ˢ sent)
      output-eq = does-true (RM.decode (block e ⊞ RM.encode r sent) ML.≟ (Enumeration.ones ⊕ˢ sent)) (right test)
      flat-weight : weight (lookup (V.flatten (block e))) ≡ weight e
      flat-weight = weight-cong (HQC.ReedMullerUnflatten.flat {d = 7} {r = r} e)
      at-least : 64 * r ≤ shell
      at-least = subst₂ _≤_ refl (trans flat-weight shell-eq)
        (Overlap.ones-close r (block e) (near-output (block e) sent Enumeration.ones output-eq))

  empty : count fibre (vectors (V.len 7 r)) ≡ 0
  empty = count-none fibre absent (vectors (V.len 7 r))

open import Data.Nat.Base using (z≤n)
open import Data.Sum.Base using (inj₁; inj₂)
open import HQC.ReedMullerFailure using (competitors)

-- Every nonzero output difference is either balanced or the all-ones word.
-- Thus the same weak-overlap histogram bounds every nonzero output fibre
-- on shells below the all-ones decoding threshold.
module Nonzero (r shell : ℕ) (below : shell < 64 * r) (sent : RM.Symbol 7) where
  block = HQC.ReedMullerUnflatten.block {d = 7} {r = r}
  fibre : RM.Symbol 7 → Vector (V.len 7 r) → Bool
  fibre c e = (weight e ≡ᵇ shell) ∧
    does (RM.decode (block e ⊞ RM.encode r sent) ML.≟ (c ⊕ˢ sent))

  bound : ∀ c → c Relation.Binary.PropositionalEquality.≢ 0ˢ →
    count (fibre c) (vectors (V.len 7 r)) ≤
      HQC.ReedMullerShellHistogram.balanced r shell (32 * r)
  bound c nz with Enumeration.complete c nz
  ... | inj₁ eq = subst (λ q → count (fibre q) (vectors (V.len 7 r)) ≤
      HQC.ReedMullerShellHistogram.balanced r shell (32 * r)) (sym eq)
    (subst (_≤ HQC.ReedMullerShellHistogram.balanced r shell (32 * r))
      (sym (Ones.empty r shell below sent)) z≤n)
  ... | inj₂ (i , eq) = subst (λ q → count (fibre q) (vectors (V.len 7 r)) ≤
      HQC.ReedMullerShellHistogram.balanced r shell (32 * r)) eq
    (Concrete.weak-bound r shell sent (lookup (fromList competitors) i))
