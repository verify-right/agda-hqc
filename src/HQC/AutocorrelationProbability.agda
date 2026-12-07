{-# OPTIONS --safe --without-K #-}
-- Normalization of finite weighted event counts.
module HQC.AutocorrelationProbability where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List)
import Data.Fin.Base
import Data.Nat.Base
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
import Probability.FixedWeight as FW
import Probability.Games as G

-- A Boolean shell weight restricts a finite event count to the shell.
weighted-count : ∀ {A : Set} (event shell : A → Bool) (xs : List A) →
  G.Pr (λ x → if shell x then 1 else 0) xs event ≡
  FW.count (λ x → event x ∧ shell x) xs
weighted-count event shell xs = trans (FW.total-cong point xs)
  (sym (FW.count-total (λ x → event x ∧ shell x) xs))
  where
  point : ∀ x → (if shell x then 1 else 0) Data.Nat.Base.* G.[ event x ] ≡
    (if event x ∧ shell x then 1 else 0)
  point x with event x | shell x
  ... | true | true = refl
  ... | true | false = refl
  ... | false | true = refl
  ... | false | false = refl

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Rational.Base as Q using (NonZero; _*_)
open import Relation.Binary.PropositionalEquality using (cong)
import Probability.ConditionalWord as CW
import Probability.ConditionalList as CL
import Probability.Rational as R
open import Probability.Conditional using (given)

module Shell (n w : ℕ) (event : FW.Vector n → Bool) where
  module Sample = CW.Sample n
  shell : FW.Vector n → Bool
  shell v = FW.weight v ≡ᵇ w
  law-weights = Sample.weights
  law-event = λ i → event (Sample.word i)
  law-shell = λ i → shell (Sample.word i)

  -- Every admissible fixed-weight shell has positive conditioning mass.
  shell-nonzero : w Data.Nat.Base.≤ n → NonZero (R.Pr law-weights law-shell)
  shell-nonzero valid = QP.pos⇒nonZero (R.Pr law-weights law-shell) {{p-positive}}
    where
    open import Data.Nat.Base using (zero; suc; _<_; _≤_)
    open import Data.List.Base using (length; _∷_)
    open import Relation.Binary.PropositionalEquality using (subst)
    import Data.Rational.Properties as QP
    open import Probability.HypergeometricInverse using (choose-positive)

    shell-count : R.count law-shell ≡ FW.choose n w
    shell-count = trans (CL.count-lookup shell (Sample.x ∷ Sample.xs))
      (trans (cong (FW.count shell) (sym Sample.enumeration)) (FW.fixed-weight-count n w))

    count-positive : 0 < R.count law-shell
    count-positive = subst (0 <_) (sym shell-count) (choose-positive n w valid)

    count-q-positive : Q.Positive (R.ofℕ (R.count law-shell))
    count-q-positive with R.count law-shell | count-positive
    ... | suc m | _ = R.ofℕ-suc-positive m

    size = R.ofℕ (suc (length Sample.xs))
    size-positive = R.ofℕ-suc-positive (length Sample.xs)
    inverse = Q.1/_ size {{QP.pos⇒nonZero size {{size-positive}}}}
    p-positive : Q.Positive (R.Pr law-weights law-shell)
    p-positive = subst Q.Positive (sym (R.uniform-Pr (length Sample.xs) law-shell))
      (QP.pos*pos⇒pos inverse {{QP.1/pos⇒pos size {{size-positive}}}}
        (R.ofℕ (R.count law-shell)) {{count-q-positive}})

  -- A nonzero conditioning mass is required by the conditional-law API.
  normalized-count : .{{nz : NonZero (R.Pr law-weights law-shell)}} →
    given law-weights law-event law-shell Q.* R.ofℕ (n C w) ≡
    R.ofℕ (G.Pr (λ v → if shell v then 1 else 0) (FW.vectors n) event)
  normalized-count {{nz}} = trans
    (cong (given law-weights law-event law-shell Q.*_)
      (cong R.ofℕ (sym (trans (FW.fixed-weight-count n w) (FW.choose≡C n w)))))
    (trans (Sample.count-law event shell {{nz}})
      (cong R.ofℕ (sym (weighted-count event shell (FW.vectors n)))))

  normalized-valid : (valid : w Data.Nat.Base.≤ n) →
    given law-weights law-event law-shell {{shell-nonzero valid}} Q.* R.ofℕ (n C w) ≡
    R.ofℕ (G.Pr (λ v → if shell v then 1 else 0) (FW.vectors n) event)
  normalized-valid valid = normalized-count {{shell-nonzero valid}}

open import Data.Nat.Base using (suc)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
import HQC.AutocorrelationTail as A

module Cycle (k : ℕ) (prime : Prime (modulus k)) (w threshold : ℕ) where
  module Tail = A k prime
  module Union = Tail.ShiftUnion w threshold
  event = Union.any-of (Union.events Union.nonzero-shifts)
  module L = Shell (suc (suc k)) w event

  -- Exact normalization for the weight-w word law and the all-shift event.
  normalization : .{{nz : NonZero (R.Pr L.law-weights L.law-shell)}} →
    given L.law-weights L.law-event L.law-shell Q.* R.ofℕ (suc (suc k) C w) ≡
    R.ofℕ (Union.Pr event)
  normalization {{nz}} = L.normalized-count {{nz}}

  normalization-valid : (valid : w Data.Nat.Base.≤ suc (suc k)) →
    given L.law-weights L.law-event L.law-shell {{L.shell-nonzero valid}} Q.*
      R.ofℕ (suc (suc k) C w) ≡ R.ofℕ (Union.Pr event)
  normalization-valid valid = L.normalized-valid valid

open import Data.Nat.Base using (_+_; _<_)
open import Data.Rational.Base using (ℚ)

module Division (k : ℕ) (prime : Prime (modulus k)) (w r threshold : ℕ)
                (split : k ≡ w + r) (proper : suc w < suc (suc k)) where
  module P = Cycle k prime (suc w) threshold
  module Tail = A k prime
  module D = Tail.DivisionFree w r threshold split proper

  opaque
    probability : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} → ℚ
    probability {{nz}} = given P.L.law-weights P.L.law-event P.L.law-shell {{nz}}

    probability-def : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} →
      probability {{nz}} ≡ given P.L.law-weights P.L.law-event P.L.law-shell {{nz}}
    probability-def {{nz}} = refl

  count-law : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} →
    probability {{nz}} Q.* R.ofℕ (suc (suc k) C suc w) ≡ R.ofℕ D.all-shifts-count
  count-law {{nz}} = trans (cong (Q._* R.ofℕ (suc (suc k) C suc w)) (probability-def {{nz}}))
    (trans (P.normalization {{nz}}) (cong R.ofℕ (sym D.all-shifts-count-def)))

  -- A division-free integer certificate becomes a probability bound.
  probability-scaled : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} →
    ∀ multiplier → D.all-shifts-count Data.Nat.Base.* multiplier < (suc (suc k) C suc w) →
    probability {{nz}} Q.* R.ofℕ multiplier Q.< Q.1ℚ
  probability-scaled {{nz}} multiplier numeric = QP.*-cancelʳ-<-pos denominator positive
    (subst₂ Q._<_ (sym left) (sym (QP.*-identityˡ denominator)) (R.ofℕ-strict numeric))
    where
    import Data.Rational.Properties as QP
    open import Relation.Binary.PropositionalEquality using (subst; subst₂)
    open import Data.Rational.Tactic.RingSolver using (solve-∀)
    open import Probability.HypergeometricInverse using (ofℕ-mul; shell-positive)

    denominator = R.ofℕ (suc (suc k) C suc w)
    positive : Q.Positive denominator
    positive = subst Q.Positive (cong R.ofℕ (FW.choose≡C (suc (suc k)) (suc w)))
      (shell-positive (suc (suc k)) (suc w) (N.<⇒≤ proper))
    reorder : ∀ a b c → (a Q.* b) Q.* c ≡ (a Q.* c) Q.* b
    reorder = solve-∀
    left : (probability {{nz}} Q.* R.ofℕ multiplier) Q.* denominator ≡
      R.ofℕ (D.all-shifts-count Data.Nat.Base.* multiplier)
    left = trans (reorder (probability {{nz}}) (R.ofℕ multiplier) denominator)
      (trans (cong (Q._* R.ofℕ multiplier) (count-law {{nz}}))
        (sym (ofℕ-mul D.all-shifts-count multiplier)))

  module Certified (multiplier : ℕ)
    (numeric : D.all-shifts-count Data.Nat.Base.* multiplier < (suc (suc k) C suc w)) where
    scaled : .{{nz : NonZero (R.Pr P.L.law-weights P.L.law-shell)}} →
      probability {{nz}} Q.* R.ofℕ multiplier Q.< Q.1ℚ
    scaled {{nz}} = probability-scaled {{nz}} multiplier numeric

    scaled-valid : probability {{P.L.shell-nonzero (N.<⇒≤ proper)}} Q.* R.ofℕ multiplier Q.< Q.1ℚ
    scaled-valid = scaled {{P.L.shell-nonzero (N.<⇒≤ proper)}}

-- A joint law needs only the two marginal bounds; its coordinates need
-- not be independent.
module TwoKeyUnion {n : ℕ} (weights : R.Weights n)
  (first second : Data.Fin.Base.Fin n → Bool) (nonneg : R.Nonneg weights)
  (p : ℚ) (first-law : R.Pr weights first ≡ p) (second-law : R.Pr weights second ≡ p)
  (scale : ℕ) (single-bound : p Q.* R.ofℕ (2 Data.Nat.Base.* scale) Q.< Q.1ℚ) where

  open import Data.Bool.Base using (_∨_)
  open import Relation.Binary.PropositionalEquality using (subst)
  open import Data.Rational.Tactic.RingSolver using (solve-∀)
  open import Probability.HypergeometricInverse using (ofℕ-mul)
  import Data.Rational.Properties as QP

  scaled-union : R.Pr weights (λ i → first i ∨ second i) Q.* R.ofℕ scale Q.< Q.1ℚ
  scaled-union = QP.≤-<-trans upper (subst (Q._< Q.1ℚ) (sym identity) single-bound)
    where
    sum-bound : R.Pr weights (λ i → first i ∨ second i) Q.≤ p Q.+ p
    sum-bound = subst (R.Pr weights (λ i → first i ∨ second i) Q.≤_)
      (Relation.Binary.PropositionalEquality.cong₂ Q._+_ first-law second-law) (R.union-bound first second nonneg)
    upper : R.Pr weights (λ i → first i ∨ second i) Q.* R.ofℕ scale Q.≤ (p Q.+ p) Q.* R.ofℕ scale
    upper = QP.*-monoʳ-≤-nonNeg (R.ofℕ scale) {{Q.nonNegative (R.ofℕ-nonneg scale)}} sum-bound
    ring : ∀ a b → (a Q.+ a) Q.* b ≡ a Q.* (R.ofℕ 2 Q.* b)
    ring = solve-∀
    identity : (p Q.+ p) Q.* R.ofℕ scale ≡ p Q.* R.ofℕ (2 Data.Nat.Base.* scale)
    identity = trans (ring p (R.ofℕ scale)) (cong (p Q.*_) (sym (ofℕ-mul 2 scale)))

-- Package the marginal argument before substituting concrete parameters.
module CertifiedPair (k : ℕ) (prime : Prime (modulus k)) (w r threshold : ℕ)
  (split : k ≡ w + r) (proper : suc w < suc (suc k)) where
  module D = Division k prime w r threshold split proper
  module WithCertificate (scale : ℕ)
    (numeric : D.D.all-shifts-count Data.Nat.Base.* (2 Data.Nat.Base.* scale) < (suc (suc k) C suc w)) where
    module C = D.Certified (2 Data.Nat.Base.* scale) numeric
    single = D.probability {{D.P.L.shell-nonzero (N.<⇒≤ proper)}}
    module Pair {n} (weights : R.Weights n) (first second : Data.Fin.Base.Fin n → Bool)
      (nonneg : R.Nonneg weights) (first-law : R.Pr weights first ≡ single)
      (second-law : R.Pr weights second ≡ single) =
      TwoKeyUnion weights first second nonneg single first-law second-law scale C.scaled-valid
