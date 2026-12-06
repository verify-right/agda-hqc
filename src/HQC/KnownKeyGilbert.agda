{-# OPTIONS --safe --without-K #-}
-- Construct a code avoiding all same-key HQC differences.
-- Related: Theorem 1 of https://eprint.iacr.org/2025/648.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (Bool; true)
open import Data.Vec.Base using (Vec; lookup)
open import Probability.FixedWeight using (weight)
open import Data.Nat.Base using (_≡ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module HQC.KnownKeyGilbert (predN w wr : ℕ)
  (secret error : Vec Bool (suc predN))
  (secret-weight : (weight (lookup secret) ≡ᵇ w) ≡ true)
  (error-weight : (weight (lookup error) ≡ᵇ wr) ≡ true) where

open import Data.Nat.Base using (_≤_; _*_; _^_)
import Data.Nat.Properties as N
import Data.Bool.Properties as B
open import Data.Vec.Base as V using ([]; _∷_; tabulate)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; does)
open import Coding.Binary using (Word; _≐_; zero)
open import Probability.Finite using (Finite)
open import Probability.FixedWeight using (count; count-total; choose; upto)
open import Probability.TupleImages using (valid)
import Coding.GilbertConstruction as G
import HQC.DifferenceCount predN w wr as Global
import HQC.SameKeyDifferenceCount predN w wr as Same
import HQC.SameKeyShellCount predN w wr as Shell

n = suc predN
D : Word n → Set
D x = Same.image (tabulate x) ≡ true

D? : ∀ x → Dec (D x)
D? x = B._≟_ (Same.image (tabulate x)) true

respects : ∀ {a b} → a ≐ b → D a → D b
respects eq = subst (λ v → Same.image v ≡ true) (VP.tabulate-cong eq)

private
  repeated : Same.Tuple
  repeated = secret ∷ secret ∷ error ∷ error ∷ error ∷ error ∷ error ∷ error ∷ []
  repeated-valid : valid Same.component repeated ≡ true
  repeated-valid rewrite secret-weight | error-weight = refl
  repeated-zero : Same.difference repeated ≡ tabulate zero
  repeated-zero = VP.tabulate-cong (λ i → B.xor-same (Global.Core.noise (lookup secret) (lookup secret)
    (lookup error) (lookup error) (lookup error) i))

contains-zero : D zero
contains-zero = subst (λ v → Same.image v ≡ true) repeated-zero (Same.complete repeated repeated-valid)

module Construction = G D D? respects contains-zero
open Construction using (constructed; code-size; difference-size) public

private
  decision-bit : ∀ b → does (B._≟_ b true) ≡ b
  decision-bit true = refl
  decision-bit Data.Bool.Base.false = refl

  difference-count : difference-size ≡ count Same.image (Finite.elements Same.W)
  difference-count = trans (Finite.sum-cong Same.W (λ v → cong (λ z → if z then 1 else 0)
    (trans (decision-bit (Same.image (tabulate (lookup v)))) (cong Same.image (VP.tabulate∘lookup v)))))
    (sym (count-total Same.image (Finite.elements Same.W)))
    where open import Data.Bool.Base using (if_then_else_)

-- A denominator-free version of the key-aware Gilbert size guarantee.
size-bound : 2 ^ n ≤ code-size * (choose n w ^ 2 * (upto (λ j → choose n (2 * j)) wr) ^ 3)
size-bound = N.≤-trans Construction.size-bound
  (N.*-monoʳ-≤ code-size (N.≤-trans (N.≤-reflexive difference-count) Shell.theorem-1-count))

-- A context consists of the two known secret words. An error is a noise
-- word generated with those secrets and three fixed-weight inputs.
open import Coding.Binary using (_⊞_; _xor_)
open import Data.Product.Base using (_,_)
import Coding.ContextualCorrection as CC

Context = Vec (Vec Bool n) 2
Code = Construction.Code.carrier constructed

record Error (key : Context) (u : Word n) : Set where
  field
    r₁ r₂ e : Vec Bool n
    x-valid : (weight (lookup (V.head key)) ≡ᵇ w) ≡ true
    y-valid : (weight (lookup (V.head (V.tail key))) ≡ᵇ w) ≡ true
    r₁-valid : (weight (lookup r₁) ≡ᵇ wr) ≡ true
    r₂-valid : (weight (lookup r₂) ≡ᵇ wr) ≡ true
    e-valid : (weight (lookup e) ≡ᵇ wr) ≡ true
    output : ∀ i → u i ≡ Global.Core.noise (lookup (V.head key)) (lookup (V.head (V.tail key)))
      (lookup r₁) (lookup r₂) (lookup e) i
open Error
module Correct = CC Error Code

private
  same-context-safe : ∀ key u → Code u → Correct.Difference key u → u ≐ zero
  same-context-safe (x ∷ y ∷ []) u cu (a , ea , b , eb , sum) =
    Construction.Code.avoids constructed u cu (subst (λ z → Same.image z ≡ true) (sym image-eq) (Same.complete tuple tuple-valid))
    where
    tuple : Same.Tuple
    tuple = x ∷ y ∷ r₁ ea ∷ r₂ ea ∷ e ea ∷ r₁ eb ∷ r₂ eb ∷ e eb ∷ []
    tuple-valid : valid Same.component tuple ≡ true
    tuple-valid rewrite x-valid ea | y-valid ea | r₁-valid ea | r₂-valid ea | e-valid ea |
      r₁-valid eb | r₂-valid eb | e-valid eb = refl
    image-eq : tabulate u ≡ Same.difference tuple
    image-eq = VP.tabulate-cong (λ i → trans (sum i) (Relation.Binary.PropositionalEquality.cong₂ _xor_ (output ea i) (output eb i)))

-- The constructed code uniquely corrects every error in each known context.
unique-correction : ∀ key c d a b → Code c → Code d → Error key a → Error key b →
  (c ⊞ a) ≐ (d ⊞ b) → c ≐ d
unique-correction = Correct.sufficient
  (Coding.SubspaceExtension.Subspace.closed (Construction.Code.space constructed)) same-context-safe
  where import Coding.SubspaceExtension
