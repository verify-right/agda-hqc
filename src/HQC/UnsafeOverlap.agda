{-# OPTIONS --safe --without-K #-}
-- Translate the unsafe nearest-rival witness to a support-overlap bound.
module HQC.UnsafeOverlap where

open import Data.Bool.Base using (Bool; false; true; _xor_; _∧_)
import Data.Bool.Properties as BP
open import Data.Product.Base using (_,_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
import Data.Nat.Properties as N
import Data.Fin.Base
open import Data.Vec.Base using (Vec; []; _∷_; _++_; replicate; lookup; zipWith)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
open import HQC.TieFairness using (0ˢ)
open import Probability.FixedWeight using (Vector; weight; common; weight-cong)
open import Probability.WordMoments using (xor-weight)

private
  replicate-++ : ∀ (m n : ℕ) (b : Bool) → replicate m b ++ replicate n b ≡ replicate (m + n) b
  replicate-++ zero n b = refl
  replicate-++ (suc m) n b = cong (b ∷_) (replicate-++ m n b)

  constant-flat : ∀ d r b → V.flatten (RM.encode r (replicate d false , b)) ≡ replicate (V.len d r) b
  constant-flat zero r b = refl
  constant-flat (suc d) r b = trans (cong₂ _++_ (constant-flat d r b) (constant-flat d r b))
    (replicate-++ (V.len d r) (V.len d r) b)

  word-constant : ∀ d r b (i : Data.Fin.Base.Fin (V.len d r)) → V.codeword r (replicate d false , b) i ≡ b
  word-constant d r b i = trans (cong (λ v → lookup v i) (constant-flat d r b)) (VP.lookup-replicate i b)

  distance-vector : ∀ {d r} (e : RM.Block d r) c → RM.distance e c ≡
    weight (λ i → lookup (V.flatten e) i xor V.codeword r c i)
  distance-vector e c = trans (V.distance-weight e c) (weight-cong (λ i → VP.lookup-zipWith _xor_ i (V.flatten e) (V.flatten (RM.encode _ c))))

  distance-zero : ∀ {d r} (e : RM.Block d r) → RM.distance e 0ˢ ≡ weight (lookup (V.flatten e))
  distance-zero {d} {r} e = trans (distance-vector e 0ˢ) (weight-cong (λ i → trans
    (cong (lookup (V.flatten e) i xor_) (word-constant d r false i)) (BP.xor-identityʳ (lookup (V.flatten e) i))))

  common-comm : ∀ {n} (x y : Vector n) → common x y ≡ common y x
  common-comm x y = weight-cong (λ i → BP.∧-comm (x i) (y i))

-- Flattening preserves the decoder distances used by overlap arguments.
distance-vector-form : ∀ {d r} (e : RM.Block d r) c → RM.distance e c ≡
  weight (λ i → lookup (V.flatten e) i xor V.codeword r c i)
distance-vector-form = distance-vector

distance-zero-form : ∀ {d r} (e : RM.Block d r) →
  RM.distance e 0ˢ ≡ weight (lookup (V.flatten e))
distance-zero-form = distance-zero

-- A rival at least as close as zero has overlap at least half its weight.
close-overlap : ∀ {d r} (e : RM.Block d r) c → RM.distance e c ≤ RM.distance e 0ˢ →
  weight (V.codeword r c) ≤ 2 * common (V.codeword r c) (lookup (V.flatten e))
close-overlap e c near = N.+-cancelˡ-≤ (weight bits) _ _
  (subst₂ _≤_ (xor-weight bits cw) (cong (weight bits +_) (cong (2 *_) (common-comm bits cw)))
    (N.+-monoˡ-≤ (2 * common bits cw) close))
  where
  bits = lookup (V.flatten e)
  cw = V.codeword _ c
  close : weight (λ i → bits i xor cw i) ≤ weight bits
  close = subst₂ _≤_ (distance-vector e c) (distance-zero e) near

open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import HQC.ReedMullerFailure using (Competitor; symbol)
open import HQC.RivalEnumeration using (ones)
open import Data.Product.Base using (_,_)

private
  weight-ones : ∀ n → weight {n} (λ _ → true) ≡ n
  weight-ones zero = refl
  weight-ones (suc n) = cong suc (weight-ones n)

  twice-32 : ∀ r → 2 * (32 * r) ≡ 64 * r
  twice-32 = solve-∀

  len-law : ∀ d r → V.len d r ≡ (2 ^ d) * r
  len-law zero r = sym (N.+-identityʳ r)
  len-law (suc d) r = trans (cong₂ _+_ (len-law d r) (len-law d r)) (double (2 ^ d) r)
    where
    double : ∀ a b → a * b + a * b ≡ (2 * a) * b
    double = solve-∀

  twice-64 : ∀ r → 2 * (64 * r) ≡ V.len 7 r
  twice-64 r = trans (twice r) (sym (len-law 7 r))
    where
    twice : ∀ a → 2 * (64 * a) ≡ 128 * a
    twice = solve-∀

  ones-weight : ∀ r → weight (V.codeword r ones) ≡ V.len 7 r
  ones-weight r = trans (weight-cong (word-constant 7 r true)) (weight-ones (V.len 7 r))

  ones-common : ∀ {r} (bits : Vector (V.len 7 r)) → common (V.codeword r ones) bits ≡ weight bits
  ones-common {r} bits = weight-cong (λ i → cong (_∧ bits i) (word-constant 7 r true i))

-- Length of the flattened repeated RM block.
length-power : ∀ d r → V.len d r ≡ (2 ^ d) * r
length-power = len-law

-- Concrete thresholds for the balanced and all-ones rivals.
balanced-close : ∀ r (e : RM.Block 7 r) (c : Competitor) →
  RM.distance e (symbol c) ≤ RM.distance e 0ˢ →
  32 * r ≤ common (V.codeword r (symbol c)) (lookup (V.flatten e))
balanced-close r e ((s , nonzero) , bit) near = N.*-cancelˡ-≤ 2
  (subst₂ _≤_ (sym (twice-32 r)) refl
    (subst₂ _≤_ (V.non-constant-weight r s bit nonzero) refl (close-overlap e (s , bit) near)))

ones-close : ∀ r (e : RM.Block 7 r) → RM.distance e ones ≤ RM.distance e 0ˢ →
  64 * r ≤ weight (lookup (V.flatten e))
ones-close r e near = N.*-cancelˡ-≤ 2
  (subst₂ _≤_ (sym (twice-64 r)) (cong (2 *_) (ones-common {r = r} (lookup (V.flatten e))))
    (subst₂ _≤_ (ones-weight r) refl (close-overlap e ones near)))
