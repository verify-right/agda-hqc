{-# OPTIONS --safe --without-K #-}
-- Nonzero cardinal weights and uniqueness of an exceptional pivot.
module HQC.BMBarycentricPivot where

open import HQC.Byte
open import HQC.Field using (ring; Distinct)
open import HQC.Moments using (moment; sparse-zero; _^_)
open import HQC.BMNoRoot using (weight-with-zero)
import HQC.BMInterpolationWeights as W
import HQC.ReedSolomon as RS
private module R = RS.L
open import Algebra.FiniteSums ring using (sum; sum-cong; sum-zero)
open import Data.Nat.Base using (ℕ; zero; suc; _<_)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; lookup; tabulate; replicate)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

private
  moment-sum : ∀ {n} (xs es : Vec Byte n) j →
    moment xs es j ≡ sum n (λ i → lookup es i ⊗ (lookup xs i ^ j))
  moment-sum [] [] j = refl
  moment-sum (x ∷ xs) (e ∷ es) j = cong ((e ⊗ (x ^ j)) ⊕_) (moment-sum xs es j)

module Weights {t : ℕ} (xs : Vec Byte (suc t)) (distinct : Distinct xs) where
  module L = W.Leading xs (RS.units xs distinct)
  ws = tabulate L.weight

  private
    moments-zero : ∀ j → j < t → moment xs ws j ≡ 0𝔽
    moments-zero j lt = trans (moment-sum xs ws j)
      (trans (sum-cong (suc t) _ _ (λ i → trans
        (cong (_⊗ (lookup xs i ^ j)) (VP.lookup∘tabulate L.weight i))
        (trans (R.*-comm (L.weight i) (lookup xs i ^ j))
          (cong (λ z → (lookup xs i ^ z) ⊗ L.weight i) (sym (FP.toℕ-fromℕ< lt))))))
        (L.lower (F.fromℕ< lt)))

  -- No cardinal weight vanishes: otherwise sparse recovery would force
  -- all weights to vanish, contradicting the top-degree identity.
  nonzero : ∀ i → L.weight i ≢ 0𝔽
  nonzero i wi = one≢zero contradiction
    where
    zi : lookup ws i ≡ 0𝔽
    zi = trans (VP.lookup∘tabulate L.weight i) wi
    allzero : ws ≡ replicate (suc t) 0𝔽
    allzero = sparse-zero xs ws distinct t (weight-with-zero ws i zi) moments-zero
    zero-weight : ∀ j → L.weight j ≡ 0𝔽
    zero-weight j = trans (sym (VP.lookup∘tabulate L.weight j))
      (trans (cong (λ v → lookup v j) allzero) (VP.lookup-replicate j 0𝔽))
    contradiction : 1𝔽 ≡ 0𝔽
    contradiction = trans (sym L.top) (trans (sum-cong (suc t) _ _
      (λ j → trans (cong (lookup xs j ^ t ⊗_) (zero-weight j)) (R.zeroʳ (lookup xs j ^ t)))) (sum-zero (suc t)))
    one≢zero : 1𝔽 ≢ 0𝔽
    one≢zero ()

open import HQC.Field using (inverse-law)
open import HQC.Moments using (cancel-factor)
open import HQC.BMPivotScalar using (pivot-unique)
import HQC.BMBarycentric as B

private
  open import Algebra.Solver.Ring.NaturalCoefficients.Default R.commutativeSemiring
    using (solve; _:*_; _:=_)

  one≢zero : 1𝔽 ≢ 0𝔽
  one≢zero ()

  product-nz : ∀ a b → a ≢ 0𝔽 → b ≢ 0𝔽 → a ⊗ b ≢ 0𝔽
  product-nz a b anz bnz eq = anz (cancel-factor a b bnz eq)

  inverse-nz : ∀ a → a ≢ 0𝔽 → inverse a ≢ 0𝔽
  inverse-nz a anz invzero = one≢zero (trans (sym (inverse-law a anz))
    (trans (cong (a ⊗_) invzero) (R.zeroʳ a)))

  inverse-product : ∀ a b → a ≢ 0𝔽 → b ≢ 0𝔽 → inverse (a ⊗ b) ≡ inverse a ⊗ inverse b
  inverse-product a b anz bnz = trans (sym (R.*-identityʳ v))
    (trans (cong (v ⊗_) (sym (trans (cong₂ _⊗_ (inverse-law a anz) (inverse-law b bnz)) (R.*-identityˡ 1𝔽))))
      (trans (solve 5 (λ v a b ia ib → v :* ((a :* ia) :* (b :* ib)) :=
        ((a :* b) :* v) :* (ia :* ib)) refl v a b (inverse a) (inverse b))
        (trans (cong (_⊗ (inverse a ⊗ inverse b)) (inverse-law (a ⊗ b) (product-nz a b anz bnz)))
          (R.*-identityˡ (inverse a ⊗ inverse b)))))
    where v = inverse (a ⊗ b)

module First {t : ℕ} (β : Byte) (xs : Vec Byte t) (es : Vec Byte t)
  (distinct : Distinct (β ∷ xs)) (βnz : β ≢ 0𝔽)
  (nonzero : ∀ i → lookup (β ∷ xs) i ≢ 0𝔽)
  (active : ∀ i → lookup es i ≢ 0𝔽) where

  module L = W.Leading (β ∷ xs) (RS.units (β ∷ xs) distinct)
  module NZ = Weights (β ∷ xs) distinct
  coefficient : Byte
  coefficient = (L.weight F.zero ⊗ L.weight F.zero) ⊗ inverse β

  coefficient-nz : coefficient ≢ 0𝔽
  coefficient-nz = product-nz _ _ (product-nz _ _ (NZ.nonzero F.zero) (NZ.nonzero F.zero)) (inverse-nz β βnz)

  offset : Byte
  offset = sum t (λ i →
    (L.weight (F.suc i) ⊗ inverse (lookup es i ⊗ lookup xs i)) ⊗ L.weight (F.suc i))

  module For (e : Byte) (enz : e ≢ 0𝔽) where
    errors = e ∷ es
    all-active : ∀ i → lookup errors i ≢ 0𝔽
    all-active F.zero = enz
    all-active (F.suc i) = active i
    module C = B.Construction (β ∷ xs) errors distinct nonzero all-active

    pivot-term : C.values F.zero ⊗ L.weight F.zero ≡ coefficient ⊗ inverse e
    pivot-term = trans (cong (λ z → (L.weight F.zero ⊗ z) ⊗ L.weight F.zero)
      (inverse-product e β enz βnz))
      (solve 4 (λ w ib ie dummy → (w :* (ie :* ib)) :* w := ((w :* w) :* ib) :* ie)
        refl (L.weight F.zero) (inverse β) (inverse e) 1𝔽)

    split : C.D ≡ (coefficient ⊗ inverse e) ⊕ offset
    split = trans (sym C.leading) (cong (_⊕ offset) pivot-term)

  -- Holding the other magnitudes fixed leaves at most one exceptional pivot.
  unique : ∀ x y (xnz : x ≢ 0𝔽) (ynz : y ≢ 0𝔽) →
    For.C.D x xnz ≡ 0𝔽 → For.C.D y ynz ≡ 0𝔽 → x ≡ y
  unique x y xnz ynz dx dy = pivot-unique coefficient offset x y coefficient-nz xnz ynz
    (trans (sym (For.split x xnz)) dx) (trans (sym (For.split y ynz)) dy)
