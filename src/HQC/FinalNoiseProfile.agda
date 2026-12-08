{-# OPTIONS --safe --without-K #-}
-- The shared weight constraint for finite colour profiles.
module HQC.FinalNoiseProfile where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; tail)
open import Probability.Colours using (part; same)
import Probability.Weights N.+-*-commutativeSemiring as W

private
  rearrange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  rearrange = solve-∀

  sum-add : ∀ {m} (f g : Fin m → ℕ) → W.sum (λ i → f i + g i) ≡ W.sum f + W.sum g
  sum-add {zero} f g = refl
  sum-add {suc m} f g = trans (cong (f zero + g zero +_) (sum-add (λ i → f (suc i)) (λ i → g (suc i))))
    (rearrange (f zero) (g zero) (W.sum (λ i → f (suc i))) (W.sum (λ i → g (suc i))))

  delta : ∀ {m} (i j : Fin m) → (if same i j then 1 else 0) ≡ W.I i j
  delta zero zero = refl
  delta zero (suc j) = refl
  delta (suc i) zero = refl
  delta (suc i) (suc j) = delta i j

  head-sum : ∀ {m} (i : Fin m) b →
    W.sum (λ j → if b ∧ same i j then 1 else 0) ≡ (if b then 1 else 0)
  head-sum {m} i false = W.sum-zero m
  head-sum {m} i true = trans
    (W.sum-cong-≋ {m} (λ j → trans (delta i j) (sym (N.*-identityʳ (W.I i j)))))
    (W.delta-left i (λ _ → 1))

-- The profile includes every colour, including the complement of the
-- selected regions. Its entries sum to the weight of the one shared vector.
weight-profile : ∀ {m n} (col : Fin n → Fin m) (v : Vector n) →
  W.sum (part col v) ≡ weight v
weight-profile {m} {zero} col v = W.sum-zero m
weight-profile {m} {suc n} col v = trans
  (sum-add (λ j → if v zero ∧ same (col zero) j then 1 else 0)
    (part (λ i → col (suc i)) (tail v)))
  (cong₂ _+_ (head-sum (col zero) (v zero)) (weight-profile (λ i → col (suc i)) (tail v)))

open import Data.Bool.Base using (T)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (subst)
open import Probability.Colours using (every; Match; prod; size; colours)
open import Probability.FixedWeight using (vectors; count; count-cong; count-none; choose)

private
  every-at : ∀ {m} (p : Fin m → Bool) → every p ≡ true → ∀ i → p i ≡ true
  every-at {suc m} p all zero with p zero in q
  ... | true = refl
  every-at {suc m} p all (suc i) with p zero in q
  ... | true = every-at (λ j → p (suc j)) all i

  match-part : ∀ {m n} (col : Fin n → Fin m) κ v → Match col κ v ≡ true →
    ∀ i → part col v i ≡ κ i
  match-part col κ v all i = N.≡ᵇ⇒≡ (part col v i) (κ i)
    (subst T (sym (every-at _ all i)) tt)

match-weight : ∀ {m n} (col : Fin n → Fin m) κ v → Match col κ v ≡ true →
  weight v ≡ W.sum κ
match-weight col κ v all = trans (sym (weight-profile col v))
  (W.sum-cong-≋ (match-part col κ v all))

-- Exact count for a profile subject to a shared global error weight.
-- An incompatible profile has count zero, not a product of independent laws.
shell-profile-count : ∀ {m n} (col : Fin n → Fin m) κ e →
  count (λ v → Match col κ v ∧ (weight v ≡ᵇ e)) (vectors n) ≡
  (if W.sum κ ≡ᵇ e then prod (λ i → choose (size col i) (κ i)) else 0)
shell-profile-count {m} {n} col κ e = trans (count-cong point (vectors n)) (finish (W.sum κ ≡ᵇ e))
  where
  point : ∀ v → (Match col κ v ∧ (weight v ≡ᵇ e)) ≡
    (Match col κ v ∧ (W.sum κ ≡ᵇ e))
  point v with Match col κ v in eq
  ... | false = refl
  ... | true = cong (_≡ᵇ e) (match-weight col κ v eq)
  finish : ∀ b → count (λ v → Match col κ v ∧ b) (vectors n) ≡
    (if b then prod (λ i → choose (size col i) (κ i)) else 0)
  finish false = count-none _ (λ v → BP.∧-zeroʳ (Match col κ v)) (vectors n)
    where import Data.Bool.Properties as BP
  finish true = trans (count-cong (λ v → BP.∧-identityʳ (Match col κ v)) (vectors n)) (colours col κ)
    where import Data.Bool.Properties as BP
