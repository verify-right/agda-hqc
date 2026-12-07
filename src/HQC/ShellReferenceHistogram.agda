{-# OPTIONS --safe --without-K #-}
-- Exact within-shell sum of overlap witnesses for a finite rival list.
module HQC.ShellReferenceHistogram where

open import Data.Nat.Base using (ℕ; zero; _+_; _*_; _∸_; _≤ᵇ_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight; zeros; common; vectors; count; total; upto; choose; overlap-law; count-total; total-cong; total-+)

histogram : ∀ {n} → Vector n → ℕ → ℕ → ℕ
histogram A shell h = upto (λ j → if h ≤ᵇ j then choose (weight A) j * choose (zeros A) (shell ∸ j) else 0) shell

private
  gated-hit : ∀ {n} (A : Vector n) shell h →
    total (λ e → if weight e ≡ᵇ shell then (if h ≤ᵇ common A e then 1 else 0) else 0) (vectors n) ≡ histogram A shell h
  gated-hit {n} A shell h = trans (total-cong point (vectors n))
    (trans (sym (count-total (λ e → (weight e ≡ᵇ shell) ∧ (h ≤ᵇ common A e)) (vectors n)))
      (overlap-law A shell (λ j → h ≤ᵇ j)))
    where
    point : ∀ e → (if weight e ≡ᵇ shell then (if h ≤ᵇ common A e then 1 else 0) else 0) ≡
      (if (weight e ≡ᵇ shell) ∧ (h ≤ᵇ common A e) then 1 else 0)
    point e with weight e ≡ᵇ shell | h ≤ᵇ common A e
    ... | false | false = refl
    ... | false | true = refl
    ... | true | false = refl
    ... | true | true = refl

  total-zero : ∀ {A : Set} (xs : List A) → total (λ _ → 0) xs ≡ 0
  total-zero [] = refl
  total-zero (x ∷ xs) = total-zero xs

-- The total number of qualifying rival occurrences on a shell. Occurrences
-- are counted with multiplicity; rival events need not be disjoint.
occurrences : ∀ {n} (rivals : List (Vector n)) shell h →
  total (λ e → if weight e ≡ᵇ shell then count (λ A → h ≤ᵇ common A e) rivals else 0) (vectors n) ≡
  total (λ A → histogram A shell h) rivals
occurrences {n} [] shell h = trans (total-cong (λ e → zero-gate (weight e ≡ᵇ shell)) (vectors n)) (total-zero (vectors n))
  where
  zero-gate : ∀ b → (if b then 0 else 0) ≡ 0
  zero-gate true = refl
  zero-gate false = refl
occurrences {n} (A ∷ as) shell h = trans (total-cong split (vectors n))
  (trans (total-+ (λ e → if weight e ≡ᵇ shell then (if h ≤ᵇ common A e then 1 else 0) else 0)
    (λ e → if weight e ≡ᵇ shell then count (λ B → h ≤ᵇ common B e) as else 0) (vectors n))
    (cong₂ _+_ (gated-hit A shell h) (occurrences as shell h)))
  where
  open import Relation.Binary.PropositionalEquality using (cong₂)
  split : ∀ e → (if weight e ≡ᵇ shell then count (λ B → h ≤ᵇ common B e) (A ∷ as) else 0) ≡
    (if weight e ≡ᵇ shell then (if h ≤ᵇ common A e then 1 else 0) else 0) +
    (if weight e ≡ᵇ shell then count (λ B → h ≤ᵇ common B e) as else 0)
  split e with weight e ≡ᵇ shell
  ... | false = refl
  ... | true = refl

open import Probability.FixedWeight using (fixed-weight-count)
open import Probability.ListTotals using (total-gated-constant)
import Data.Nat.Properties as N

-- Exact sum of the hybrid proxy on a uniform shell, before normalization.
-- The high branch is the entire shell; the low branch counts all rival
-- occurrences. No assertion is made about a nonuniform shell law.
shell-total : ∀ {n} (rivals : List (Vector n)) shell h cutoff →
  total (λ e → if weight e ≡ᵇ shell then
    (if cutoff ≤ᵇ weight e then 1 else count (λ A → h ≤ᵇ common A e) rivals) else 0) (vectors n) ≡
  (if cutoff ≤ᵇ shell then choose n shell else total (λ A → histogram A shell h) rivals)
shell-total {n} rivals shell h cutoff = trans (total-cong point (vectors n)) finish
  where
  point : ∀ e → (if weight e ≡ᵇ shell then
    (if cutoff ≤ᵇ weight e then 1 else count (λ A → h ≤ᵇ common A e) rivals) else 0) ≡
    (if weight e ≡ᵇ shell then
      (if cutoff ≤ᵇ shell then 1 else count (λ A → h ≤ᵇ common A e) rivals) else 0)
  point e with weight e ≡ᵇ shell in eq
  ... | false = refl
  ... | true = cong (λ z → if cutoff ≤ᵇ z then 1 else count (λ A → h ≤ᵇ common A e) rivals)
    (N.≡ᵇ⇒≡ (weight e) shell (subst T (sym eq) tt))
  finish : total (λ e → if weight e ≡ᵇ shell then
    (if cutoff ≤ᵇ shell then 1 else count (λ A → h ≤ᵇ common A e) rivals) else 0) (vectors n) ≡
    (if cutoff ≤ᵇ shell then choose n shell else total (λ A → histogram A shell h) rivals)
  finish with cutoff ≤ᵇ shell
  ... | false = occurrences rivals shell h
  ... | true = trans (total-gated-constant (λ e → weight e ≡ᵇ shell) 1 (vectors n))
    (trans (N.*-identityʳ (count (λ e → weight e ≡ᵇ shell) (vectors n))) (fixed-weight-count n shell))

open import Data.Fin.Base as F using (Fin)
open import Data.List.Base using (length)
open import Data.Vec.Base using (fromList; lookup)
import Probability.FactorialMoments N.+-*-commutativeSemiring as FM

-- A finite index over a list counts the same occurrences as the list.
count-indices : ∀ {A : Set} (f : A → Bool) (xs : List A) →
  FM.count (λ i → f (lookup (fromList xs) i)) ≡ count f xs
count-indices f [] = refl
count-indices f (a ∷ as) with f a
... | false = count-indices f as
... | true = cong Data.Nat.Base.suc (count-indices f as)
