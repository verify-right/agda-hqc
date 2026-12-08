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

open import Data.Bool.Base using (_xor_)
open import Probability.FixedWeight using (common; weight-cong)
import Probability.PairOverlap as Pair
import HQC.FinalNoiseShell as Shell

private
  -- Region and base both contain the flipped coordinate exactly in colour 0.
  intersection-part : ∀ {n} (region base flips : Vector n) →
    common (λ i → base i ∧ flips i) region ≡
    part (Pair.Regions.col region base) flips zero
  intersection-part {zero} region base flips = refl
  intersection-part {suc n} region base flips = cong₂ _+_
    (head (region zero) (base zero) (flips zero))
    (intersection-part (tail region) (tail base) (tail flips))
    where
    head : ∀ a b c → (if (b ∧ c) ∧ a then 1 else 0) ≡
      (if c ∧ same (Pair.code a b) zero then 1 else 0)
    head false false false = refl
    head false false true = refl
    head false true false = refl
    head false true true = refl
    head true false false = refl
    head true false true = refl
    head true true false = refl
    head true true true = refl

  common-comm : ∀ {n} (u v : Vector n) → common u v ≡ common v u
  common-comm u v = weight-cong (λ i → BP.∧-comm (u i) (v i))
    where import Data.Bool.Properties as BP

-- A four-colour profile determines the resulting weight in one region.
-- Colour 0 contains base-one positions in the region; colour 1 contains
-- base-zero positions in the region.
region-output : ∀ {n} (region base flips : Vector n) κ →
  Match (Pair.Regions.col region base) κ flips ≡ true →
  common (λ i → base i xor flips i) region + 2 * κ zero ≡
    common base region + (κ zero + κ (suc zero))
region-output region base flips κ matched = Shell.region-after-flips base flips region
  (κ zero + κ (suc zero)) (common base region) (κ zero)
  (trans (common-comm flips region)
    (trans (Pair.common-A region base flips)
      (cong₂ _+_ (match-part _ κ flips matched zero) (match-part _ κ flips matched (suc zero)))))
  refl
  (trans (intersection-part region base flips) (match-part _ κ flips matched zero))

-- Refining a colouring and then merging its colours preserves each count.
-- This allows one global colouring to retain the separate base-bit regions.
part-merge : ∀ {m k n} (col : Fin n → Fin m) (merge : Fin m → Fin k)
  (v : Vector n) (target : Fin k) →
  part (λ i → merge (col i)) v target ≡
  W.sum (λ j → if same (merge j) target then part col v j else 0)
part-merge {m} {k} {zero} col merge v target = sym (trans
  (W.sum-cong-≋ {m} (λ j → zero-if (same (merge j) target))) (W.sum-zero m))
  where
  zero-if : ∀ b → (if b then 0 else 0) ≡ 0
  zero-if false = refl
  zero-if true = refl
part-merge {m} {k} {suc n} col merge v target = trans
  (cong ((if v zero ∧ same (merge (col zero)) target then 1 else 0) +_)
    (part-merge (λ i → col (suc i)) merge (tail v) target))
  (sym (trans (W.sum-cong-≋ {m} (λ j → split (same (merge j) target)
    (v zero ∧ same (col zero) j) (part (λ i → col (suc i)) (tail v) j)))
    (trans (sum-add
      (λ j → if same (merge j) target then (if v zero ∧ same (col zero) j then 1 else 0) else 0)
      (λ j → if same (merge j) target then part (λ i → col (suc i)) (tail v) j else 0))
      (cong (_+ W.sum (λ j → if same (merge j) target
      then part (λ i → col (suc i)) (tail v) j else 0)) head))))
  where
  split : ∀ b c x → (if b then (if c then 1 else 0) + x else 0) ≡
    (if b then (if c then 1 else 0) else 0) + (if b then x else 0)
  split false c x = refl
  split true c x = refl

  entry : ∀ j → (if same (merge j) target then (if v zero ∧ same (col zero) j then 1 else 0) else 0) ≡
    W.I (col zero) j * (if v zero ∧ same (merge j) target then 1 else 0)
  entry j with same (col zero) j in eq | same (merge j) target | v zero
  ... | false | false | false = sym (N.*-zeroʳ (W.I (col zero) j))
  ... | false | false | true = sym (N.*-zeroʳ (W.I (col zero) j))
  ... | false | true | false = sym (N.*-zeroʳ (W.I (col zero) j))
  ... | false | true | true = trans (sym (cong (λ b → if b then 1 else 0) eq))
    (trans (delta (col zero) j) (sym (N.*-identityʳ (W.I (col zero) j))))
  ... | true | false | false = sym (N.*-zeroʳ (W.I (col zero) j))
  ... | true | false | true = sym (N.*-zeroʳ (W.I (col zero) j))
  ... | true | true | false = sym (N.*-zeroʳ (W.I (col zero) j))
  ... | true | true | true = trans (sym (cong (λ b → if b then 1 else 0) eq))
    (trans (delta (col zero) j) (sym (N.*-identityʳ (W.I (col zero) j))))

  head : W.sum (λ j → if same (merge j) target then (if v zero ∧ same (col zero) j then 1 else 0) else 0) ≡
    (if v zero ∧ same (merge (col zero)) target then 1 else 0)
  head = trans (W.sum-cong-≋ entry) (W.delta-left (col zero) (λ j → if v zero ∧ same (merge j) target then 1 else 0))

private
  every-intro : ∀ {m} (p : Fin m → Bool) → (∀ i → p i ≡ true) → every p ≡ true
  every-intro {zero} p yes = refl
  every-intro {suc m} p yes rewrite yes zero = every-intro (λ i → p (suc i)) (λ i → yes (suc i))

  T-true : ∀ {b} → T b → b ≡ true
  T-true {true} _ = refl

-- A profile for the refined colouring determines every merged profile.
merge-profile : ∀ {m k n} (col : Fin n → Fin m) (merge : Fin m → Fin k)
  (κ : Fin m → ℕ) (v : Vector n) → Match col κ v ≡ true →
  Match (λ i → merge (col i))
    (λ q → W.sum (λ j → if same (merge j) q then κ j else 0)) v ≡ true
merge-profile {m} col merge κ v matched = every-intro _ (λ q → T-true
  (N.≡⇒≡ᵇ _ _ (trans (part-merge col merge v q)
    (W.sum-cong-≋ {m} (λ j → gate (same (merge j) q) (match-part col κ v matched j))))))
  where
  gate : ∀ b {a c} → a ≡ c → (if b then a else 0) ≡ (if b then c else 0)
  gate false eq = refl
  gate true eq = eq

open import Probability.Colours using (every-cong)

private
  part-col-cong : ∀ {m n} (a b : Fin n → Fin m) → (∀ i → a i ≡ b i) →
    ∀ v j → part a v j ≡ part b v j
  part-col-cong {m} {zero} a b eq v j = refl
  part-col-cong {m} {suc n} a b eq v j = cong₂ _+_
    (cong (λ x → if v zero ∧ same x j then 1 else 0) (eq zero))
    (part-col-cong (λ i → a (suc i)) (λ i → b (suc i)) (λ i → eq (suc i)) (tail v) j)

  match-col-cong : ∀ {m n} (a b : Fin n → Fin m) → (∀ i → a i ≡ b i) →
    ∀ κ v → Match a κ v ≡ Match b κ v
  match-col-cong a b eq κ v = every-cong
    (λ j → cong (_≡ᵇ κ j) (part-col-cong a b eq v j))

-- If a global colouring refines the region/base-bit partition, its single
-- profile determines the region's XOR weight. The same profile can be used
-- for every selected region, so no independence assumption is introduced.
refined-region-output : ∀ {m n} (col : Fin n → Fin m) (merge : Fin m → Fin 4)
  (region base flips : Vector n) κ →
  (∀ i → merge (col i) ≡ Pair.code (region i) (base i)) →
  Match col κ flips ≡ true →
  let ν = λ q → W.sum (λ j → if same (merge j) q then κ j else 0) in
  common (λ i → base i xor flips i) region + 2 * ν zero ≡
    common base region + (ν zero + ν (suc zero))
refined-region-output col merge region base flips κ refines matched =
  region-output region base flips (λ q → W.sum (λ j → if same (merge j) q then κ j else 0))
    (trans (sym (match-col-cong (λ i → merge (col i)) (Pair.Regions.col region base) refines (λ q → W.sum (λ j → if same (merge j) q then κ j else 0)) flips))
      (merge-profile col merge κ flips matched))

-- A profile-measurable event can be included in the shell count without
-- breaking the common global weight constraint.
shell-profile-event : ∀ {m n} (col : Fin n → Fin m) κ e
  (event : Vector n → Bool) (outcome : Bool) →
  (∀ v → Match col κ v ≡ true → event v ≡ outcome) →
  count (λ v → (Match col κ v ∧ (weight v ≡ᵇ e)) ∧ event v) (vectors n) ≡
  (if (W.sum κ ≡ᵇ e) ∧ outcome then prod (λ i → choose (size col i) (κ i)) else 0)
shell-profile-event {m} {n} col κ e event false fixed = trans
  (count-none _ point (vectors n)) (sym (zero-if (W.sum κ ≡ᵇ e)))
  where
  zero-if : ∀ b → (if b ∧ false then prod (λ i → choose (size col i) (κ i)) else 0) ≡ 0
  zero-if false = refl
  zero-if true = refl
  point : ∀ v → ((Match col κ v ∧ (weight v ≡ᵇ e)) ∧ event v) ≡ false
  point v with Match col κ v in eq
  ... | false = refl
  ... | true rewrite fixed v eq with weight v ≡ᵇ e
  ...   | false = refl
  ...   | true = refl
shell-profile-event {m} {n} col κ e event true fixed = trans
  (count-cong point (vectors n))
  (trans (shell-profile-count col κ e) (cong (λ b → if b then prod (λ i → choose (size col i) (κ i)) else 0)
    (sym (BP.∧-identityʳ (W.sum κ ≡ᵇ e)))))
  where
  import Data.Bool.Properties as BP
  point : ∀ v → ((Match col κ v ∧ (weight v ≡ᵇ e)) ∧ event v) ≡
    (Match col κ v ∧ (weight v ≡ᵇ e))
  point v with Match col κ v in eq
  ... | false = refl
  ... | true rewrite fixed v eq = BP.∧-identityʳ (weight v ≡ᵇ e)

open import Data.List.Base using (List)
open import Probability.FixedWeight using (total; count-total; total-cong)
open import Probability.Finite using (total-swap)
import Data.Bool.Properties as BP

-- Summing over any complete, nonduplicated profile list gives the exact
-- shell count. The cover hypothesis states the uniqueness explicitly.
shell-profile-sum : ∀ {m n} (col : Fin n → Fin m) (profiles : List (Fin m → ℕ)) e
  (event : Vector n → Bool) (outcome : (Fin m → ℕ) → Bool) →
  (∀ v → count (λ κ → Match col κ v) profiles ≡ 1) →
  (∀ κ v → Match col κ v ≡ true → event v ≡ outcome κ) →
  count (λ v → (weight v ≡ᵇ e) ∧ event v) (vectors n) ≡
  total (λ κ → if (W.sum κ ≡ᵇ e) ∧ outcome κ
    then prod (λ i → choose (size col i) (κ i)) else 0) profiles
shell-profile-sum {m} {n} col profiles e event outcome cover fixed =
  trans (count-total target (vectors n))
  (trans (total-cong (λ v → sym (per-word v)) (vectors n))
  (trans (total-cong (λ v → count-total (λ κ → pred v κ) profiles) (vectors n))
  (trans (total-swap (λ v κ → if pred v κ then 1 else 0) (vectors n) profiles)
  (trans (total-cong (λ κ → sym (count-total (λ v → pred v κ) (vectors n))) profiles)
    (total-cong per-profile profiles)))))
  where
  target : Vector n → Bool
  target v = (weight v ≡ᵇ e) ∧ event v

  pred : Vector n → (Fin m → ℕ) → Bool
  pred v κ = Match col κ v ∧ target v

  per-word : ∀ v → count (pred v) profiles ≡ (if target v then 1 else 0)
  per-word v with target v
  ... | false = count-none _ (λ κ → BP.∧-zeroʳ (Match col κ v)) profiles
  ... | true = trans (count-cong (λ κ → BP.∧-identityʳ (Match col κ v)) profiles) (cover v)

  per-profile : ∀ κ → count (λ v → pred v κ) (vectors n) ≡
    (if (W.sum κ ≡ᵇ e) ∧ outcome κ then prod (λ i → choose (size col i) (κ i)) else 0)
  per-profile κ = trans (count-cong (λ v → sym (BP.∧-assoc (Match col κ v) (weight v ≡ᵇ e) (event v))) (vectors n))
    (shell-profile-event col κ e event (outcome κ) (fixed κ))

matched-parts : ∀ {m n} (col : Fin n → Fin m) κ v → Match col κ v ≡ true →
  ∀ i → part col v i ≡ κ i
matched-parts = match-part

match-from-parts : ∀ {m n} (col : Fin n → Fin m) κ v →
  (∀ i → part col v i ≡ κ i) → Match col κ v ≡ true
match-from-parts col κ v eq = every-intro _
  (λ i → T-true (N.≡⇒≡ᵇ (part col v i) (κ i) (eq i)))

open import Data.Nat.Base using (_∸_)

-- The profile formula can be evaluated with natural subtraction because a
-- matched profile guarantees that the subtracted count is available.
refined-region-weight : ∀ {m n} (col : Fin n → Fin m) (merge : Fin m → Fin 4)
  (region base flips : Vector n) κ →
  (∀ i → merge (col i) ≡ Pair.code (region i) (base i)) →
  Match col κ flips ≡ true →
  let ν = λ q → W.sum (λ j → if same (merge j) q then κ j else 0) in
  common (λ i → base i xor flips i) region ≡
    (common base region + ν (suc zero)) ∸ ν zero
refined-region-weight col merge region base flips κ refines matched =
  trans (sym (N.m+n∸n≡m (common (λ i → base i xor flips i) region) (ν zero))) (cong (_∸ ν zero) reduced)
  where
  ν = λ q → W.sum (λ j → if same (merge j) q then κ j else 0)
  arrange-left : ∀ a b → a + 2 * b ≡ (a + b) + b
  arrange-left = solve-∀
  arrange-right : ∀ a b c → a + (b + c) ≡ (a + c) + b
  arrange-right = solve-∀
  reduced : common (λ i → base i xor flips i) region + ν zero ≡
    (common base region + ν (suc zero))
  reduced = N.+-cancelʳ-≡ (ν zero) _ _
    (trans (sym (arrange-left (common (λ i → base i xor flips i) region) (ν zero)))
      (trans (refined-region-output col merge region base flips κ refines matched)
        (arrange-right (common base region) (ν zero) (ν (suc zero)))))

open import Probability.Finite using (total-zero)
open import Probability.ListTotals using (total-gated; total-gated-constant)

-- The same profile sum supports natural-valued observables, such as a
-- product of shell proxies, provided their value is determined by profile.
shell-profile-weighted-sum : ∀ {m n} (col : Fin n → Fin m) (profiles : List (Fin m → ℕ)) e
  (value : Vector n → ℕ) (profile-value : (Fin m → ℕ) → ℕ) →
  (∀ v → count (λ κ → Match col κ v) profiles ≡ 1) →
  (∀ κ v → Match col κ v ≡ true → value v ≡ profile-value κ) →
  total (λ v → if weight v ≡ᵇ e then value v else 0) (vectors n) ≡
  total (λ κ → (if W.sum κ ≡ᵇ e then prod (λ i → choose (size col i) (κ i)) else 0) * profile-value κ) profiles
shell-profile-weighted-sum {m} {n} col profiles e value profile-value cover fixed =
  trans (total-cong (λ v → sym (per-word v)) (vectors n))
  (trans (total-swap (λ v κ → if Match col κ v ∧ (weight v ≡ᵇ e) then value v else 0)
    (vectors n) profiles) (total-cong per-profile profiles))
  where
  per-word : ∀ v → total (λ κ → if Match col κ v ∧ (weight v ≡ᵇ e) then value v else 0) profiles ≡
    (if weight v ≡ᵇ e then value v else 0)
  per-word v with weight v ≡ᵇ e
  ... | false = trans (total-cong (λ κ → cong (λ b → if b then value v else 0)
      (BP.∧-zeroʳ (Match col κ v))) profiles) (total-zero profiles)
  ... | true = trans (total-cong (λ κ → cong (λ b → if b then value v else 0)
      (BP.∧-identityʳ (Match col κ v))) profiles)
    (trans (total-gated-constant (λ κ → Match col κ v) (value v) profiles)
      (trans (cong (_* value v) (cover v)) (N.*-identityˡ (value v))))

  match-of : ∀ a b → a ∧ b ≡ true → a ≡ true
  match-of true true _ = refl

  per-profile : ∀ κ → total (λ v → if Match col κ v ∧ (weight v ≡ᵇ e) then value v else 0) (vectors n) ≡
    (if W.sum κ ≡ᵇ e then prod (λ i → choose (size col i) (κ i)) else 0) * profile-value κ
  per-profile κ = trans (total-gated (λ v → Match col κ v ∧ (weight v ≡ᵇ e)) value (profile-value κ)
      (λ v ok → fixed κ v (match-of (Match col κ v) (weight v ≡ᵇ e) ok)) (vectors n))
    (cong (_* profile-value κ) (shell-profile-count col κ e))
