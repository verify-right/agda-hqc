{-# OPTIONS --safe --without-K #-}
-- Duplicated Reed–Muller codewords as binary vectors, their weights and
-- their pairwise overlaps.
--
-- `flatten` lists the leaves of a block left to right, so a codeword of
-- RM(1, d) with r copies becomes a vector of length len d r = r·2^d
-- (`codeword`). Then:
--   * `distance-weight`: the distance of `HQC.ReedMuller` between a block
--     and a codeword is the weight of the XOR of the two flattened vectors;
--   * `codeword-weight`: |c_m| = weight-of d r m, by
--     `HQC.ReedMullerWeights.weight`;
--   * `xor-codewords`: |c_m ⊕ c_m′| = weight-of d r (m ⊕ m′), by `translate`.
-- For RM(1, 7) with r copies and non-constant symbols m, m′ (nonzero slope),
-- |c_m| = 64r and, from |u ⊕ v| + 2|u ∧ v| = |u| + |v|
-- (`Probability.WordMoments.xor-weight`),
--   |c_m ∧ c_m′| = 64r if m = m′, 0 if m′ is the complement of m (same
--   slope, other constant), and 32r otherwise              (`meet`).
-- These are the intersection numbers behind the counts U = 254·N₁ and
-- P = 32004·N₂ of ePrint 2026/461, Appendix D.1.
module HQC.ReedMullerVectors where

open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; zipWith; replicate)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import HQC.ReedMuller using (Cube; leaf; fork; Symbol; Block; encode; distance; errors; miss; phase)
open import HQC.ReedMullerWeights using (_⊕_; zero-symbol; any; translate; weight-of) renaming (weight to rm-weight)
open import Probability.FixedWeight using (Vector; weight; common; weight-cong)
open import Probability.WordMoments using (xor-weight)

-- Length of a flattened block: r·2^d.
len : ℕ → ℕ → ℕ
len zero r = r
len (suc d) r = len d r + len d r

flatten : ∀ {d r} → Block d r → Vec Bool (len d r)
flatten (leaf as) = as
flatten (fork b₀ b₁) = flatten b₀ ++ flatten b₁

-- The codeword of symbol m as a vector.
codeword : ∀ {d} r → Symbol d → Vector (len d r)
codeword r m = lookup (flatten (encode r m))

private
  [_] : Bool → ℕ
  [ b ] = if b then 1 else 0

  weight-++ : ∀ {m n} (u : Vec Bool m) (v : Vec Bool n) → weight (lookup (u ++ v)) ≡ weight (lookup u) + weight (lookup v)
  weight-++ [] v = refl
  weight-++ (a ∷ u) v = trans (cong ([ a ] +_) (weight-++ u v)) (sym (NP.+-assoc [ a ] _ _))

  miss-xor : ∀ a c → miss a c ≡ [ a xor c ]
  miss-xor false false = refl
  miss-xor false true = refl
  miss-xor true false = refl
  miss-xor true true = refl

  errors-weight : ∀ {r} (as : Vec Bool r) c → errors as c ≡ weight (lookup (zipWith _xor_ as (replicate r c)))
  errors-weight [] c = refl
  errors-weight (a ∷ as) c = cong₂ _+_ (miss-xor a c) (errors-weight as c)

  xor-false : ∀ {n} (u : Vec Bool n) → zipWith _xor_ (replicate n false) u ≡ u
  xor-false [] = refl
  xor-false (a ∷ u) = cong (a ∷_) (xor-false u)

  flatten-zero : ∀ d r → flatten (encode r (zero-symbol d)) ≡ replicate (len d r) false
  flatten-zero zero r = refl
  flatten-zero (suc d) r = trans (cong₂ _++_ (flatten-zero d r) (flatten-zero d r)) (replicate-++ (len d r) (len d r))
    where
    replicate-++ : ∀ m n → replicate m false ++ replicate n false ≡ replicate (m + n) false
    replicate-++ zero n = refl
    replicate-++ (suc m) n = cong (false ∷_) (replicate-++ m n)

-- distance B m = |flatten B ⊕ c_m|.
distance-weight : ∀ {d r} (B : Block d r) (m : Symbol d) →
  distance B m ≡ weight (lookup (zipWith _xor_ (flatten B) (flatten (encode r m))))
distance-weight (leaf as) ([] , c) = errors-weight as c
distance-weight {r = r} (fork b₀ b₁) (h ∷ s , c) =
  trans (cong₂ _+_ (distance-weight b₀ (s , c)) (distance-weight b₁ (s , phase h c)))
    (trans (sym (weight-++ (zipWith _xor_ (flatten b₀) (flatten (encode r (s , c))))
                           (zipWith _xor_ (flatten b₁) (flatten (encode r (s , phase h c))))))
      (cong (λ u → weight (lookup u)) (sym (VP.zipWith-++ _xor_ (flatten b₀) (flatten b₁) (flatten (encode r (s , c))) (flatten (encode r (s , phase h c)))))))

-- |c_m| = weight-of d r m.
codeword-weight : ∀ d r (m : Symbol d) → weight (codeword r m) ≡ weight-of d r m
codeword-weight d r m = trans (cong (λ u → weight (lookup u)) (sym (xor-false (flatten (encode r m)))))
  (trans (cong (λ u → weight (lookup (zipWith _xor_ u (flatten (encode r m))))) (sym (flatten-zero d r)))
    (trans (sym (distance-weight (encode r (zero-symbol d)) m)) (rm-weight d r m)))

-- |c_m ⊕ c_m′| = weight-of d r (m ⊕ m′).
xor-codewords : ∀ d r (m m′ : Symbol d) → weight (λ t → codeword r m t xor codeword r m′ t) ≡ weight-of d r (m ⊕ m′)
xor-codewords d r m m′ =
  trans (weight-cong (λ t → sym (VP.lookup-zipWith _xor_ t (flatten (encode r m)) (flatten (encode r m′)))))
    (trans (sym (distance-weight (encode r m) m′)) (trans (translate r m m′) (rm-weight d r (m ⊕ m′))))

------------------------------------------------------------------------
-- RM(1, 7) with r copies.

-- The overlap |c_m ∧ c_m′| for non-constant m, m′.
meet : ℕ → Symbol 7 → Symbol 7 → ℕ
meet r (s , c) (s′ , c′) = if any (zipWith _xor_ s s′) then 32 * r else (if c xor c′ then 0 else 64 * r)

non-constant-weight : ∀ r s c → any s ≡ true → weight (codeword r (s , c)) ≡ 64 * r
non-constant-weight r s c e = trans (codeword-weight 7 r (s , c)) (trans (cong (λ b → if b then r * 2 ^ 6 else (if c then r * 2 ^ 7 else 0)) e) (NP.*-comm r 64))

overlap-codewords : ∀ r s c s′ c′ → any s ≡ true → any s′ ≡ true →
  common (codeword r (s , c)) (codeword r (s′ , c′)) ≡ meet r (s , c) (s′ , c′)
overlap-codewords r s c s′ c′ e e′ = cancel (meet r (s , c) (s′ , c′))
  (trans (cong (_+ 2 * common u v) (sym (trans (xor-codewords 7 r (s , c) (s′ , c′)) (weight-of-xor (any (zipWith _xor_ s s′)) refl))))
    (trans (xor-weight u v) (trans (cong₂ _+_ (non-constant-weight r s c e) (non-constant-weight r s′ c′ e′)) (sym (total (any (zipWith _xor_ s s′)) (c xor c′))))))
  where
  u = codeword r (s , c)
  v = codeword r (s′ , c′)
  -- weight-of 7 r (m ⊕ m′) in terms of the overlap.
  rest : Bool → Bool → ℕ
  rest a k = if a then 64 * r else (if k then 128 * r else 0)
  weight-of-xor : ∀ a → any (zipWith _xor_ s s′) ≡ a → weight-of 7 r ((s , c) ⊕ (s′ , c′)) ≡ rest a (c xor c′)
  weight-of-xor true e₁ rewrite e₁ = NP.*-comm r 64
  weight-of-xor false e₁ rewrite e₁ with c xor c′
  ... | true = NP.*-comm r 128
  ... | false = refl
  -- rest + 2·meet = 128 r in every case.
  total : ∀ a k → rest a k + 2 * (if a then 32 * r else (if k then 0 else 64 * r)) ≡ 64 * r + 64 * r
  total true k = eq r
    where
    eq : ∀ r → 64 * r + 2 * (32 * r) ≡ 64 * r + 64 * r
    eq = solve-∀
  total false true = eq r
    where
    eq : ∀ r → 128 * r + 2 * 0 ≡ 64 * r + 64 * r
    eq = solve-∀
  total false false = eq r
    where
    eq : ∀ r → 0 + 2 * (64 * r) ≡ 64 * r + 64 * r
    eq = solve-∀
  cancel : ∀ x → rest (any (zipWith _xor_ s s′)) (c xor c′) + 2 * common u v ≡ rest (any (zipWith _xor_ s s′)) (c xor c′) + 2 * x → common u v ≡ x
  cancel x eq = NP.*-cancelˡ-≡ (common u v) x 2 (NP.+-cancelˡ-≡ (rest (any (zipWith _xor_ s s′)) (c xor c′)) _ _ eq)
