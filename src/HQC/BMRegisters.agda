{-# OPTIONS --safe --without-K #-}
module HQC.BMRegisters where

open import HQC.Byte
import HQC.ReedSolomon as RS
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
open import HQC.PolynomialAction using (Stream; at)
open import HQC.TruncatedSeries using (conv; delay; unit; past; history)
import HQC.SyndromeDecoder as S
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; truncate; zipWith; tail; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; sym; cong; cong₂; trans)

-- Realise a formal coefficient stream in a register of finite capacity.
prefix : (n : ℕ) → Stream → Vec Byte n
prefix zero f = []
prefix (suc n) f = f 0 ∷ prefix n (λ i → f (suc i))

Beyond : ℕ → Stream → Set
Beyond n f = ∀ j → n ≤ j → f j ≡ 0𝔽

at-prefix : ∀ n f → Beyond n f → at (prefix n f) ≗ f
at-prefix zero f b j = sym (b j z≤n)
at-prefix (suc n) f b zero = refl
at-prefix (suc n) f b (suc j) = at-prefix n (λ i → f (suc i)) (λ i h → b (suc i) (s≤s h)) j

pair : Stream → Stream → Stream
pair f y zero = (f 0 ⊗ y 0) ⊕ 0𝔽
pair f y (suc j) = (f 0 ⊗ y (suc j)) ⊕ pair (λ i → f (suc i)) y j

pair-cong : ∀ {f g} → f ≗ g → ∀ y j → pair f y j ≡ pair g y j
pair-cong eq y zero = cong (λ a → (a ⊗ y 0) ⊕ 0𝔽) (eq 0)
pair-cong eq y (suc j) = cong₂ _⊕_ (cong (_⊗ y (suc j)) (eq 0)) (pair-cong (λ i → eq (suc i)) y j)

pair-zero : ∀ y j → pair (λ _ → 0𝔽) y j ≡ 0𝔽
pair-zero y zero rewrite R.zeroˡ (y 0) = refl
pair-zero y (suc j) rewrite R.zeroˡ (y (suc j)) | pair-zero y j = refl

pair-vec : ∀ {n} (p : Vec Byte n) y j → conv p y j ≡ pair (at p) y j
pair-vec [] y j = sym (pair-zero y j)
pair-vec (c ∷ p) y zero = refl
pair-vec (c ∷ p) y (suc j) = cong ((c ⊗ y (suc j)) ⊕_) (pair-vec p y j)

realise : ∀ n f → Beyond n f → ∀ y j → conv (prefix n f) y j ≡ pair f y j
realise n f b y j = trans (pair-vec (prefix n f) y j) (pair-cong (at-prefix n f b) y j)

update : Byte → Stream → Stream → Stream
update q a b j = a j ⊕ (q ⊗ b j)

private
  dist : ∀ q a b x → (a ⊕ (q ⊗ b)) ⊗ x ≡ (a ⊗ x) ⊕ (q ⊗ (b ⊗ x))
  dist q a b x = trans (R.distribʳ x a (q ⊗ b)) (cong ((a ⊗ x) ⊕_) (R.*-assoc q b x))

pair-update : ∀ q a b y j → pair (update q a b) y j ≡ pair a y j ⊕ (q ⊗ pair b y j)
pair-update q a b y zero rewrite dist q (a 0) (b 0) (y 0) | R.+-identityʳ ((a 0 ⊗ y 0) ⊕ (q ⊗ (b 0 ⊗ y 0)))
  | R.+-identityʳ (a 0 ⊗ y 0) | R.+-identityʳ (b 0 ⊗ y 0) = refl
pair-update q a b y (suc j) rewrite dist q (a 0) (b 0) (y (suc j))
  | pair-update q (λ i → a (suc i)) (λ i → b (suc i)) y j
  | R.distribˡ q (b 0 ⊗ y (suc j)) (pair (λ i → b (suc i)) y j) = Add.medial _ _ _ _

pair-shift : ∀ f y j → pair (delay f) y (suc j) ≡ pair f y j
pair-shift f y j rewrite R.zeroˡ (y (suc j)) = R.+-identityˡ _

prefix-update : ∀ n q a b → zipWith (λ u v → u ⊕ (q ⊗ v)) (prefix n a) (prefix n b) ≡ prefix n (update q a b)
prefix-update zero q a b = refl
prefix-update (suc n) q a b = cong (update q a b 0 ∷_) (prefix-update n q (λ i → a (suc i)) (λ i → b (suc i)))

private
  truncate-prefix : ∀ {m n} (h : m ≤ n) f → truncate h (prefix n f) ≡ prefix m f
  truncate-prefix z≤n f = refl
  truncate-prefix (s≤s h) f = cong (f 0 ∷_) (truncate-prefix h (λ i → f (suc i)))

prefix-shift : ∀ t f → S.shift (prefix (suc t) f) ≡ prefix (suc t) (delay f)
prefix-shift t f = cong (0𝔽 ∷_) (truncate-prefix (N.n≤1+n t) f)

start : ∀ t → 1𝔽 ∷ replicate t 0𝔽 ≡ prefix (suc t) unit
start t = cong (1𝔽 ∷_) (zero-prefix t)
  where
  zero-prefix : ∀ n → replicate n 0𝔽 ≡ prefix n (λ _ → 0𝔽)
  zero-prefix zero = refl
  zero-prefix (suc n) = cong (0𝔽 ∷_) (zero-prefix n)

discrepancy : ∀ t f → f 0 ≡ 1𝔽 → Beyond (suc t) f → ∀ y m →
  y m ⊕ S.inner (tail (prefix (suc t) f)) (past y m) ≡ pair f y m
discrepancy t f norm bound y m = trans (cong (y m ⊕_) (history (prefix t (λ i → f (suc i))) y m))
  (trans (cong (_⊕ delay (conv (prefix t (λ i → f (suc i))) y) m) (sym (trans (cong (_⊗ y m) norm) (R.*-identityˡ (y m)))))
    (realise (suc t) f bound y m))
