{-# OPTIONS --safe --cubical-compatible #-}
module HQC.ErrorSupport where

open import HQC.Byte
open import HQC.Field using (ring; Distinct)
open import HQC.Moments using (moment; weight; _^_)
open import Algebra.Bundles using (CommutativeRing)
private module R = CommutativeRing ring
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable using (yes; no)

-- Preserve the order of the full word while dropping zero error bytes.
data Support : ∀ {n s} → Vec Byte n → Vec Byte n → Vec Byte s → Vec Byte s → Set where
  done : Support [] [] [] []
  skip : ∀ {n s b} {xs w : Vec Byte n} {bs es : Vec Byte s} → Support xs w bs es → Support (b ∷ xs) (0𝔽 ∷ w) bs es
  keep : ∀ {n s b e} {xs w : Vec Byte n} {bs es : Vec Byte s} → Support xs w bs es → Support (b ∷ xs) (e ∷ w) (b ∷ bs) (e ∷ es)

support : ∀ {n} (xs w : Vec Byte n) → Σ (Vec Byte (weight w)) (λ bs → Σ (Vec Byte (weight w)) (Support xs w bs))
support [] [] = [] , [] , done
support (b ∷ xs) (e ∷ w) with support xs w | e ≟ 0𝔽
... | bs , es , h | yes refl = bs , es , skip h
... | bs , es , h | no _ = (b ∷ bs) , (e ∷ es) , keep h

support-weight : ∀ {n s} {xs w : Vec Byte n} {bs es : Vec Byte s} → Support xs w bs es → weight w ≤ s
support-weight done = z≤n
support-weight (skip h) = support-weight h
support-weight (keep {e = e} h) with e ≟ 0𝔽
... | yes _ = N.m≤n⇒m≤1+n (support-weight h)
... | no _ = s≤s (support-weight h)

support-moment : ∀ {n s} {xs w : Vec Byte n} {bs es : Vec Byte s} → Support xs w bs es → ∀ j → moment xs w j ≡ moment bs es j
support-moment done j = refl
support-moment (skip {b = b} {xs} {w} h) j rewrite R.zeroˡ (b ^ j) | R.+-identityˡ (moment xs w j) = support-moment h j
support-moment (keep {b = b} {e} h) j = cong ((e ⊗ (b ^ j)) ⊕_) (support-moment h j)

restrict : ∀ {n s} {xs w : Vec Byte n} {bs es : Vec Byte s} → Support xs w bs es → (P : Byte → Set) →
  (∀ i → P (lookup xs i)) → ∀ j → P (lookup bs j)
restrict (skip h) P all j = restrict h P (λ i → all (F.suc i)) j
restrict (keep h) P all F.zero = all F.zero
restrict (keep h) P all (F.suc j) = restrict h P (λ i → all (F.suc i)) j

distinct : ∀ {n s} {xs w : Vec Byte n} {bs es : Vec Byte s} → Support xs w bs es → Distinct xs → Distinct bs
distinct done d = d
distinct (skip h) (_ , ds) = distinct h ds
distinct (keep {b = b} h) (sep , ds) = restrict h (λ x → x ⊕ b ≢ 0𝔽) sep , distinct h ds

data Site {s} (b e : Byte) (bs es : Vec Byte s) : Set where
  absent : e ≡ 0𝔽 → (∀ i → lookup bs i ≢ b) → Site b e bs es
  present : ∀ i → lookup bs i ≡ b → lookup es i ≡ e → Site b e bs es

private
  unequal : ∀ {a b} → a ⊕ b ≢ 0𝔽 → a ≢ b
  unequal {a} h refl = h (R.-‿inverseʳ a)

site : ∀ {n s} {xs w : Vec Byte n} {bs es : Vec Byte s} → Support xs w bs es → Distinct xs →
  ∀ j → Site (lookup xs j) (lookup w j) bs es
site (skip {b = b} h) (sep , ds) F.zero = absent refl (restrict h (_≢ b) (λ i → unequal (sep i)))
site (skip h) (_ , ds) (F.suc j) = site h ds j
site (keep h) ds F.zero = present F.zero refl refl
site (keep h) (sep , ds) (F.suc j) with site h ds j
... | present i pos val = present (F.suc i) pos val
... | absent ez none = absent ez λ { F.zero eq → unequal (sep j) (sym eq) ; (F.suc i) → none i }


-- If the number of listed sites equals the Hamming weight, each listed
-- magnitude is nonzero. This holds in particular for the extracted support.
all-active : ∀ {n s} {xs w : Vec Byte n} {bs es : Vec Byte s} →
  (h : Support xs w bs es) → weight w ≡ s → ∀ i → lookup es i ≢ 0𝔽
all-active (skip h) eq i = all-active h eq i
all-active (keep {s = s} {e = e} h) eq i with e ≟ 0𝔽
... | yes _ = λ _ → N.n≮n s (Relation.Binary.PropositionalEquality.subst (_≤ s) eq (support-weight h))
... | no neq with i
...   | F.zero = neq
...   | F.suc j = all-active h (N.suc-injective eq) j
