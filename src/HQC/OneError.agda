{-# OPTIONS --safe --without-K #-}
module HQC.OneError where

open import HQC.Byte
open import HQC.Field using (ring; Distinct; inverse-law; xor-zero; isZero-nonzero)
open import HQC.Moments using (moment; _^_; cancel-factor)
open import HQC.SymbolDistance using (moment-horner; root-at; orbit-at; one-power)
open import HQC.GeometricLocator using (linear; inner-tap; locator-geometric)
import HQC.ReedSolomon as RS
open RS using (_⊞_)
import HQC.SyndromeDecoder as S
open S using (orbit; powers; inner; correctSymbol; oddTerms; numerators; numeratorCoeffs)
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; replicate; zipWith; toList; tabulate)
import Data.Vec.Properties as VP
open import Data.List.Base as L using (List; []; _∷_)
open import Data.Bool.Base using (Bool; false; true)
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)

open import HQC.SyndromeColumns public using (pulse)
open import HQC.SyndromeColumns using (geometric-syndromes)

private
  zero-numerators : ∀ n l count β a hist →
    numeratorCoeffs (β ∷ replicate n 0𝔽) (replicate l 0𝔽) (toList (orbit count β (β ⊗ a))) (a ∷ hist) ≡ replicate l 0𝔽
  zero-numerators n zero count β a hist = refl
  zero-numerators n (suc l) zero β a hist = cong (0𝔽 ∷_) (zero-numerators n l zero β 0𝔽 (a ∷ hist))
  zero-numerators n (suc l) (suc count) β a hist rewrite inner-tap n β a hist | R.-‿inverseʳ (β ⊗ a) =
    cong (0𝔽 ∷_) (zero-numerators n l count β (β ⊗ a) (a ∷ hist))

  z-linear : ∀ n count β s → 1𝔽 ∷ numerators (β ∷ replicate n 0𝔽) (toList (orbit (suc count) β s)) [] ≡ linear n 1𝔽 (β ⊕ s)
  z-linear n count β s rewrite R.+-identityʳ s | zero-numerators n n count β s [] = refl

  odd-zeros : ∀ n b → oddTerms b (replicate n 0𝔽) ≡ replicate n 0𝔽
  odd-zeros zero b = refl
  odd-zeros (suc n) false = cong (0𝔽 ∷_) (odd-zeros n true)
  odd-zeros (suc n) true = cong (0𝔽 ∷_) (odd-zeros n false)

  eval-zero : ∀ n x → RS.eval (replicate n 0𝔽) x ≡ 0𝔽
  eval-zero zero x = refl
  eval-zero (suc n) x rewrite eval-zero n x | R.zeroʳ x = refl

  eval-linear : ∀ n a b x → RS.eval (linear n a b) x ≡ a ⊕ (x ⊗ b)
  eval-linear n a b x rewrite eval-zero n x | R.zeroʳ x | R.+-identityʳ b = refl

  inv-left : ∀ β → β ≢ 0𝔽 → inverse β ⊗ β ≡ 1𝔽
  inv-left β nz = trans (R.*-comm (inverse β) β) (inverse-law β nz)

  hit : ∀ n β e → β ≢ 0𝔽 →
    correctSymbol (linear n 1𝔽 β) (linear n 1𝔽 (β ⊕ (β ⊗ e))) (linear n 0𝔽 β) β e ≡ 0𝔽
  hit n β e nz rewrite eval-linear n 1𝔽 β (inverse β) | inv-left β nz
    | eval-linear n 0𝔽 β (inverse β) | inv-left β nz
    | eval-linear n 1𝔽 (β ⊕ (β ⊗ e)) (inverse β) | R.distribˡ (inverse β) β (β ⊗ e)
    | sym (R.*-assoc (inverse β) β e) | inv-left β nz | R.*-identityˡ e
    | sym (R.+-assoc 1𝔽 1𝔽 e) | R.+-identityˡ e | inverse-one | R.*-identityʳ e = R.-‿inverseʳ e

  nonroot : ∀ β γ → γ ≢ 0𝔽 → γ ≢ β → 1𝔽 ⊕ (inverse γ ⊗ β) ≢ 0𝔽
  nonroot β γ nz neq eq = neq (trans (sym (R.*-identityʳ γ))
    (trans (cong (γ ⊗_) (xor-zero 1𝔽 (inverse γ ⊗ β) eq))
    (trans (sym (R.*-assoc γ (inverse γ) β)) (trans (cong (_⊗ β) (inverse-law γ nz)) (R.*-identityˡ β)))))

  miss : ∀ n β γ e v → γ ≢ 0𝔽 → γ ≢ β →
    correctSymbol (linear n 1𝔽 β) (linear n 1𝔽 (β ⊕ (β ⊗ e))) (linear n 0𝔽 β) γ v ≡ v
  miss n β γ e v nz neq rewrite eval-linear n 1𝔽 β (inverse γ) | isZero-nonzero (1𝔽 ⊕ (inverse γ ⊗ β)) (nonroot β γ nz neq) = refl

  repairAt : ℕ → Byte → Byte → Byte → Byte → Byte
  repairAt n β e = correctSymbol (linear n 1𝔽 β) (linear n 1𝔽 (β ⊕ (β ⊗ e))) (linear n 0𝔽 β)

  away : ∀ n β e {l} (xs : Vec Byte l) → (∀ i → lookup xs i ≢ 0𝔽) → (∀ i → lookup xs i ≢ β) →
    zipWith (repairAt n β e) xs (replicate l 0𝔽) ≡ replicate l 0𝔽
  away n β e [] nz sep = refl
  away n β e (x ∷ xs) nz sep = cong₂ _∷_ (miss n β x e 0𝔽 (nz F.zero) (sep F.zero))
    (away n β e xs (λ j → nz (F.suc j)) (λ j → sep (F.suc j)))

  repair-pulse : ∀ n e {l} (xs : Vec Byte l) i → Distinct xs → (∀ j → lookup xs j ≢ 0𝔽) →
    zipWith (repairAt n (lookup xs i) e) xs (pulse i e) ≡ replicate l 0𝔽
  repair-pulse n e (x ∷ xs) F.zero (sep , ds) nz = cong₂ _∷_ (hit n x e (nz F.zero))
    (away n x e xs (λ j → nz (F.suc j)) (λ j eq → sep j (trans (cong (_⊕ x) eq) (R.-‿inverseʳ x))))
  repair-pulse n e (x ∷ xs) (F.suc i) (sep , ds) nz = cong₂ _∷_
    (miss n (lookup xs i) x e 0𝔽 (nz F.zero)
      (λ eq → sep i (trans (cong ((lookup xs i) ⊕_) eq) (R.-‿inverseʳ (lookup xs i)))))
    (repair-pulse n e xs i ds (λ j → nz (F.suc j)))

drop-zip : ∀ {k} p (f : Byte → Byte → Byte) (xs ys : Vec Byte (p + k)) →
  zipWith f (RS.drop p xs) (RS.drop p ys) ≡ RS.drop p (zipWith f xs ys)
drop-zip zero f xs ys = refl
drop-zip (suc p) f (x ∷ xs) (y ∷ ys) = drop-zip p f xs ys

drop-zero : ∀ p k → RS.drop p (replicate (p + k) 0𝔽) ≡ replicate k 0𝔽
drop-zero zero k = refl
drop-zero (suc p) k = drop-zero p k

private
  locate : ∀ n len → 2 ≤ len → ∀ β s → s ≢ 0𝔽 → S.locator (suc n) (toList (orbit len β s)) ≡ linear n 1𝔽 β
  locate n (suc (suc l)) (s≤s (s≤s _)) β s = locator-geometric n l β s

  add-zero : ∀ {k} (m : Vec Byte k) → m ⊞ replicate k 0𝔽 ≡ m
  add-zero [] = refl
  add-zero (a ∷ as) = cong₂ _∷_ (R.+-identityʳ a) (add-zero as)

module Code (l k : ℕ) where
  t = suc l
  open S.Code t k using (p; n; decode; choose; repair; error-response; roots)
  xs = powers n 1𝔽

  private
    enough : 2 ≤ p
    enough = s≤s (N.≤-trans (s≤s Data.Nat.Base.z≤n) (N.m≤n+m (suc l) l))

    choose-orbit : ∀ msg β e → β ⊗ e ≢ 0𝔽 →
      choose msg (orbit p β (β ⊗ e)) ≡ zipWith (repairAt l β e) (RS.drop p xs) msg
    choose-orbit msg β e snz rewrite isZero-nonzero (β ⊗ e) snz = trans
      (cong (repair msg (toList (orbit p β (β ⊗ e)))) (locate l p enough β (β ⊗ e) snz))
      (cong₂ (λ z od → zipWith (correctSymbol (linear l 1𝔽 β) z od) (RS.drop p xs) msg)
        (z-linear l (l + suc l) β (β ⊗ e)) (cong (λ v → 0𝔽 ∷ β ∷ v) (odd-zeros l false)))

  pulse-response : Distinct xs → (∀ j → lookup xs j ≢ 0𝔽) → ∀ i e → e ≢ 0𝔽 →
    decode (pulse i e) ≡ replicate k 0𝔽
  pulse-response ds nz i e enz = trans (cong (choose msg) (geometric-syndromes p i e))
    (trans (choose-orbit msg β e (λ eq → nz i (cancel-factor β e enz eq)))
    (trans (drop-zip p (repairAt l β e) xs (pulse i e))
      (trans (cong (RS.drop p) (repair-pulse l e xs i ds nz)) (drop-zero p k))))
    where
    β = lookup xs i
    msg = RS.drop p (pulse i e)

  correct-one : ∀ g → (∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup roots j) ≡ 0𝔽) →
    Distinct xs → (∀ j → lookup xs j ≢ 0𝔽) → ∀ m i e → e ≢ 0𝔽 →
    decode (RS.encode g m ⊞ pulse i e) ≡ m
  correct-one g root ds nz m i e enz = trans (error-response g root m (pulse i e))
    (trans (cong (m ⊞_) (pulse-response ds nz i e enz)) (add-zero m))
