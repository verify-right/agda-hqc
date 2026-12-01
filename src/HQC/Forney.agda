{-# OPTIONS --safe --without-K #-}
module HQC.Forney where

open import HQC.Byte
open import HQC.Field using (Distinct; inverse-law; xor-zero)
open import HQC.Moments using (cancel-factor)
import HQC.ReedSolomon as RS
open RS using (eval; _⊞_; eval-add)
open import HQC.SyndromeDecoder using (correctSymbol; oddTerms)
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import Data.Bool.Base using (Bool; false; true; not)
open import Data.Nat.Base using (suc)
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; map; lookup)
open import Data.Fin.Base as F using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; trans; sym)

term : ∀ {n} → Byte → Vec Byte n → Vec Byte (suc n)
term b p = 0𝔽 ∷ map (b ⊗_) p

factor : ∀ {n} → Byte → Vec Byte n → Vec Byte (suc n)
factor b p = (p ∷ʳ 0𝔽) ⊞ term b p

locator : ∀ {n} → Vec Byte n → Vec Byte (suc n)
locator [] = 1𝔽 ∷ []
locator (b ∷ bs) = factor b (locator bs)

-- Z = sigma + sum_i e_i b_i X product_{j != i}(1 + b_j X).
-- Its constant coefficient is one, as in the HQC magnitude routine.
numerator : ∀ {n} → Vec Byte n → Vec Byte n → Vec Byte (suc n)
numerator [] [] = 1𝔽 ∷ []
numerator (b ∷ bs) (e ∷ es) = factor b (numerator bs es) ⊞ term (e ⊗ b) (locator bs)

private
  pad : ∀ {n} (p : Vec Byte n) x → eval (p ∷ʳ 0𝔽) x ≡ eval p x
  pad [] x rewrite R.zeroʳ x = refl
  pad (a ∷ p) x = cong (λ v → a ⊕ (x ⊗ v)) (pad p x)

  scaled : ∀ {n} b (p : Vec Byte n) x → eval (map (b ⊗_) p) x ≡ b ⊗ eval p x
  scaled b [] x = sym (R.zeroʳ b)
  scaled b (a ∷ p) x rewrite scaled b p x | Mul.x∙yz≈y∙xz x b (eval p x) =
    sym (R.distribˡ b a (x ⊗ eval p x))

  term-value : ∀ {n} b (p : Vec Byte n) x → eval (term b p) x ≡ (x ⊗ b) ⊗ eval p x
  term-value b p x = trans (R.+-identityˡ _) (trans (cong (x ⊗_) (scaled b p x)) (sym (R.*-assoc x b (eval p x))))

  f : Byte → Byte → Byte
  f b x = 1𝔽 ⊕ (x ⊗ b)

  value : ∀ {n} b (p : Vec Byte n) x → eval (factor b p) x ≡ f b x ⊗ eval p x
  value b p x = trans (eval-add (p ∷ʳ 0𝔽) (term b p) x)
    (trans (cong₂ _⊕_ (trans (pad p x) (sym (R.*-identityˡ (eval p x)))) (term-value b p x))
      (sym (R.distribʳ (eval p x) 1𝔽 (x ⊗ b))))

  select-add : ∀ {n} flag (p q : Vec Byte n) → oddTerms flag (p ⊞ q) ≡ oddTerms flag p ⊞ oddTerms flag q
  select-add flag [] [] = refl
  select-add false (a ∷ p) (b ∷ q) = cong (0𝔽 ∷_) (select-add true p q)
  select-add true (a ∷ p) (b ∷ q) = cong ((a ⊕ b) ∷_) (select-add false p q)

  select-pad : ∀ {n} flag (p : Vec Byte n) → oddTerms flag (p ∷ʳ 0𝔽) ≡ oddTerms flag p ∷ʳ 0𝔽
  select-pad false [] = refl
  select-pad true [] = refl
  select-pad false (a ∷ p) = cong (0𝔽 ∷_) (select-pad true p)
  select-pad true (a ∷ p) = cong (a ∷_) (select-pad false p)

  select-scale : ∀ {n} flag b (p : Vec Byte n) → oddTerms flag (map (b ⊗_) p) ≡ map (b ⊗_) (oddTerms flag p)
  select-scale flag b [] = refl
  select-scale false b (a ∷ p) = cong₂ _∷_ (sym (R.zeroʳ b)) (select-scale true b p)
  select-scale true b (a ∷ p) = cong ((b ⊗ a) ∷_) (select-scale false b p)

  partition : ∀ {n} flag (p : Vec Byte n) → oddTerms flag p ⊞ oddTerms (not flag) p ≡ p
  partition flag [] = refl
  partition false (a ∷ p) = cong₂ _∷_ (R.+-identityˡ a) (partition true p)
  partition true (a ∷ p) = cong₂ _∷_ (R.+-identityʳ a) (partition false p)

  combine : ∀ h o v → o ⊕ (h ⊗ v) ≡ ((1𝔽 ⊕ h) ⊗ o) ⊕ (h ⊗ (o ⊕ v))
  combine h o v rewrite R.distribʳ o 1𝔽 h | R.*-identityˡ o | R.distribˡ h o v
    | R.+-assoc o (h ⊗ o) ((h ⊗ o) ⊕ (h ⊗ v)) | sym (R.+-assoc (h ⊗ o) (h ⊗ o) (h ⊗ v))
    | R.-‿inverseʳ (h ⊗ o) | R.+-identityˡ (h ⊗ v) = refl

-- In characteristic two the selected terms evaluate to X times the formal
-- derivative. This is the product rule for the exact mask used by HQC.
odd-factor : ∀ {n} b (p : Vec Byte n) x → eval (oddTerms false (factor b p)) x ≡
  (f b x ⊗ eval (oddTerms false p) x) ⊕ ((x ⊗ b) ⊗ eval p x)
odd-factor b p x rewrite select-add false (p ∷ʳ 0𝔽) (term b p) | select-pad false p | select-scale true b p
  | eval-add (oddTerms false p ∷ʳ 0𝔽) (term b (oddTerms true p)) x
  | pad (oddTerms false p) x | term-value b (oddTerms true p) x =
    trans (combine (x ⊗ b) (eval (oddTerms false p) x) (eval (oddTerms true p) x))
      (cong (λ y → (f b x ⊗ eval (oddTerms false p) x) ⊕ ((x ⊗ b) ⊗ y))
        (trans (sym (eval-add (oddTerms false p) (oddTerms true p) x)) (cong (λ v → eval v x) (partition false p))))

private
  z-step : ∀ {n} b e (xs es : Vec Byte n) x → eval (numerator (b ∷ xs) (e ∷ es)) x ≡
    (f b x ⊗ eval (numerator xs es) x) ⊕ (e ⊗ ((x ⊗ b) ⊗ eval (locator xs) x))
  z-step b e xs es x = trans (eval-add (factor b (numerator xs es)) (term (e ⊗ b) (locator xs)) x)
    (cong₂ _⊕_ (value b (numerator xs es) x) (trans (term-value (e ⊗ b) (locator xs) x)
      (trans (R.*-assoc x (e ⊗ b) y) (trans (cong (x ⊗_) (R.*-assoc e b y))
        (trans (Mul.x∙yz≈y∙xz x e (b ⊗ y)) (cong (e ⊗_) (sym (R.*-assoc x b y))))))))
    where y = eval (locator xs) x

  invˡ : ∀ b → b ≢ 0𝔽 → inverse b ⊗ b ≡ 1𝔽
  invˡ b nz = trans (R.*-comm (inverse b) b) (inverse-law b nz)

  off : ∀ a b → b ≢ 0𝔽 → a ≢ b → f a (inverse b) ≢ 0𝔽
  off a b nz sep eq = sep (sym (trans (sym (R.*-identityʳ b)) (trans (cong (b ⊗_) (xor-zero 1𝔽 (inverse b ⊗ a) eq))
    (trans (sym (R.*-assoc b (inverse b) a)) (trans (cong (_⊗ a) (inverse-law b nz)) (R.*-identityˡ a))))))

off-support : ∀ {n} (xs : Vec Byte n) b → b ≢ 0𝔽 → (∀ i → lookup xs i ≢ b) → eval (locator xs) (inverse b) ≢ 0𝔽
off-support [] b nz sep eq rewrite R.zeroʳ (inverse b) with eq
... | ()
off-support (a ∷ xs) b nz sep eq = off a b nz (sep F.zero) (cancel-factor (f a (inverse b)) (eval (locator xs) (inverse b))
  (off-support xs b nz (λ i → sep (F.suc i))) (trans (sym (value a (locator xs) (inverse b))) eq))

-- At every listed position: the locator vanishes, its odd part is nonzero,
-- and Z equals the true magnitude times that odd part.
at-error : ∀ {n} (xs es : Vec Byte n) (i : Fin n) → Distinct xs → lookup xs i ≢ 0𝔽 →
  let x = inverse (lookup xs i)
      o = eval (oddTerms false (locator xs)) x
  in (eval (locator xs) x ≡ 0𝔽) × (o ≢ 0𝔽) × (eval (numerator xs es) x ≡ lookup es i ⊗ o)
at-error (b ∷ xs) (e ∷ es) F.zero (sep , ds) nz rewrite value b (locator xs) (inverse b)
  | odd-factor b (locator xs) (inverse b) | z-step b e xs es (inverse b) | invˡ b nz
  | R.zeroˡ (eval (locator xs) (inverse b)) | R.zeroˡ (eval (oddTerms false (locator xs)) (inverse b))
  | R.zeroˡ (eval (numerator xs es) (inverse b)) | R.*-identityˡ (eval (locator xs) (inverse b))
  | R.+-identityˡ (eval (locator xs) (inverse b)) | R.+-identityˡ (e ⊗ eval (locator xs) (inverse b)) =
    refl , off-support xs b nz (λ j eq → sep j (trans (cong (_⊕ b) eq) (R.-‿inverseʳ b))) , refl
at-error (b ∷ xs) (e ∷ es) (F.suc i) (sep , ds) nz = step (at-error xs es i ds nz)
  where
  γ = lookup xs i
  x = inverse γ
  a = lookup es i
  o = eval (oddTerms false (locator xs)) x
  z = eval (numerator xs es) x
  o′ = eval (oddTerms false (locator (b ∷ xs))) x
  different : b ≢ γ
  different eq = sep i (trans (cong (_⊕ b) (sym eq)) (R.-‿inverseʳ b))
  step : (eval (locator xs) x ≡ 0𝔽) × (o ≢ 0𝔽) × (z ≡ a ⊗ o) →
    (eval (locator (b ∷ xs)) x ≡ 0𝔽) × (o′ ≢ 0𝔽) × (eval (numerator (b ∷ xs) (e ∷ es)) x ≡ a ⊗ o′)
  step (root , odd≠0 , mag) rewrite value b (locator xs) x | odd-factor b (locator xs) x | z-step b e xs es x
    | root | R.zeroʳ (x ⊗ b) | R.zeroʳ (f b x) | R.zeroʳ e | R.+-identityʳ (f b x ⊗ o)
    | R.+-identityʳ (f b x ⊗ z) | mag =
      refl , (λ h → off b γ nz different (cancel-factor (f b x) o odd≠0 h)) , Mul.x∙yz≈y∙xz (f b x) a o

forney : ∀ {n} (xs es : Vec Byte n) (i : Fin n) → Distinct xs → lookup xs i ≢ 0𝔽 → ∀ a →
  correctSymbol (locator xs) (numerator xs es) (oddTerms false (locator xs)) (lookup xs i) a ≡ a ⊕ lookup es i
forney xs es i ds nz a with at-error xs es i ds nz
... | root , odd≠0 , mag rewrite root = cong (a ⊕_) (trans (cong (_⊗ inverse o) mag)
  (trans (R.*-assoc (lookup es i) o (inverse o))
    (trans (cong (lookup es i ⊗_) (inverse-law o odd≠0)) (R.*-identityʳ (lookup es i)))))
  where o = eval (oddTerms false (locator xs)) (inverse (lookup xs i))
