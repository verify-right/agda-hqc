{-# OPTIONS --safe --without-K #-}
module HQC.KeyEquation where

open import HQC.Byte
open import HQC.Field using (Distinct)
open import HQC.Moments using (moment; weight; _^_; cancel-factor; positive-sparse-zero)
import HQC.ReedSolomon as RS
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import Data.Nat.Base using (ℕ; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; replicate; lookup; zipWith)
import Data.Vec.Properties as VP
open import Data.Fin.Base as F using (Fin)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; trans; sym)

-- q(E) on a sequence, with E the forward shift. Its roots are position
-- locators beta. The reciprocal polynomial has roots beta^{-1}.
apply : ∀ {d} → Vec Byte d → (ℕ → Byte) → ℕ → Byte
apply [] s j = 0𝔽
apply (c ∷ q) s j = (c ⊗ s j) ⊕ apply q s (suc j)

weigh : ∀ {n} → (Byte → Byte) → Vec Byte n → Vec Byte n → Vec Byte n
weigh f = zipWith (λ x a → a ⊗ f x)

private
  apply-zero : ∀ {d} (q : Vec Byte d) j → apply q (λ _ → 0𝔽) j ≡ 0𝔽
  apply-zero [] j = refl
  apply-zero (c ∷ q) j rewrite R.zeroʳ c | apply-zero q (suc j) = refl

  apply-add : ∀ {d} (q : Vec Byte d) f g j →
    apply q (λ k → f k ⊕ g k) j ≡ apply q f j ⊕ apply q g j
  apply-add [] f g j = refl
  apply-add (c ∷ q) f g j rewrite R.distribˡ c (f j) (g j) | apply-add q f g (suc j) =
    Add.medial (c ⊗ f j) (c ⊗ g j) (apply q f (suc j)) (apply q g (suc j))

  combine : ∀ a x c u v → (c ⊗ (a ⊗ u)) ⊕ ((a ⊗ v) ⊗ (x ⊗ u)) ≡ (a ⊗ (c ⊕ (x ⊗ v))) ⊗ u
  combine a x c u v = trans (cong₂ _⊕_ (sym (Mul.xy∙z≈y∙xz a c u))
    (trans (sym (R.*-assoc (a ⊗ v) x u))
      (cong (_⊗ u) (trans (R.*-assoc a v x) (cong (a ⊗_) (R.*-comm v x))))))
    (trans (sym (R.distribʳ u (a ⊗ c) (a ⊗ (x ⊗ v)))) (cong (_⊗ u) (sym (R.distribˡ a c (x ⊗ v)))))

  geometric : ∀ {d} (q : Vec Byte d) a x j →
    apply q (λ k → a ⊗ (x ^ k)) j ≡ (a ⊗ RS.eval q x) ⊗ (x ^ j)
  geometric [] a x j = sym (trans (cong (_⊗ (x ^ j)) (R.zeroʳ a)) (R.zeroˡ (x ^ j)))
  geometric (c ∷ q) a x j rewrite geometric q a x (suc j) = combine a x c (x ^ j) (RS.eval q x)

  bound : ∀ {n} f (xs as : Vec Byte n) → weight (weigh f xs as) ≤ weight as
  bound f [] [] = z≤n
  bound f (x ∷ xs) (a ∷ as) with a ≟ 0𝔽
  ... | yes refl rewrite R.zeroˡ (f x) = bound f xs as
  ... | no _ with (a ⊗ f x) ≟ 0𝔽
  ...   | yes _ = N.m≤n⇒m≤1+n (bound f xs as)
  ...   | no _  = s≤s (bound f xs as)

-- Transposing polynomial evaluation turns a recurrence on syndromes
-- into pointwise multiplication of the error magnitudes.
apply-moment : ∀ {n d} (q : Vec Byte d) (xs as : Vec Byte n) j →
  apply q (moment xs as) j ≡ moment xs (weigh (RS.eval q) xs as) j
apply-moment q [] [] j = apply-zero q j
apply-moment q (x ∷ xs) (a ∷ as) j = trans (apply-add q (λ k → a ⊗ (x ^ k)) (moment xs as) j)
  (cong₂ _⊕_ (geometric q a x j) (apply-moment q xs as j))

recurrence-roots : ∀ {n d} (q : Vec Byte d) (xs as : Vec Byte n) → Distinct xs →
  (∀ i → lookup xs i ≢ 0𝔽) → ∀ b → weight as ≤ b →
  (∀ j → j < b → apply q (moment xs as) (suc j) ≡ 0𝔽) →
  ∀ i → lookup as i ≢ 0𝔽 → RS.eval q (lookup xs i) ≡ 0𝔽
recurrence-roots {n} q xs as ds nz b small recurrence i active = cancel-factor value a active
  (trans (R.*-comm value a) (trans (sym (VP.lookup-zipWith (λ x m → m ⊗ RS.eval q x) i xs as))
    (trans (cong (λ v → lookup v i) allzero) (VP.lookup-replicate i 0𝔽))))
  where
  a = lookup as i
  value = RS.eval q (lookup xs i)
  allzero = positive-sparse-zero xs (weigh (RS.eval q) xs as) ds nz b (N.≤-trans (bound (RS.eval q) xs as) small)
    (λ j lt → trans (sym (apply-moment q xs as (suc j))) (recurrence j lt))
