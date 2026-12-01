{-# OPTIONS --safe --without-K #-}
module HQC.PolynomialEuclid where

open import HQC.Byte
open import HQC.Field using (inverse-law)
open import HQC.PolynomialAction
open import HQC.PolynomialDivision using (divide)
open import HQC.KeyEquation using (apply)
import HQC.ReedSolomon as RS
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.+-commutativeSemigroup as Add
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; sym)

private
  zeroP oneP : Poly
  zeroP = pack []
  oneP = pack (1𝔽 ∷ [])

  one-act : ∀ f j → act oneP f j ≡ f j
  one-act f j = trans (R.+-identityʳ (1𝔽 ⊗ f j)) (R.*-identityˡ (f j))

  plus : ∀ p q f j → act (p +ᵖ q) f j ≡ act p f j ⊕ act q f j
  plus p q = add-law (proj₂ p) (proj₂ q)

  times : ∀ p q f j → act (p *ᵖ q) f j ≡ act p (act q f) j
  times p q = product-law (proj₂ p) (proj₂ q)

-- View the trimmed divisor as a unit times a monic polynomial. Its
-- degree is strictly below the length of the original representation.
data Leading {n} (v : Vec Byte n) : Set where
  all-zero : (∀ f j → apply v f j ≡ 0𝔽) → Leading v
  monic : ∀ p → p < n → (g : Vec Byte p) (u : Byte) →
    (∀ f j → apply (g ∷ʳ 1𝔽) f j ≡ u ⊗ apply v f j) → Leading v

leading : ∀ {n} (v : Vec Byte n) → Leading v
leading [] = all-zero (λ f j → refl)
leading (a ∷ v) with leading v
... | monic p lt g u norm = monic (suc p) (s≤s lt) ((u ⊗ a) ∷ g) u (λ f j →
  trans (cong₂ _⊕_ (R.*-assoc u a (f j)) (norm f (suc j))) (sym (R.distribˡ u (a ⊗ f j) (apply v f (suc j)))))
... | all-zero van with a ≟ 0𝔽
...   | yes refl = all-zero (λ f j → trans (cong₂ _⊕_ (R.zeroˡ (f j)) (van f (suc j))) refl)
...   | no nz = monic 0 (s≤s z≤n) [] (inverse a) norm
  where
  norm : ∀ f j → apply (1𝔽 ∷ []) f j ≡ inverse a ⊗ apply (a ∷ v) f j
  norm f j rewrite van f (suc j) | R.+-identityʳ (a ⊗ f j) | sym (R.*-assoc (inverse a) a (f j))
    | R.*-comm (inverse a) a | inverse-law a nz = R.+-identityʳ _

private
  scale-input : ∀ {n} (q : Vec Byte n) u f j →
    apply q (λ k → u ⊗ f k) j ≡ u ⊗ apply q f j
  scale-input [] u f j = sym (R.zeroʳ u)
  scale-input (a ∷ q) u f j rewrite Mul.x∙yz≈y∙xz a u (f j) | scale-input q u f (suc j) =
    sym (R.distribˡ u (a ⊗ f j) (apply q f (suc j)))

-- Division handles a padded divisor, including the identically zero case.
-- In the nonzero case p is the degree used by monic long division.
data Division (a : Poly) {n} (b : Vec Byte n) : Set where
  zero-divisor : (∀ f j → apply b f j ≡ 0𝔽) → Division a b
  divided : ∀ p → p < n → (g : Vec Byte p) (u : Byte) →
    (∀ f j → apply (g ∷ʳ 1𝔽) f j ≡ u ⊗ apply b f j) → (q : Poly) (r : Vec Byte p) →
    (∀ f j → act a f j ≡ act q (apply b f) j ⊕ apply r f j) → Division a b

divide-by : ∀ a {n} (b : Vec Byte n) → Division a b
divide-by a b with leading b
... | all-zero van = zero-divisor van
... | monic p lt g u norm = divided p lt g u norm scaled (proj₂ qr) division
  where
  qr = divide g (proj₂ a)
  q = proj₁ qr
  scaled = pack (Data.Vec.Base.map (u ⊗_) q)
  rem = pack (proj₂ qr)
  division : ∀ f j → act a f j ≡ act scaled (apply b f) j ⊕ act rem f j
  division f j = trans (divide-law g (proj₂ a) f j)
    (cong (_⊕ act rem f j) (trans (apply-cong q (norm f) j)
      (trans (scale-input q u (apply b f) j) (sym (scale-law u q (apply b f) j)))))


-- A linear combination is stated on arbitrary streams. Applying it to an
-- impulse gives the formal coefficient identity at any exponent.
Combination : Poly → Poly → Poly → Poly → Poly → Set
Combination d u a v b = ∀ f j → act d f j ≡ act u (act a f) j ⊕ act v (act b f) j

record Result (a b : Poly) : Set where
  constructor result
  field
    gcd left right : Poly
    bezout : Combination gcd left a right b
    divides-left : gcd ∣ a
    divides-right : gcd ∣ b
open Result public

private
  factor : ∀ d a b u v z → Combination z u a v b → d ∣ a → d ∣ b → d ∣ z
  factor d a b u v z h (pa , ha) (pb , hb) = q , proof
    where
    q = (u *ᵖ pa) +ᵖ (v *ᵖ pb)
    part : ∀ c k y → (y ≃ k *ᵖ d) → ∀ f j → act c (act y f) j ≡ act (c *ᵖ k) (act d f) j
    part c k y e f j = trans (apply-cong (proj₂ c) (λ i → trans (e f i) (times k d f i)) j)
      (sym (times c k (act d f) j))
    proof : z ≃ q *ᵖ d
    proof f j = trans (h f j) (trans (cong₂ _⊕_ (part u pa a ha f j) (part v pb b hb f j))
      (trans (sym (plus (u *ᵖ pa) (v *ᵖ pb) (act d f) j)) (sym (times q d f j))))

greatest : ∀ {a b} (r : Result a b) d → d ∣ a → d ∣ b → d ∣ gcd r
greatest {a} {b} r d = factor d a b (left r) (right r) (gcd r) (bezout r)

bezout-polynomial : ∀ {a b} (r : Result a b) → gcd r ≃ (left r *ᵖ a) +ᵖ (right r *ᵖ b)
bezout-polynomial {a} {b} r f j = trans (bezout r f j)
  (trans (cong₂ _⊕_ (sym (times (left r) a f j)) (sym (times (right r) b f j)))
    (sym (plus (left r *ᵖ a) (right r *ᵖ b) f j)))

private
  finish : ∀ a b → (∀ f j → act b f j ≡ 0𝔽) → Result a b
  finish a b van = result a oneP zeroP
    (λ f j → sym (trans (R.+-identityʳ _) (one-act (act a f) j)))
    (oneP , (λ f j → sym (trans (times oneP a f j) (one-act (act a f) j))))
    (zeroP , van)

  lift-row : ∀ a b q rem d u v → (∀ f j → act a f j ≡ act q (act b f) j ⊕ act rem f j) →
    Combination d u b v rem → Combination d v a (u +ᵖ (v *ᵖ q)) b
  lift-row a b q rem d u v div row f j = trans (row f j) (trans (cong (act u (act b f) j ⊕_)
      (trans (apply-cong (proj₂ v) (rem-law f) j) (distribute (proj₂ v) (act a f) (act q (act b f)) j)))
      (trans (Add.x∙yz≈y∙xz (act u (act b f) j) (act v (act a f) j) (act v (act q (act b f)) j))
        (cong (act v (act a f) j ⊕_) (trans (cong (act u (act b f) j ⊕_) (sym (times v q (act b f) j)))
          (sym (plus u (v *ᵖ q) (act b f) j))))))
    where
    rem-law : ∀ f j → act rem f j ≡ act a f j ⊕ act q (act b f) j
    rem-law f j = sym (trans (cong (_⊕ z) (div f j)) (trans (Add.xy∙z≈xz∙y z y z)
       (trans (cong (_⊕ y) (R.-‿inverseʳ z)) (R.+-identityˡ y))))
      where
      z = act q (act b f) j
      y = act rem f j

  step-back : ∀ a b q rem → (∀ f j → act a f j ≡ act q (act b f) j ⊕ act rem f j) →
    Result b rem → Result a b
  step-back a b q rem div r = result d v (u +ᵖ (v *ᵖ q)) (lift-row a b q rem d u v div (bezout r))
    (factor d b rem q oneP a (λ f j → trans (div f j) (cong (act q (act b f) j ⊕_) (sym (one-act (act rem f) j))))
      (divides-left r) (divides-right r)) (divides-left r)
    where
    d = gcd r
    u = left r
    v = right r
  go : ∀ fuel a {n} (b : Vec Byte n) → n ≤ fuel → Result a (pack b)
  go zero a [] _ = finish a (pack []) (λ f j → refl)
  go (suc fuel) a b room with divide-by a b
  ... | zero-divisor van = finish a (pack b) van
  ... | divided p lt g u norm q rem div = step-back a (pack b) q (pack rem) div
    (go fuel (pack b) rem (Data.Nat.Base.s≤s⁻¹ (N.≤-trans lt room)))

extended : ∀ a b → Result a b
extended a (n , b) = go n a b N.≤-refl


-- Early termination exposes the Bézout row used in Euclidean decoding.
-- The returned remainder has degree strictly below cutoff, including the
-- zero remainder when cutoff is zero. Cofactors retain their padding.
record Short (cutoff : ℕ) (a b : Poly) : Set where
  constructor short
  field
    length : ℕ
    fits : length ≤ cutoff
    remainder : Vec Byte length
    first second : Poly
    identity : Combination (pack remainder) first a second b

private
  end-zero : ∀ cutoff a b → (∀ f j → act b f j ≡ 0𝔽) → Short cutoff a b
  end-zero cutoff a b van = short 0 z≤n [] zeroP oneP
    (λ f j → sym (trans (R.+-identityˡ _) (trans (one-act (act b f) j) (van f j)) ))

  until : ∀ cutoff fuel a {n} (b : Vec Byte n) → n ≤ fuel → Short cutoff a (pack b)
  until cutoff zero a [] _ = end-zero cutoff a (pack []) (λ f j → refl)
  until cutoff (suc fuel) a b room with divide-by a b
  ... | zero-divisor van = end-zero cutoff a (pack b) van
  ... | divided p lt g u norm q rem div with p N.<? cutoff
  ...   | yes fit = short (suc p) fit (g ∷ʳ 1𝔽) zeroP (pack (u ∷ []))
      (λ f j → trans (norm f j) (sym (trans (R.+-identityˡ _) (R.+-identityʳ _))))
  ...   | no _ with until cutoff fuel (pack b) rem (Data.Nat.Base.s≤s⁻¹ (N.≤-trans lt room))
  ...     | short len fit r v w row = short len fit r w (v +ᵖ (w *ᵖ q))
      (lift-row a (pack b) q (pack rem) (pack r) v w div row)

stopped : ∀ cutoff a b → Short cutoff a b
stopped cutoff a (n , b) = until cutoff n a b N.≤-refl
