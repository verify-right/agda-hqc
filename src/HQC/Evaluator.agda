{-# OPTIONS --safe --without-K #-}
module HQC.Evaluator where

open import HQC.Byte
open import HQC.Moments using (moment; _^_)
import HQC.ReedSolomon as RS
open import HQC.Forney using (factor; term; locator; numerator)
open import HQC.TruncatedSeries
open import HQC.SyndromeDecoder using (numerators)
open import HQC.PolynomialAction using (Stream; at)
private module R = RS.L
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as Mul
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as N
open import Data.Vec.Base as V using (Vec; []; _∷_; _∷ʳ_; lookup; map; tabulate)
import Data.Vec.Properties as VP
open import Data.Fin.Base as F using (Fin)
import Data.List.Base as List
open import Relation.Binary.PropositionalEquality using (_≡_; _≗_; refl; cong; cong₂; trans; sym)

checks : ∀ {s} → Vec Byte s → Vec Byte s → Stream
checks xs es j = moment xs es (suc j)

input : ∀ {s} → Vec Byte s → Vec Byte s → Stream
input xs es = unit ⊎ˢ delay (checks xs es)

private
  by-term : ∀ {n} b (p : Vec Byte n) h → conv (term b p) h ≗ scaleS b (delay (conv p h))
  by-term b p h zero rewrite R.zeroˡ (h 0) | R.zeroʳ b = refl
  by-term b p h (suc j) = trans (cong (_⊕ conv (map (b ⊗_) p) h j) (R.zeroˡ (h (suc j))))
    (trans (R.+-identityˡ _) (by-scale b p h j))

  filter : Byte → Stream → Stream
  filter b h = h ⊎ˢ scaleS b (delay h)

  by-factor : ∀ {n} b (p : Vec Byte n) h → conv (factor b p) h ≗ filter b (conv p h)
  by-factor b p h j = trans (by-sum (p ∷ʳ 0𝔽) (term b p) h j) (cong₂ _⊕_ (by-pad p h j) (by-term b p h j))

  on-factor : ∀ {n} b (p : Vec Byte n) h → conv p (filter b h) ≗ filter b (conv p h)
  on-factor b p h j = trans (on-sum p h (scaleS b (delay h)) j) (cong (conv p h j ⊕_)
    (trans (on-scale p b (delay h) j) (cong (b ⊗_) (on-delay p h j))))

  column : Byte → Byte → Stream
  column b e zero = 0𝔽
  column b e (suc j) = e ⊗ (b ^ suc j)

  split : ∀ {n} b e (xs es : Vec Byte n) → input (b ∷ xs) (e ∷ es) ≗ (input xs es ⊎ˢ column b e)
  split b e xs es zero = refl
  split b e xs es (suc j) rewrite R.+-identityˡ ((e ⊗ (b ^ suc j)) ⊕ checks xs es j)
    | R.+-identityˡ (checks xs es j) = R.+-comm (e ⊗ (b ^ suc j)) (checks xs es j)

  cancel-column : ∀ b e → filter b (column b e) ≗ scaleS (e ⊗ b) (delay unit)
  cancel-column b e zero rewrite R.zeroʳ b | R.zeroʳ (e ⊗ b) = refl
  cancel-column b e (suc zero) rewrite R.*-identityʳ b | R.zeroʳ b | R.+-identityʳ (e ⊗ b) | R.*-identityʳ (e ⊗ b) = refl
  cancel-column b e (suc (suc j)) rewrite Mul.x∙yz≈y∙xz b e (b ^ suc j) | R.-‿inverseʳ (e ⊗ (b ^ suc (suc j)))
    | R.zeroʳ (e ⊗ b) = refl

  extra : ∀ {n} b e (p : Vec Byte n) → conv (factor b p) (column b e) ≗ conv (term (e ⊗ b) p) unit
  extra b e p j = trans (by-factor b p (column b e) j)
    (trans (sym (on-factor b p (column b e) j))
    (trans (conv-cong p (cancel-column b e) j)
    (trans (on-scale p (e ⊗ b) (delay unit) j)
    (trans (cong ((e ⊗ b) ⊗_) (on-delay p unit j)) (sym (by-term (e ⊗ b) p unit j))))))

-- Equality of formal series at every coefficient. The term of index j
-- only reads the first j syndromes.
key-equation : ∀ {n} (xs es : Vec Byte n) → conv (locator xs) (input xs es) ≗ conv (numerator xs es) unit
key-equation [] [] zero = refl
key-equation [] [] (suc j) = refl
key-equation (b ∷ xs) (e ∷ es) j = trans (conv-cong (factor b l) (split b e xs es) j)
  (trans (on-sum (factor b l) (input xs es) (column b e) j)
  (trans (cong₂ _⊕_ main (extra b e l j)) (sym (by-sum (factor b z) (term (e ⊗ b) l) unit j))))
  where
  l = locator xs
  z = numerator xs es
  ih = key-equation xs es
  main = trans (by-factor b l (input xs es) j) (trans (cong₂ _⊕_ (ih j) (cong (b ⊗_) (delay-cong ih j)))
    (sym (by-factor b z unit j)))

private
  coeff : ∀ {n} (p : Vec Byte n) (i : Fin n) → at p (F.toℕ i) ≡ lookup p i
  coeff (a ∷ p) F.zero = refl
  coeff (a ∷ p) (F.suc i) = coeff p i

  clock : ∀ {n} (i : Fin n) j → advance i j ≡ F.toℕ i + j
  clock F.zero j = refl
  clock (F.suc i) j = trans (clock i (suc j)) (N.+-suc (F.toℕ i) j)

  -- Coefficients above the stored degree are implicitly zero.
  uncons : ∀ {n} → Vec Byte n → V.Vec Byte (Data.Nat.Base.pred n)
  uncons [] = []
  uncons (a ∷ p) = p

  expansion : ∀ {n} (p : Vec Byte n) h j →
    conv p h j ≡ (at p 0 ⊗ h j) ⊕ delay (conv (uncons p) h) j
  expansion [] h zero rewrite R.zeroˡ (h 0) = refl
  expansion [] h (suc j) rewrite R.zeroˡ (h (suc j)) = refl
  expansion (a ∷ p) h j = refl

  at-tail : ∀ {n} (p : Vec Byte n) j → at (uncons p) j ≡ at p (suc j)
  at-tail [] j = refl
  at-tail (a ∷ p) j = refl

  respects : ∀ {m n} (p : Vec Byte m) (q : Vec Byte n) → at p ≗ at q → ∀ h j → conv p h j ≡ conv q h j
  respects p q eq h zero = trans (expansion p h zero) (trans (cong (λ a → (a ⊗ h zero) ⊕ 0𝔽) (eq 0)) (sym (expansion q h zero)))
  respects p q eq h (suc j) = trans (expansion p h (suc j)) (trans (cong₂ _⊕_ (cong (_⊗ h (suc j)) (eq 0))
    (respects (uncons p) (uncons q) (λ k → trans (at-tail p k) (trans (eq (suc k)) (sym (at-tail q k)))) h j))
    (sym (expansion q h (suc j))))

-- This is the coefficient-building routine called by the unchanged decoder.
-- Its input locator may have trailing zero coefficients up to the capacity.
numerators-correct : ∀ {s t} (xs es : Vec Byte s) (cs : Vec Byte t) →
  at (1𝔽 ∷ cs) ≗ at (locator xs) → ∀ extra →
  numerators cs (sample (checks xs es) 0 (t + extra)) List.[] ≡ tabulate (λ i → at (numerator xs es) (suc (F.toℕ i)))
numerators-correct {t = t} xs es cs agree extra = emit cs cs target y 0 extra row
  where
  y = checks xs es
  sig = 1𝔽 ∷ cs
  z = numerator xs es
  target = tabulate {n = t} (λ i → at z (suc (F.toℕ i)))
  entry : ∀ j → at z (suc j) ≡ at cs j ⊕ conv sig y j
  entry j = trans (sym (by-unit z (suc j))) (trans (sym (key-equation xs es (suc j)))
    (trans (sym (respects sig (locator xs) agree (input xs es) (suc j))) (trans (on-sum sig unit (delay y) (suc j))
      (cong₂ _⊕_ (by-unit sig (suc j)) (on-delay sig y (suc j))))))
  row : ∀ i → lookup target i ≡ lookup cs i ⊕ conv sig y (advance i 0)
  row i = trans (VP.lookup∘tabulate (λ h → at z (suc (F.toℕ h))) i)
    (trans (entry (F.toℕ i)) (cong₂ _⊕_ (coeff cs i) (cong (conv sig y) (sym (trans (clock i 0) (N.+-identityʳ (F.toℕ i)))))))
