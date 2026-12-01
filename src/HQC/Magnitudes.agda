{-# OPTIONS --safe --without-K #-}
module HQC.Magnitudes where

open import HQC.Byte
open import HQC.Field using (ring; Distinct; inverse-law)
import HQC.ReedSolomon as RS
open RS using (_⊞_)
open import HQC.SyndromeDecoder using (powers)
open import HQC.Moments using (moment; _^_; moment-zero)
open import HQC.SyndromeColumns using (pulse; pulse-moment)
open import HQC.SymbolDistance using (moment-horner; root-at; one-power)
open import HQC.KeyEquation using (apply; apply-moment; weigh)
import Polynomial.Newton ring as Newton
private module R = RS.L
open import Data.Nat.Base using (ℕ; suc; zero; _+_; _≤_; _<_)
import Data.Nat.Properties as N
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; replicate; map; tabulate)
import Data.Vec.Properties as VP
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; cong; cong₂; sym)

-- Pair a polynomial's coefficients with the observed, finite syndrome window.
pair : ∀ {s} → Vec Byte s → (Fin s → Byte) → Byte
pair [] y = 0𝔽
pair (a ∷ q) y = (a ⊗ y F.zero) ⊕ pair q (λ i → y (F.suc i))

private
  window : ∀ {l} (q : Vec Byte l) y s j → (∀ i → y i ≡ s (F.toℕ i + j)) → pair q y ≡ apply q s j
  window [] y s j h = refl
  window (a ∷ q) y s j h = cong₂ _⊕_ (cong (a ⊗_) (h F.zero))
    (window q (λ i → y (F.suc i)) s (suc j) (λ i → trans (h (F.suc i)) (cong s (sym (N.+-suc (F.toℕ i) j)))))

  erase : ∀ {n} f (xs as : Vec Byte n) → (∀ i → f (lookup xs i) ≡ 0𝔽) → weigh f xs as ≡ replicate n 0𝔽
  erase f [] [] vanish = refl
  erase f (x ∷ xs) (a ∷ as) vanish = cong₂ _∷_ (trans (cong (a ⊗_) (vanish F.zero)) (R.zeroʳ a))
    (erase f xs as (λ i → vanish (F.suc i)))

  select : ∀ {n} f (xs as : Vec Byte n) i → (∀ j → f (lookup xs j) ≡ lookup (pulse i 1𝔽) j) →
    weigh f xs as ≡ pulse i (lookup as i)
  select f (x ∷ xs) (a ∷ as) F.zero values = cong₂ _∷_ (trans (cong (a ⊗_) (values F.zero)) (R.*-identityʳ a))
    (erase f xs as (λ j → trans (values (F.suc j)) (VP.lookup-replicate j 0𝔽)))
  select f (x ∷ xs) (a ∷ as) (F.suc i) values = cong₂ _∷_
    (trans (cong (a ⊗_) (values F.zero)) (R.zeroʳ a)) (select f xs as i (λ j → values (F.suc j)))

-- Lagrange cardinal polynomial, built by the existing Newton interpolator.
cardinal : ∀ {s} (xs : Vec Byte s) → Newton.Units xs → Fin s → Vec Byte s
cardinal xs units i = Newton.interpolate xs units (lookup (pulse i 1𝔽))

recover : ∀ {s} (xs : Vec Byte s) → Newton.Units xs → (Fin s → Byte) → Fin s → Byte
recover xs units y i = pair (cardinal xs units i) y ⊗ inverse (lookup xs i)

recover-magnitude : ∀ {s} (xs as : Vec Byte s) (units : Newton.Units xs) y →
  (∀ j → y j ≡ moment xs as (suc (F.toℕ j))) → ∀ i → lookup xs i ≢ 0𝔽 → recover xs units y i ≡ lookup as i
recover-magnitude xs as units y obs i nz = trans (cong (_⊗ inverse β) isolated)
  (trans (R.*-assoc a β (inverse β)) (trans (cong (a ⊗_) (inverse-law β nz)) (R.*-identityʳ a)))
  where
  a = lookup as i
  β = lookup xs i
  q = cardinal xs units i
  isolated : pair q y ≡ a ⊗ β
  isolated = trans (window q y (moment xs as) 1 (λ j → trans (obs j)
    (cong (moment xs as) (sym (trans (N.+-suc (F.toℕ j) 0) (cong suc (N.+-identityʳ (F.toℕ j))))))))
    (trans (apply-moment q xs as 1)
    (trans (cong (λ v → moment xs v 1) (select (RS.eval q) xs as i (Newton.at-nodes xs units (lookup (pulse i 1𝔽)))))
    (trans (pulse-moment xs i a 1) (cong (a ⊗_) (R.*-identityʳ β)))))

scatter : ∀ {n s} → Vec (Fin n) s → Vec Byte s → Vec Byte n
scatter {n} [] [] = replicate n 0𝔽
scatter (i ∷ is) (a ∷ as) = pulse i a ⊞ scatter is as

private
  eval-zero : ∀ n x → RS.eval (replicate n 0𝔽) x ≡ 0𝔽
  eval-zero zero x = refl
  eval-zero (suc n) x rewrite eval-zero n x | R.zeroʳ x = refl

  column : ∀ {n} (i : Fin n) a j → RS.eval (pulse i a) (α ^ j) ≡ a ⊗ (lookup (powers n 1𝔽) i ^ j)
  column {n} i a j = trans (sym (R.*-identityˡ v)) (trans (cong (_⊗ v) (sym (one-power j)))
    (trans (sym (moment-horner (pulse i a) 1𝔽 j)) (pulse-moment (powers n 1𝔽) i a j)))
    where v = RS.eval (pulse i a) (α ^ j)

  scatter-eval : ∀ {n s} (is : Vec (Fin n) s) (as : Vec Byte s) j →
    RS.eval (scatter is as) (α ^ j) ≡ moment (map (lookup (powers n 1𝔽)) is) as j
  scatter-eval {n} [] [] j = eval-zero n (α ^ j)
  scatter-eval (i ∷ is) (a ∷ as) j = trans (RS.eval-add (pulse i a) (scatter is as) (α ^ j))
    (cong₂ _⊕_ (column i a j) (scatter-eval is as j))

  undo : ∀ {n} (c e : Vec Byte n) → (c ⊞ e) ⊞ e ≡ c
  undo [] [] = refl
  undo (a ∷ c) (b ∷ e) = cong₂ _∷_ (trans (R.+-assoc a b b)
    (trans (cong (a ⊕_) (R.-‿inverseʳ b)) (R.+-identityʳ a))) (undo c e)

-- A known erasure consumes one check. Positions may appear in any order.
module Erasures {p k s : ℕ} (is : Vec (Fin (p + k)) s) (budget : s ≤ p) where
  xs = map (lookup (powers (p + k) 1𝔽)) is
  module At (units : Newton.Units xs) where
    observe : Vec Byte (p + k) → Fin s → Byte
    observe w j = RS.eval w (lookup (powers p α) (F.fromℕ< (N.≤-trans (FP.toℕ<n j) budget)))

    decode : Vec Byte (p + k) → Vec Byte k
    decode w = RS.drop p (w ⊞ scatter is (tabulate (recover xs units (observe w))))

    correct : ∀ g → (∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup (powers p α) j) ≡ 0𝔽) →
      (∀ i → lookup xs i ≢ 0𝔽) → ∀ m as → decode (RS.encode g m ⊞ scatter is as) ≡ m
    correct g root nz m as = trans (cong (λ v → RS.drop p (w ⊞ scatter is v)) amplitudes)
      (trans (cong (RS.drop p) (undo c e)) (RS.systematic g m))
      where
      c = RS.encode g m
      e = scatter is as
      w = c ⊞ e
      obs : ∀ j → observe w j ≡ moment xs as (suc (F.toℕ j))
      obs j = trans (RS.eval-add c e x) (trans (cong₂ _⊕_ (RS.code-root g m x (root (F.fromℕ< lt)))
        (trans (cong (RS.eval e) (root-at (F.toℕ j) lt)) (scatter-eval is as (suc (F.toℕ j)))))
        (R.+-identityˡ _))
        where
        lt = N.≤-trans (FP.toℕ<n j) budget
        x = lookup (powers p α) (F.fromℕ< lt)
      amplitudes = trans (VP.tabulate-cong {f = recover xs units (observe w)} {g = lookup as}
        (λ i → recover-magnitude xs as units (observe w) obs i (nz i))) (VP.tabulate∘lookup as)
