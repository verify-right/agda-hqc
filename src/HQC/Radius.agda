{-# OPTIONS --safe --cubical-compatible #-}
module HQC.Radius where

open import HQC.ReedMuller
open import Data.Bool.Base using (Bool; false; true; not)
import Data.Bool.Properties as B
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat.Properties as N
import Algebra.Properties.CommutativeSemigroup N.+-commutativeSemigroup as Add
open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Properties as V
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

size : ℕ → ℕ → ℕ
size zero r = r
size (suc d) r = size d r + size d r

gap : ℕ → ℕ → ℕ
gap zero r = r
gap (suc d) r = size d r

private
  width≤two-gaps : ∀ d r → size d r ≤ gap d r + gap d r
  width≤two-gaps zero r = N.m≤m+n r r
  width≤two-gaps (suc d) r = N.≤-refl

  counts : ∀ {r} (xs : Vec Bool r) b → errors xs b + errors xs (not b) ≡ r
  counts [] b = refl
  counts (false ∷ xs) false = trans (N.+-suc _ _) (cong suc (counts xs false))
  counts (true  ∷ xs) true  = trans (N.+-suc _ _) (cong suc (counts xs true))
  counts (false ∷ xs) true  = cong suc (counts xs true)
  counts (true  ∷ xs) false = cong suc (counts xs false)

  phase-not : ∀ h b → phase h (not b) ≡ not (phase h b)
  phase-not false b = refl
  phase-not true  b = refl

complements : ∀ {d r} (w : Block d r) s c →
  distance w (s , c) + distance w (s , not c) ≡ size d r
complements (leaf xs) [] c = counts xs c
complements (fork l r) (h ∷ s) c rewrite phase-not h c =
  trans (Add.medial (distance l (s , c)) (distance r (s , phase h c))
                    (distance l (s , not c)) (distance r (s , not (phase h c)))) (cong₂ _+_ (complements l s c) (complements r s (phase h c)))

private
  opposite : ∀ {b c} → b ≢ c → c ≡ not b
  opposite {false} {false} neq = ⊥-elim (neq refl)
  opposite {true}  {true}  neq = ⊥-elim (neq refl)
  opposite {false} {true}  neq = refl
  opposite {true}  {false} neq = refl

  half : ∀ h j b c → (h , b) ≢ (j , c) →
         (c ≡ not b) ⊎ (phase j c ≡ not (phase h b))
  half h j b c neq with b B.≟ c
  ... | no diff = inj₁ (opposite diff)
  ... | yes refl with h B.≟ j
  ...   | yes refl = ⊥-elim (neq refl)
  ...   | no diff rewrite opposite diff with h | b
  ...     | false | false = inj₂ refl
  ...     | false | true  = inj₂ refl
  ...     | true  | false = inj₂ refl
  ...     | true  | true  = inj₂ refl

-- Two distinct candidates cannot both explain the same received block closely.
-- This triangle-form bound also covers the one-coordinate repetition code.
separation : ∀ {d r} (w : Block d r) a b → a ≢ b →
             gap d r ≤ distance w a + distance w b
separation (leaf xs) ([] , c) ([] , e) neq
  rewrite opposite (λ p → neq (cong ([] ,_) p)) | counts xs c = N.≤-refl
separation {suc d} {copies} (fork l r) (h ∷ s , b) (j ∷ t , c) neq
  rewrite Add.medial (distance l (s , b)) (distance r (s , phase h b))
                     (distance l (t , c)) (distance r (t , phase j c))
  with V.≡-dec B._≟_ s t
... | no diff = N.≤-trans (width≤two-gaps d copies) (N.+-mono-≤
      (separation l (s , b) (t , c) (λ p → diff (cong proj₁ p)))
      (separation r (s , phase h b) (t , phase j c) (λ p → diff (cong proj₁ p))))
... | yes refl with half h j b c (λ { refl → neq refl })
...   | inj₁ eq rewrite eq | complements l s b = N.m≤m+n _ _
...   | inj₂ eq rewrite eq | complements r s (phase h b) = N.m≤n+m _ _

private
  _≟ₛ_ : ∀ {d} (a b : Symbol d) → Relation.Nullary.Decidable.Dec (a ≡ b)
  (s , c) ≟ₛ (t , b) with V.≡-dec B._≟_ s t | c B.≟ b
  ... | yes refl | yes refl = yes refl
  ... | no ns    | _        = no (λ p → ns (cong proj₁ p))
  ... | yes refl | no nb    = no (λ p → nb (cong Data.Product.Base.proj₂ p))

unique-nearest : ∀ {d r} (w : Block d r) m →
  (∀ a → a ≢ m → distance w m < distance w a) → decode w ≡ m
unique-nearest w m strict with decode w ≟ₛ m
... | yes eq = eq
... | no neq = ⊥-elim (N.<⇒≱ (strict (decode w) neq) (nearest w m))

correct : ∀ {d r} (w : Block d r) m →
          distance w m + distance w m < gap d r → decode w ≡ m
correct w m small with decode w ≟ₛ m
... | yes eq = eq
... | no neq = ⊥-elim (N.<⇒≱ small (N.≤-trans (separation w (decode w) m neq)
                       (N.+-mono-≤ (nearest w m) N.≤-refl)))
