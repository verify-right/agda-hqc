{-# OPTIONS --safe --without-K #-}
-- A failed nearest-codeword decision gives a nonzero difference rival.
module HQC.UnsafeRival where

open import Data.Nat.Base using (ℕ; suc; _^_; _≤_; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; not)
import Data.Bool.Properties as BP
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable using (yes; no; does; dec-true)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst₂)
import HQC.ReedMuller as RM
import HQC.MaximumLikelihood as ML
open import HQC.TieFairness using (_⊞_; _⊕ˢ_; 0ˢ; ⊕-self; ⊕-cancel; ⊕-zeroˡ; shift; tally; tally-cong; tally-true)

private
  truth : ∀ {b : Bool} → T b → b ≡ true
  truth {true} _ = refl

  false≢true : false ≡ true → ⊥
  false≢true ()

-- If not every message decodes correctly, find a message witnessing it.
not-all-witness : ∀ {d} (f : RM.Symbol d → Bool) →
  not (tally f ≡ᵇ 2 ^ suc d) ≡ true → Σ (RM.Symbol d) (λ x → f x ≡ false)
not-all-witness {d} f unsafe with FP.any? (λ i → f (ML.symbols d i) BP.≟ false)
... | yes (i , hit) = ML.symbols d i , hit
... | no none = ⊥-elim (false≢true (trans (sym (cong not all-count)) unsafe))
  where
  all-true : ∀ x → f x ≡ true
  all-true x with f x in test
  ... | true = refl
  ... | false with ML.complete d x
  ...   | i , eq = ⊥-elim (none (i , trans (cong f eq) test))
  all-count : (tally f ≡ᵇ 2 ^ suc d) ≡ true
  all-count = truth (N.≡⇒≡ᵇ _ _ (trans (tally-cong all-true) (tally-true d)))

module Block {d r : ℕ} (e : RM.Block d r) where
  correct : RM.Symbol d → Bool
  correct x = does (RM.decode (e ⊞ RM.encode r x) ML.≟ x)

  unsafe : Bool
  unsafe = not (tally correct ≡ᵇ 2 ^ suc d)

  -- A nonzero difference rival is at least as close to the zero word.
  rival : unsafe ≡ true → Σ (RM.Symbol d) (λ c → (c ≢ 0ˢ) × (RM.distance e c ≤ RM.distance e 0ˢ))
  rival unsafe-proof with not-all-witness correct unsafe-proof
  ... | sent , wrong = rival′ , nonzero , near
    where
    received = e ⊞ RM.encode r sent
    decoded = RM.decode received
    rival′ = decoded ⊕ˢ sent
    diff : decoded ≢ sent
    diff eq = false≢true (trans (sym wrong) (dec-true (decoded ML.≟ sent) eq))
    nonzero : rival′ ≢ 0ˢ
    nonzero eq = diff (trans (sym (⊕-cancel decoded sent)) (trans (cong (_⊕ˢ sent) eq) (⊕-zeroˡ sent)))
    near : RM.distance e rival′ ≤ RM.distance e 0ˢ
    near = subst₂ _≤_ (shift e sent decoded) (trans (shift e sent sent) (cong (RM.distance e) (⊕-self sent)))
      (RM.nearest received sent)
