{-# OPTIONS --safe --without-K #-}
-- Strictly better or earlier tied rivals force an RM decoding error.
module HQC.Model2TieWitness where

open import Data.Nat.Base using (_≤_; _<_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (true; false)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import HQC.ReedMuller as RM
import HQC.TieFairness as Tie

private
  false≢true : false ≡ true → ⊥
  false≢true ()

-- A strictly closer rival defeats the sent symbol under any nearest decoder.
strict-fails : ∀ {d r} (w : RM.Block d r) (sent rival : RM.Symbol d) →
  RM.distance w rival < RM.distance w sent → RM.decode w ≢ sent
strict-fails w sent rival strict decoded = N.<-irrefl refl
  (N.<-≤-trans strict (subst (λ x → RM.distance w x ≤ RM.distance w rival) decoded (RM.nearest w rival)))

-- A tied rival ordered before the sent symbol also defeats it under the
-- checked deterministic tie rule.
earlier-fails : ∀ {d r} (w : RM.Block d r) (sent rival : RM.Symbol d) →
  RM.before rival sent ≡ true → RM.distance w rival ≤ RM.distance w sent → RM.decode w ≢ sent
earlier-fails w sent rival earlier close decoded with RM.decode-least w rival tied
  where
  sent≤rival : RM.distance w sent ≤ RM.distance w rival
  sent≤rival = subst (λ x → RM.distance w x ≤ RM.distance w rival) decoded (RM.nearest w rival)
  tied : RM.distance w rival ≡ RM.distance w (RM.decode w)
  tied = trans (N.≤-antisym close sent≤rival) (cong (RM.distance w) (sym decoded))
... | inj₁ same = false≢true (trans (sym later-false) later-true)
  where
  rival-sent : rival ≡ sent
  rival-sent = trans same decoded
  later-false : RM.before sent rival ≡ false
  later-false = Tie.before-asym rival sent earlier
  later-true : RM.before sent rival ≡ true
  later-true = trans (sym (trans (cong (λ x → RM.before x sent) rival-sent)
    (cong (RM.before sent) (sym rival-sent)))) earlier
... | inj₂ later = false≢true (trans (sym (Tie.before-asym rival sent earlier))
  (trans (sym (cong (λ x → RM.before x rival) decoded)) later))
