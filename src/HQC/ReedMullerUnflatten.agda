{-# OPTIONS --safe --without-K #-}
-- Reconstruct an RM block from its coordinate vector.
module HQC.ReedMullerUnflatten where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; lookup; tabulate; take; drop; _++_)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)
import HQC.ReedMuller as RM
import HQC.ReedMullerVectors as V
open import Probability.FixedWeight using (Vector)

unflatten : ∀ {d r} → Vec Bool (V.len d r) → RM.Block d r
unflatten {zero} xs = RM.leaf xs
unflatten {suc d} {r} xs = RM.fork (unflatten (take (V.len d r) xs)) (unflatten (drop (V.len d r) xs))

flatten-unflatten : ∀ {d r} (xs : Vec Bool (V.len d r)) → V.flatten (unflatten {d} xs) ≡ xs
flatten-unflatten {zero} xs = refl
flatten-unflatten {suc d} {r} xs = trans
  (cong₂ _++_ (flatten-unflatten {d} (take (V.len d r) xs)) (flatten-unflatten {d} (drop (V.len d r) xs)))
  (VP.take++drop≡id (V.len d r) xs)

block : ∀ {d r} → Vector (V.len d r) → RM.Block d r
block e = unflatten (tabulate e)

flat : ∀ {d r} (e : Vector (V.len d r)) i → lookup (V.flatten (block {d} e)) i ≡ e i
flat {d} e i = trans (cong (λ xs → lookup xs i) (flatten-unflatten {d} (tabulate e))) (VP.lookup∘tabulate e i)
