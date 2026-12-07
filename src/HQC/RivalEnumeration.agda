{-# OPTIONS --safe --without-K #-}
-- Constructive completeness of the listed affine rivals.
module HQC.RivalEnumeration where

open import Data.Bool.Base using (Bool; false; true)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base as L using (List; []; _∷_; map; length)
open import Data.Vec.Base as V using (Vec; []; _∷_; replicate; fromList; lookup)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as MP
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import HQC.ReedMuller as RM
open import HQC.ReedMullerWeights using (any)
open import HQC.ReedMullerFailure using (all-vectors; nonzero; competitors; symbol; Slope)
open import HQC.TieFairness using (0ˢ)

private
  false≢true : false ≡ true → ⊥
  false≢true ()

  all-complete : ∀ {d} (s : Vec Bool d) → s ∈ all-vectors d
  all-complete [] = here refl
  all-complete {suc d} (false ∷ s) = MP.∈-++⁺ˡ (MP.∈-map⁺ (false ∷_) (all-complete s))
  all-complete {suc d} (true ∷ s) = MP.∈-++⁺ʳ (map (false ∷_) (all-vectors d)) (MP.∈-map⁺ (true ∷_) (all-complete s))

  in-nonzero : ∀ {d} (s : Vec Bool d) (ss : List (Vec Bool d)) → s ∈ ss → any s ≡ true →
    Σ (Σ (Vec Bool d) (λ x → any x ≡ true)) (λ q → (q ∈ nonzero ss) × (Data.Product.Base.proj₁ q ≡ s))
  in-nonzero s (x ∷ xs) (here refl) good with any s in test
  ... | true = (s , test) , here refl , refl
  ... | false = ⊥-elim (false≢true good)
  in-nonzero s (x ∷ xs) (there member) good with any x in test
  ... | false = in-nonzero s xs member good
  ... | true with in-nonzero s xs member good
  ...   | q , member′ , eq = q , there member′ , eq

  indexed : ∀ {A : Set} {x : A} (xs : List A) → x ∈ xs → Σ (Fin (length xs)) (λ i → lookup (fromList xs) i ≡ x)
  indexed (x ∷ xs) (here refl) = F.zero , refl
  indexed (y ∷ xs) (there p) with indexed xs p
  ... | i , eq = F.suc i , eq

  zeros : ∀ {d} (s : Vec Bool d) → any s ≡ false → s ≡ replicate d false
  zeros [] good = refl
  zeros (false ∷ s) good = cong (false ∷_) (zeros s good)
  zeros (true ∷ s) ()

ones : RM.Symbol 7
ones = replicate 7 false , true

private
  indexed-pair : ∀ (q : Slope) → q ∈ nonzero (all-vectors 7) → ∀ bit →
    Σ (Fin (length competitors)) (λ i → lookup (fromList competitors) i ≡ (q , bit))
  indexed-pair q member false = indexed competitors (MP.∈-cartesianProduct⁺ {xs = nonzero (all-vectors 7)} {ys = false ∷ true ∷ []} member (here refl))
  indexed-pair q member true = indexed competitors (MP.∈-cartesianProduct⁺ {xs = nonzero (all-vectors 7)} {ys = false ∷ true ∷ []} member (there (here refl)))

  balanced : ∀ s bit → any s ≡ true → Σ (Fin (length competitors)) (λ i → symbol (lookup (fromList competitors) i) ≡ (s , bit))
  balanced s bit test with in-nonzero s (all-vectors 7) (all-complete s) test
  ... | q , member , eq with indexed-pair q member bit
  ...   | i , found = i , trans (cong symbol found) (cong (_, bit) eq)

  constant : ∀ s bit → any s ≡ false → (s , bit) ≢ 0ˢ → (s , bit) ≡ ones
  constant s false test nz = ⊥-elim (nz (cong (_, false) (zeros s test)))
  constant s true test nz = cong (_, true) (zeros s test)

-- A nonzero affine symbol is either constant one or occurs in the
-- existing list of 254 nonconstant rivals.
complete : ∀ s → s ≢ 0ˢ → (s ≡ ones) ⊎ Σ (Fin (length competitors)) (λ i → symbol (lookup (fromList competitors) i) ≡ s)
complete (s , bit) nz with any s in test
... | false = inj₁ (constant s bit test nz)
... | true = inj₂ (balanced s bit test)
