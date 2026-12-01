{-# OPTIONS --safe --without-K #-}
module HQC.Examples where

open import HQC.Byte
import HQC.ReedMuller as RM
import HQC.Radius as Radius
import HQC.Concatenated as C
import HQC.Sparse 4 as Five
open import Coding.Binary using (delta)
open import Data.Bool.Base using (false; true)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base as L using (List)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

wrap : ∀ i → Five.multiply (F.fromℕ 4 L.∷ L.[]) (delta (F.suc (F.suc F.zero))) i ≡ delta (F.suc F.zero) i
wrap F.zero = refl
wrap (F.suc F.zero) = refl
wrap (F.suc (F.suc F.zero)) = refl
wrap (F.suc (F.suc (F.suc F.zero))) = refl
wrap (F.suc (F.suc (F.suc (F.suc F.zero)))) = refl

reduce-X⁸ : number (xtime (byte 128)) ≡ 27
reduce-X⁸ = refl
field-product : number (byte 87 ⊗ byte 131) ≡ 193
field-product = refl

-- One wrong bit in the repeated nonconstant affine word 0011 0011 0011.
ramp : RM.Symbol 2
ramp = (true ∷ false ∷ []) , false
damaged : RM.Block 2 3
damaged = RM.fork
  (RM.fork (RM.leaf (false ∷ true ∷ false ∷ [])) (RM.leaf (false ∷ false ∷ false ∷ [])))
  (RM.fork (RM.leaf (true ∷ true ∷ true ∷ [])) (RM.leaf (true ∷ true ∷ true ∷ [])))
one-flip : RM.distance damaged ramp ≡ 1
one-flip = refl
recover-ramp : RM.decode damaged ≡ ramp
recover-ramp = refl
hqc1-gap : Radius.gap 7 3 ≡ 192
hqc1-gap = refl
hqc35-gap : Radius.gap 7 5 ≡ 320
hqc35-gap = refl

first-bit : F.toℕ (C.wireBit (false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ [])) ≡ 7
first-bit = refl

-- G = X + 1 forces the sum of all three coefficients to vanish.
import HQC.ReedSolomon as RS
import Data.Vec.Base as V
parity-example : V.map number (RS.encode (1𝔽 ∷ []) (byte 83 ∷ byte 202 ∷ [])) ≡ 153 ∷ 83 ∷ 202 ∷ []
parity-example = refl

-- Work in five ring coordinates, then retain four codeword coordinates.
import HQC.PKE as PKE
module Tiny = PKE.Core 4 (λ (i : Fin 4) → i F.↑ˡ 1)
open import Coding.Binary using (Word; _⊞_; _≐_)
private
  one X : Word 5
  one = delta F.zero
  X = delta (F.suc F.zero)
  X² : Word 4
  X² = delta (F.suc (F.suc F.zero))
  ct = Tiny.encryptWord X (Tiny.publicPart X one X) X² one X one

tiny-unmask : Tiny.unmask X ct ≐ (X² ⊞ delta F.zero)
tiny-unmask F.zero = refl
tiny-unmask (F.suc F.zero) = refl
tiny-unmask (F.suc (F.suc F.zero)) = refl
tiny-unmask (F.suc (F.suc (F.suc F.zero))) = refl
