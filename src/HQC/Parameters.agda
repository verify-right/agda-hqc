{-# OPTIONS --safe --without-K #-}
module HQC.Parameters where

open import HQC.Byte
import HQC.ReedSolomon as RS
import HQC.SyndromeDecoder as S
import HQC.Concatenated as C
open import Data.Vec.Base using (Vec; []; _∷_; _∷ʳ_; map; lookup)
open import Data.Fin.Base using (_↑ˡ_)
import Data.Fin.Properties as F
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- Appendix parameters and src/ref/hqc-{1,3,5}/parameters.h, v5.1.0.
-- The leading monic coefficient lives in the type of the RS algorithm.

module HQC1 where
  generator : Vec Byte 30
  generator = map byte (
    74 ∷ 81 ∷ 224 ∷ 114 ∷ 221 ∷ 115 ∷ 110 ∷ 88 ∷ 91 ∷ 151 ∷ 139 ∷ 151 ∷
    84 ∷ 184 ∷ 21 ∷ 242 ∷ 97 ∷ 199 ∷ 87 ∷ 113 ∷ 104 ∷ 184 ∷ 197 ∷ 111 ∷
    89 ∷ 81 ∷ 156 ∷ 71 ∷ 128 ∷ 217 ∷
    [])
  module Outer = S.Code 15 16
  roots : ∀ i → RS.eval (generator ∷ʳ 1𝔽) (lookup Outer.roots i) ≡ 0𝔽
  roots = from-yes (F.all? (λ i → RS.eval (generator ∷ʳ 1𝔽) (lookup Outer.roots i) ≟ 0𝔽))
  module Code = C.Code 15 16 3 generator roots
  module PKE = Code.Ring 17668 (_↑ˡ 5)

module HQC3 where
  generator : Vec Byte 32
  generator = map byte (
    56 ∷ 180 ∷ 145 ∷ 30 ∷ 131 ∷ 105 ∷ 28 ∷ 60 ∷ 107 ∷ 33 ∷ 206 ∷ 184 ∷
    155 ∷ 249 ∷ 153 ∷ 231 ∷ 112 ∷ 11 ∷ 231 ∷ 1 ∷ 144 ∷ 201 ∷ 71 ∷ 62 ∷
    8 ∷ 150 ∷ 142 ∷ 246 ∷ 33 ∷ 214 ∷ 26 ∷ 150 ∷
    [])
  module Outer = S.Code 16 24
  roots : ∀ i → RS.eval (generator ∷ʳ 1𝔽) (lookup Outer.roots i) ≡ 0𝔽
  roots = from-yes (F.all? (λ i → RS.eval (generator ∷ʳ 1𝔽) (lookup Outer.roots i) ≟ 0𝔽))
  module Code = C.Code 16 24 5 generator roots
  module PKE = Code.Ring 35850 (_↑ˡ 11)

module HQC5 where
  generator : Vec Byte 58
  generator = map byte (
    35 ∷ 203 ∷ 35 ∷ 52 ∷ 165 ∷ 121 ∷ 125 ∷ 73 ∷ 136 ∷ 42 ∷ 235 ∷ 82 ∷
    232 ∷ 122 ∷ 67 ∷ 98 ∷ 51 ∷ 188 ∷ 230 ∷ 82 ∷ 164 ∷ 117 ∷ 103 ∷ 184 ∷
    209 ∷ 218 ∷ 244 ∷ 181 ∷ 122 ∷ 10 ∷ 25 ∷ 138 ∷ 216 ∷ 182 ∷ 225 ∷ 145 ∷
    100 ∷ 244 ∷ 5 ∷ 142 ∷ 213 ∷ 238 ∷ 15 ∷ 150 ∷ 59 ∷ 28 ∷ 244 ∷ 222 ∷
    252 ∷ 85 ∷ 125 ∷ 59 ∷ 52 ∷ 215 ∷ 180 ∷ 34 ∷ 173 ∷ 208 ∷
    [])
  module Outer = S.Code 29 32
  roots : ∀ i → RS.eval (generator ∷ʳ 1𝔽) (lookup Outer.roots i) ≡ 0𝔽
  roots = from-yes (F.all? (λ i → RS.eval (generator ∷ʳ 1𝔽) (lookup Outer.roots i) ≟ 0𝔽))
  module Code = C.Code 29 32 5 generator roots
  module PKE = Code.Ring 57636 (_↑ˡ 37)
