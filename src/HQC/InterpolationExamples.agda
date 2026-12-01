{-# OPTIONS --safe --without-K #-}
module HQC.InterpolationExamples where

open import HQC.Parameters
import HQC.ReedSolomon as RS
open import Relation.Nullary.Decidable using (from-yes)

module Level1 where
  open HQC1
  distinct : RS.Distinct Outer.roots
  distinct = from-yes (RS.distinct? Outer.roots)
  parity-by-interpolation = RS.parity-interpolation {k = 16} generator Outer.roots (RS.units Outer.roots distinct) roots

module Level3 where
  open HQC3
  distinct : RS.Distinct Outer.roots
  distinct = from-yes (RS.distinct? Outer.roots)
  parity-by-interpolation = RS.parity-interpolation {k = 24} generator Outer.roots (RS.units Outer.roots distinct) roots

module Level5 where
  open HQC5
  distinct : RS.Distinct Outer.roots
  distinct = from-yes (RS.distinct? Outer.roots)
  parity-by-interpolation = RS.parity-interpolation {k = 32} generator Outer.roots (RS.units Outer.roots distinct) roots
