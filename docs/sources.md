# Sources

## Specification and executable reference

The target is the HQC team’s **v5.1 specification, November 9, 2026**, and reference release **v5.1.0**. Section 3.5 describes the concatenated code, section 3.6 gives the public-key algorithms, section 4 lists the parameters, and section 6.1 analyzes decoding failure. The byte modulus is `0x11B`, the primitive element is `0x03`. The expanded PKE theorem starts after sampling. The seeded KEM theorem takes deterministic expansion and hashing functions as parameters. [Specification](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf) · [Official resources](https://pqc-hqc.org/resources.html) · [Tagged source](https://gitlab.com/pqc-hqc/hqc/-/tree/v5.1.0)

| Agda code | Reference examined | What was taken from it |
|---|---|---|
| [Byte](../src/HQC/Byte.agda), [ByteLaws](../src/HQC/ByteLaws.agda) and [Field](../src/HQC/Field.agda) | [gf.c](https://gitlab.com/pqc-hqc/hqc/-/blob/v5.1.0/src/ref/gf.c) and parameter headers | Field representation, reduction polynomial, multiplicative inverse. Agda uses eight Boolean coefficients and proves its own implementation. |
| [ReedSolomon](../src/HQC/ReedSolomon.agda) and [SyndromeDecoder](../src/HQC/SyndromeDecoder.agda) | [reed_solomon.c](https://gitlab.com/pqc-hqc/hqc/-/blob/v5.1.0/src/ref/reed_solomon.c) | Parity first, original message in the suffix, roots starting at α, syndrome order, capped locator, message-position search and error magnitudes. |
| [Parameters](../src/HQC/Parameters.agda) | [HQC-1](https://gitlab.com/pqc-hqc/hqc/-/blob/v5.1.0/src/ref/hqc-1/parameters.h), [HQC-3](https://gitlab.com/pqc-hqc/hqc/-/blob/v5.1.0/src/ref/hqc-3/parameters.h), [HQC-5](https://gitlab.com/pqc-hqc/hqc/-/blob/v5.1.0/src/ref/hqc-5/parameters.h) | Actual lengths, repetitions and generator coefficients. The leading coefficient one is implicit in the Agda long division. |
| [ReedMuller](../src/HQC/ReedMuller.agda) and [Concatenated](../src/HQC/Concatenated.agda) | [reed_muller.c](https://gitlab.com/pqc-hqc/hqc/-/blob/v5.1.0/src/ref/reed_muller.c) | Generator masks, duplicated blocks, bit reversal within each byte, peak sign and tie order. |
| [PKE](../src/HQC/PKE.agda) and [reference comparisons](../tests/reference.mjs) | [hqc.c](https://gitlab.com/pqc-hqc/hqc/-/blob/v5.1.0/src/ref/hqc.c), [reference traces](https://gitlab.com/pqc-hqc/hqc/-/tree/v5.1.0/kats/ref), [outer-code vectors](https://gitlab.com/pqc-hqc/hqc/-/tree/v5.1.0/kats/rs) | Order of products, truncation and unmasking. The comparison reads the upstream expected values. |

## Research

- Aguilar-Melchor, Blazy, Deneuville, Gaborit and Zémor, *Efficient Encryption from Random Quasi-Cyclic Codes*. The original framework supplies the public-key equations and the reduction to decoding residual noise. Its security reduction is external to this development. [Paper](https://arxiv.org/abs/1612.05572)
- Aragon, Gaborit and Zémor, *HQC-RMRS* (2020). This paper introduces the concatenation of Reed–Solomon and duplicated Reed–Muller codes for HQC and studies the residual error distribution. The present formalization follows the current parameter tables. [Paper](https://arxiv.org/abs/2005.10741)
- Reed and Solomon, *Polynomial Codes over Certain Finite Fields* (1960). This supplies the polynomial evaluation/interpolation perspective. The cyclic encoder here is characterized through interpolation of its parity coefficients at its generator roots. [Paper](https://doi.org/10.1137/0108018)
- Massey, *Shift-Register Synthesis and BCH Decoding* (1969). The link between a syndrome recurrence and an error-locator polynomial explains the state in `locator`. The loop is verified in [BMLocator](../src/HQC/BMLocator.agda). [Paper](https://doi.org/10.1109/TIT.1969.1054260)
- Muller and Reed independently developed the Boolean polynomial codes in 1954. MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, chapter 14, describes first-order Reed–Muller codes and Hadamard decoding. See the historical references and decoding discussion in the team specification. [Specification, §3.5.3 and bibliography](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf)

## Formal developments

| Development | Relevance and reuse |
|---|---|
| Quest 26, Agda | Now reached through agda-coding-theory, agda-finite-fourier and agda-polynomial-algebra. Binary words and XOR come from [Coding.Binary](https://github.com/verify-right/agda-coding-theory/blob/main/src/Coding/Binary.agda). [CommutingShifts](https://github.com/verify-right/agda-coding-theory/blob/main/src/Coding/CommutingShifts.agda) cancels the mixed product in PKE. [CyclicGroup](https://github.com/verify-right/agda-finite-fourier/blob/main/src/Fourier/CyclicGroup.agda) implements wraparound on positive lengths. [Butterfly](../src/HQC/Walsh.agda) supplies the integer two-point transform. [Newton](https://github.com/verify-right/agda-polynomial-algebra/blob/main/src/Polynomial/Newton.agda) supplies interpolation and uniqueness. |
| Agda standard library | Direct imports of `CommutativeRing`, Boolean ring laws, finite indices, vectors, decidable propositions, and integer arithmetic. The byte arithmetic instantiates this hierarchy. [Release v2.4.1](https://github.com/agda/agda-stdlib/releases/tag/v2.4.1) |
| ArkLib, Lean | Its Reed–Solomon code is an evaluation code on an injected finite domain. This clarifies why an equivalence proof is needed before using interpolation for HQC’s systematic layout. Our proof identifies those actual parity coefficients. [ReedSolomon](https://verified-zkevm.github.io/ArkLib/docs/ArkLib/Data/CodingTheory/ReedSolomon.html) |
| Cohen et al., Coq/Rocq | Verified-FEC connects finite-field mathematics, an erasure codec and a C verification. This is a precedent for an eventual separate C refinement proof. Erasure decoding assumes known missing positions. [Paper](https://www.cs.princeton.edu/~appel/papers/FECVerification.pdf) · [Formal source](https://github.com/verified-network-toolchain/Verified-FEC/tree/cav22) |
| Isabelle/HOL, Archive of Formal Proofs | *Finite Fields* develops field classification and Rabin’s irreducibility criterion. For HQC’s fixed byte representation we discharged the nonzero inverse law directly by finite computation. [Formal development](https://isa-afp.org/entries/Finite_Fields.html) |

The Lean, Rocq and Isabelle developments provided mathematical comparisons. All imported proofs in this package are Agda.

## Polynomial and decoder proofs

| Source | Use in this development |
|---|---|
| [Affeldt, Garrigue and Saikawa, A Library for Formalization of Linear Error-Correcting Codes](https://www.math.nagoya-u.ac.jp/~garrigue/papers/ecc-jar.pdf) · [Rocq GRS](https://github.com/affeldt-aist/infotheo/blob/master/ecc_classic/grs.v) · [Rocq RS](https://github.com/affeldt-aist/infotheo/blob/master/ecc_classic/reed_solomon.v) · [Formalization of Reed-Solomon codes and progress report on formalization of LDPC codes (2016)](https://www.math.nagoya-u.ac.jp/~garrigue/papers/rs_isita2016.pdf) | Formal generalized RS decoding via Euclid and key-equation uniqueness. The HQC implementation instead requires a correctness argument for its capped recurrence and its particular numerator convention. |
| [Bras-Amorós and O’Sullivan, The Symmetric Key Equation for Reed–Solomon Codes](https://www.mdpi.com/2073-8994/11/11/1357) | Compares Euclidean and Berlekamp–Massey approaches through the key equation. Our polynomial and formal-series lemmas capture shared algebra. |
| [Bitzer, Purtipli and Wachter-Zeh, Improved Codes and Decoders for HQC](https://eprint.iacr.org/2026/656) | Discusses alternatives to the specified decoder. The executable target remains the team's v5.1.0 algorithms. |
| [Justin Thaler, Proofs, Arguments, and Zero-Knowledge](https://people.cs.georgetown.edu/jthaler/ProofsArgsAndZK.html) | Polynomial identity testing and interpolation explain the shared algebraic background with the earlier sumcheck quests. |
| [MathComp polynomial division](https://math-comp.github.io/htmldoc/mathcomp.algebra.polydiv.html) · [Mathlib polynomial division](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Div.html) | Division, divisibility and equality of formal polynomials guided the coefficientwise Bézout interface. |
| [Agda standard library](https://agda.github.io/agda-stdlib/) · [agda-unimath ring theory](https://unimath.github.io/agda-unimath/ring-theory.html) | Standard-library ring laws support the executable byte representation. The new proofs import the earlier Newton interpolation implementation directly. |
| [Lean FLT](https://github.com/ImperialCollegeLondon/FLT) · [Lean RH reconstruction](https://github.com/leanprover-community/riemann-hypothesis) | Comparison projects for large formal mathematics. The required finite-field lemmas here use existing Agda infrastructure. |
