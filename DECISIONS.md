# Decision log

**Fixed field representation.** All coding results are proved for GF(2⁸) as HQC represents it (bytes, modulus `0x11B`, primitive element `0x03`), so the executable decoder is the object of the proofs. Many proofs use only the commutative-ring laws, field inverses, decidable equality and characteristic two. Generalizing the Reed–Solomon development to any field of characteristic two with decidable equality, and moving it to agda-coding-theory, is open.

**Propositional equality on bytes.** `ring` uses `_≡_`, so proofs rewrite with ring laws. Polynomial modules from agda-polynomial-algebra are instantiated at this ring.

**Byte polynomials alongside agda-polynomial-algebra.** Division, Euclid, truncated series and actions on sequences (`HQC.PolynomialDivision`, `HQC.PolynomialEuclid`, `HQC.TruncatedSeries`, `HQC.PolynomialAction`) are stated for byte coefficients and propositional equality. Their general versions belong in agda-polynomial-algebra once it has polynomials of variable length and division by a monic polynomial; the HQC statements would then be instances. Interpolation already comes from that library.

**Open: Euclid at the nominal radius.** `euclid-agrees` identifies any normalized Bézout row satisfying the true error-count degree bounds with the Berlekamp–Massey locator, and a two-error example computes both. A proof that stopping Euclid at degree t always produces such a row is not done.

**Reed–Muller blocks are cubes.** `HQC.ReedMuller` indexes codeword bits by paths in a binary tree, which matches the recursive decoder. Its `distance` is the Hamming distance after flattening, but the equivalence with `Coding.HammingDistance` is not proved, so `Radius.correct` does not yet reuse `Coding.UniqueDecoding.nearest-correct`; its separation lemma has the same triangle form.

**Correctness conditional on `Good`.** The PKE and KEM theorems assume that the inner decoder leaves at most t wrong bytes. This is the exact interface between the deterministic proofs and a probabilistic failure analysis; the samplers are not modeled.

**Walsh butterfly defined locally.** Quest 28 imported the butterfly from the ML-KEM development (Quest 26 `Shared.Butterfly`, `Quadratic`), which no library provides yet. `HQC.Walsh` defines the same map on `ℤ × ℤ`. Once a butterfly module exists in agda-finite-fourier, `walsh-butterfly` should use it.
