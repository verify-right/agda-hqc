# HQC in Agda

Constructive proofs about the error-correcting codes and the public-key encryption of [HQC](https://pqc-hqc.org/), the code-based key-encapsulation mechanism selected by NIST in 2025. The executable target is the HQC team's specification v5.1 and reference implementation v5.1.0.

Depends on the Agda standard library 2.4.1, [agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra), [agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier) and [agda-coding-theory](https://github.com/verify-right/agda-coding-theory); register all four in `~/.agda/libraries`. CI pins agda-polynomial-algebra at `1f31bf1`, agda-finite-fourier at `933bd1b` and agda-coding-theory at `a8f860a` in [agda.yml](.github/workflows/agda.yml).

[Tutorials](TUTORIALS.md) · [Decisions](DECISIONS.md)

## The field GF(2⁸)

[Byte.agda](src/HQC/Byte.agda), [ByteLaws.agda](src/HQC/ByteLaws.agda), [Field.agda](src/HQC/Field.agda). A byte is a vector of eight Boolean coefficients. Multiplication reduces modulo $x^8+x^4+x^3+x+1$ (`0x11B`), as in the reference implementation's `gf.c`.

| Agda | Mathematical content |
|---|---|
| `ring : CommutativeRing 0ℓ 0ℓ` | Bytes with XOR and `_⊗_` form a commutative ring, with propositional equality. |
| `inverse-law : ∀ x → x ≢ 0𝔽 → x ⊗ inverse x ≡ 1𝔽` | Every nonzero byte is invertible, so the ring is the [finite field](https://en.wikipedia.org/wiki/Finite_field) GF(2⁸). Checked by exhausting all 256 bytes. |
| `xor-zero : ∀ a b → a ⊕ b ≡ 0𝔽 → a ≡ b` | Characteristic two: subtraction is addition. |
| `distinct? : ∀ {n} (rs : Vec Byte n) → Dec (Distinct rs)` | Decidable pairwise distinctness, used to certify interpolation nodes. |

`inverse-law` is `opaque`, so open proofs do not unfold the 256-case table; closed examples still compute `inverse`.

Isabelle's [Finite_Fields](https://isa-afp.org/entries/Finite_Fields.html) develops the general theory of finite fields; this library instead fixes HQC's representation and checks the field laws on it.

## Reed–Solomon codes

HQC's outer code is a shortened Reed–Solomon code over GF(2⁸) with $2t$ parity bytes and $k$ message bytes, $n=2t+k$. The monic generator polynomial of degree $2t$ has roots $\alpha,\alpha^2,\dots,\alpha^{2t}$ for $\alpha=$ `0x03`. Inside `Code t k`, `p = t + t` and `roots = powers p α`. [Tutorial](docs/001_reed-solomon.md).

### Encoding

[ReedSolomon.agda](src/HQC/ReedSolomon.agda). `g : Vec Byte p` lists the generator's coefficients below the implicit leading 1.

| Agda | Mathematical content |
|---|---|
| `encode : ∀ {p k} → Vec Byte p → Vec Byte k → Vec Byte (p + k)` | Systematic encoding: parity bytes (the remainder of $m X^{p}$ modulo the generator), then the message. |
| `systematic : ∀ {p k} (g : Vec Byte p) (m : Vec Byte k) → drop p (encode g m) ≡ m` | The message is the suffix of the codeword. |
| `code-root : ∀ {p k} (g : Vec Byte p) (m : Vec Byte k) x → eval (g ∷ʳ 1𝔽) x ≡ 0𝔽 → eval (encode g m) x ≡ 0𝔽` | Every codeword vanishes at the generator's roots. |
| `parity-interpolation` | The parity bytes are the Newton interpolant (agda-polynomial-algebra `Polynomial.Newton`) of $-x^{p}m(x)$ at the generator's roots. |

### Distance

[SymbolDistance.agda](src/HQC/SymbolDistance.agda), [MinimumDistance.agda](src/HQC/MinimumDistance.agda), [Moments.agda](src/HQC/Moments.agda), [KeyEquation.agda](src/HQC/KeyEquation.agda). `distance` and `weight` are agda-coding-theory's `Coding.HammingDistance` at the byte alphabet.

| Agda | Mathematical content |
|---|---|
| `positive-sparse-zero : ∀ {n} (xs as : Vec Byte n) → Distinct xs → (∀ i → lookup xs i ≢ 0𝔽) → ∀ b → weight as ≤ b → (∀ j → j < b → moment xs as (suc j) ≡ 0𝔽) → as ≡ replicate n 0𝔽` | A vector with at most $b$ nonzero entries whose first $b$ moments $\sum_i a_i x_i^{j}$ vanish is zero (the Vandermonde argument, by elimination of one point at a time). |
| `zero-checks : ∀ {n} (w : Vec Byte n) p → Distinct (S.powers n 1𝔽) → (∀ i → lookup (S.powers n 1𝔽) i ≢ 0𝔽) → weight w ≤ p → (∀ i → RS.eval w (lookup (S.powers p α) i) ≡ 0𝔽) → w ≡ replicate n 0𝔽` | A word of weight at most $2t$ with zero syndromes is zero. |
| `Code.Geometry.close-codewords : ∀ (a b : Vec Byte k) → distance (RS.encode g a) (RS.encode g b) ≤ p → a ≡ b` | Minimum distance at least $2t+1$. |
| `Code.Geometry.certified : ∀ w m → distance w (RS.encode g (decode w)) ≤ t → distance w (RS.encode g m) ≤ t → decode w ≡ m` | If the decoder's answer re-encodes within $t$ of $w$, it is the transmitted message (agda-coding-theory `Coding.UniqueDecoding`). |
| `MinimumDistance.Code.At.minimum-attained : ∀ a b → a ≢ b → ∀ m → distance (RS.encode g (a ∷ m)) (RS.encode g (b ∷ m)) ≡ suc p` | Changing one message byte changes exactly $2t+1$ codeword bytes, so the minimum distance is exactly $2t+1$ ([Singleton bound](https://en.wikipedia.org/wiki/Singleton_bound) attained). |
| `recurrence-roots : ∀ {n d} (q : Vec Byte d) (xs as : Vec Byte n) → Distinct xs → (∀ i → lookup xs i ≢ 0𝔽) → ∀ b → weight as ≤ b → (∀ j → j < b → apply q (moment xs as) (suc j) ≡ 0𝔽) → ∀ i → lookup as i ≢ 0𝔽 → RS.eval q (lookup xs i) ≡ 0𝔽` | A polynomial annihilating enough moments vanishes at every error position. |

### Decoding with known positions

[SyndromeDecoder.agda](src/HQC/SyndromeDecoder.agda) is the decoder of the reference implementation `reed_solomon.c`: syndromes, a capped Berlekamp–Massey loop, root search over message positions and Forney's formula. [Magnitudes.agda](src/HQC/Magnitudes.agda) recovers error values at known positions by interpolation.

| Agda | Mathematical content |
|---|---|
| `Code.roundtrip : (g : Vec Byte p) → (∀ i → RS.eval (g V.∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) → ∀ m → decode (RS.encode g m) ≡ m` | The decoder returns the message of an error-free codeword. |
| `Erasures.correct : ∀ g → (∀ j → RS.eval (g V.∷ʳ 1𝔽) (lookup (powers p α) j) ≡ 0𝔽) → (∀ i → lookup xs i ≢ 0𝔽) → ∀ m as → decode (RS.encode g m ⊞ scatter is as) ≡ m` | With at most $2t$ known error positions, the erasure decoder recovers the message for any error values. |

Correctness of the syndrome decoder for unknown errors is in the next section.

## The Berlekamp–Massey decoder

The proofs follow the reference decoder step by step. Let the errors have locators `xs` (distinct, nonzero, $s\le t$ of them) and values `es`. `Fny.locator xs` is $\prod_i(1+x_iX)$, `checks xs es` the syndrome sequence. [Tutorial](docs/002_berlekamp-massey.md).

| Agda | Mathematical content |
|---|---|
| [`key-equation : ∀ {n} (xs es : Vec Byte n) → conv (locator xs) (input xs es) ≗ conv (numerator xs es) unit`](src/HQC/Evaluator.agda) | The locator times the formal syndrome series is the error evaluator, in every coefficient. |
| [`finite-recurrence : ∀ {d} (p : Vec Byte (suc d)) → (∀ j → j < s → conv p (checks xs es) (d + j) ≡ 0𝔽) → ∀ j → conv p (checks xs es) (d + j) ≡ 0𝔽`](src/HQC/BMRecurrence.agda) | A connection polynomial passing $s$ consecutive checks passes all later ones. |
| [`identify : ∀ (p : Vec Byte (suc s)) → head p ≡ 1𝔽 → (∀ j → j < s → conv p y (s + j) ≡ 0𝔽) → p ≡ Fny.locator xs`](src/HQC/BMLocator.agda) | A normalized polynomial with $s+1$ coefficients passing $s$ checks is the error locator. Uniqueness is Newton interpolation (`Polynomial.Newton.recover`). |
| [`locator-correct : ∀ t (cap : s ≤ t) → S.locator t (sample y 0 (t + t)) ≡ padRight (s≤s cap) 0𝔽 (Fny.locator xs)`](src/HQC/BMLocator.agda) | The capped Berlekamp–Massey loop returns the locator, padded to $t+1$ coefficients. |
| [`forney : ∀ {n} (xs es : Vec Byte n) (i : Fin n) → Distinct xs → lookup xs i ≢ 0𝔽 → ∀ a → correctSymbol (locator xs) (numerator xs es) (oddTerms false (locator xs)) (lookup xs i) a ≡ a ⊕ lookup es i`](src/HQC/Forney.agda) | Forney's formula recovers each error value; adding it cancels the error. |
| [`Located.located : ∀ g → (∀ i → eval (g ∷ʳ 1𝔽) (lookup roots i) ≡ 0𝔽) → LocatorCorrect → ∀ m → decode (RS.encode g m ⊞ e) ≡ m`](src/HQC/LocatedDecoder.agda) | If the loop returns the padded locator, the decoder recovers the message. With `locator-correct`, this gives correction of every error of weight at most $t$ (`outer-correct` in the PKE section). |
| [`correct-one`](src/HQC/OneError.agda) | A direct proof for a single error, where the loop state is a linear polynomial. |

### Euclid's algorithm

[PolynomialDivision.agda](src/HQC/PolynomialDivision.agda), [PolynomialEuclid.agda](src/HQC/PolynomialEuclid.agda), [EuclideanKeyEquation.agda](src/HQC/EuclideanKeyEquation.agda). Byte polynomials of any length; equality compares all coefficients, including implicit zeros.

| Agda | Mathematical content |
|---|---|
| `division-eval : ∀ {p n} (g : Vec Byte p) (w : Vec Byte n) x → (eval (g ∷ʳ 1𝔽) x ⊗ eval (proj₁ (divide g w)) x) ⊕ eval (proj₂ (divide g w)) x ≡ eval w x` | Monic long division. |
| `extended : ∀ a b → Result a b` | The [extended Euclidean algorithm](https://en.wikipedia.org/wiki/Extended_Euclidean_algorithm) returns a gcd with divisibility witnesses and Bézout cofactors. |
| `greatest : ∀ {a b} (r : Result a b) d → d ∣ a → d ∣ b → d ∣ gcd r` | Every common divisor divides the gcd. |
| `bezout-polynomial : ∀ {a b} (r : Result a b) → gcd r ≃ (left r *ᵖ a) +ᵖ (right r *ᵖ b)` | Bézout identity. |
| `stopped : ∀ cutoff a b → Short cutoff a b` | Euclid stopped at a degree cutoff returns a short remainder with a Bézout row for the original inputs. |
| `euclid-agrees : ∀ {c} t (cap : s ≤ t) (r : Vec Byte s) (p : Vec Byte (suc s)) (h : Vec Byte c) → head p ≡ 1𝔽 → Combination (pack r) (pack p) (pack (prefix (t + t) y)) (pack h) (pack (power-of-X (t + t))) → S.locator t (sample y 0 (t + t)) ≡ padRight (s≤s cap) 0𝔽 p` | A normalized Bézout row with the error-count degree bounds yields the same locator as Berlekamp–Massey. |

[DecodingExamples.agda](src/HQC/DecodingExamples.agda) decodes two errors in a shortened code and computes the same locator by Euclid and by Berlekamp–Massey.

The Rocq library infotheo proves decoding of generalized RS codes through Euclid and uniqueness of key-equation solutions (Affeldt, Garrigue and Saikawa, [ecc_classic/grs.v](https://github.com/affeldt-aist/infotheo/blob/master/ecc_classic/grs.v)). The HQC decoder instead uses a capped Berlekamp–Massey loop, which needs its own invariant.

## Reed–Muller inner code

HQC's inner code is the first-order Reed–Muller code RM(1,7), with each codeword bit repeated. A message byte selects an affine Boolean function on $\mathbb{F}_2^7$; the codeword lists its values. [ReedMuller.agda](src/HQC/ReedMuller.agda) stores a block as a cube of depth `d` with `r` copies per leaf.

| Agda | Mathematical content |
|---|---|
| `spectrum-distance : ∀ {d r} (w : Block d r) m → score (spectrum w) m ≡ distance w m` | The recursive cost table (a fast Hadamard transform on counts) gives the distance to every codeword. |
| `nearest : ∀ {d r} (w : Block d r) m → distance w (decode w) ≤ distance w m` | The decoder, with the reference's peak and tie order, returns a nearest codeword. |
| [`separation : ∀ {d r} (w : Block d r) a b → a ≢ b → gap d r ≤ distance w a + distance w b`](src/HQC/Radius.agda) | Two distinct codewords cannot both be close to $w$; `gap d r` is the minimum distance: $2^{d-1}r$ for $d\ge 1$, and $r$ for the repetition code $d=0$. |
| [`correct : ∀ {d r} (w : Block d r) m → distance w m + distance w m < gap d r → decode w ≡ m`](src/HQC/Radius.agda) | The decoder corrects fewer than half the minimum distance. |
| [`walsh-butterfly`](src/HQC/Walsh.agda) | On signed scores, one stage of the cost recursion is the radix-2 butterfly with twiddle factor 1, i.e. one step of the [Walsh–Hadamard transform](https://en.wikipedia.org/wiki/Hadamard_transform). |

See: MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, ch. 13–14 (first-order Reed–Muller codes and their Hadamard-transform decoding).

## Provenance

| Modules | Source |
|---|---|
| `HQC.Byte`, `HQC.ByteLaws`, `HQC.Field`, `HQC.SyndromeDecoder`, `HQC.KeyEquation`, `HQC.SyndromeColumns`, `HQC.Magnitudes`, `HQC.MinimumDistance` | Quest 28 `HQC/`, unchanged. |
| `HQC.ReedSolomon` | Quest 28 | Newton interpolation and `eval-append` from agda-polynomial-algebra instead of Quest 26 `PolynomialCRT.Newton` and `Shared.VectorPolynomial`. |
| `HQC.PolynomialDivision`, `HQC.PolynomialAction`, `HQC.PolynomialEuclid`, `HQC.TruncatedSeries`, `HQC.Forney`, `HQC.Evaluator`, `HQC.GeometricLocator`, `HQC.OneError`, `HQC.BMRecurrence`, `HQC.BMRegisters`, `HQC.BMInvariant`, `HQC.ErrorSupport`, `HQC.LocatedDecoder`, `HQC.EuclideanKeyEquation`, `HQC.DecodingExamples` | Quest 28, unchanged. |
| `HQC.ReedMuller`, `HQC.Radius` | Quest 28, unchanged. |
| `HQC.Walsh` | Quest 28 | The butterfly `forward` is defined on `ℤ × ℤ` instead of importing Quest 26 `Quadratic` and `Shared.Butterfly`. |
| `HQC.BMLocator` | Quest 28 | Newton interpolation from agda-polynomial-algebra. |
| `HQC.Moments`, `HQC.SymbolDistance` | Quest 28 | `weight`, `miss`, `distance`, `triangle`, `unique` and `certified` replaced by agda-coding-theory. |

Quest 28 is the latest archived HQC development. It is cumulative over Quest 27, whose archive was not recovered; Quest 30 contains ten of its modules unchanged.
