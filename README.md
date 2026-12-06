# HQC in Agda

Constructive proofs about the error-correcting codes and the public-key encryption of [HQC](https://pqc-hqc.org/), the code-based key-encapsulation mechanism selected by NIST in 2025. The executable target is the HQC team's specification v5.1 and reference implementation v5.1.0.

Depends on the Agda standard library 2.4.1, [agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra), [agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier), [agda-coding-theory](https://github.com/verify-right/agda-coding-theory) and [agda-number-theory](https://github.com/verify-right/agda-number-theory) (multiplicative orders); register all five in `~/.agda/libraries`. CI pins agda-polynomial-algebra at `1f31bf1`, agda-finite-fourier at `ccd56ae` (branch `number-theory`), agda-coding-theory at `a8f860a` and agda-number-theory at `3adf627` in [agda.yml](.github/workflows/agda.yml).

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

[SyndromeDecoder.agda](src/HQC/SyndromeDecoder.agda) is the decoder of the reference implementation `reed_solomon.c`: syndromes, a capped Berlekamp–Massey loop, root search over message positions and Forney's formula. [Magnitudes.agda](src/HQC/Magnitudes.agda) recovers error values at known positions by interpolation. [WindowConventions.agda](src/HQC/WindowConventions.agda): `same-amplitude` shows that it agrees with agda-finite-fourier's `Fourier.Vandermonde.recover`, which reads the moments $0,\dots,s-1$ instead of $1,\dots,s$, at every nonzero error position.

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
| [`translate`, `weight`](src/HQC/ReedMullerWeights.agda) | The distance between codewords $m_0,m_1$ is the weight of $m_0\oplus m_1$, and the weight of the codeword with slope $s$ and constant $c$ is $2^{d-1}r$ if $s\ne0$, $2^dr$ if $s=0,c=1$, and $0$ otherwise. For HQC ($d=7$, $r=3$ or $5$) every non-constant codeword has weight $64r$ (MacWilliams–Sloane, ch. 13, §3). |
| [`codeword-weight`, `overlap-codewords`](src/HQC/ReedMullerVectors.agda) | Flattened to vectors of length $128r$, two non-constant RM(1,7) codewords meet in $64r$ coordinates if equal, $0$ if complementary and $32r$ otherwise, from $\lvert u\oplus v\rvert+2\lvert u\wedge v\rvert=\lvert u\rvert+\lvert v\rvert$. |
| [`Instances.printed-below-169`, `printed-below-52`](src/HQC/ReedMullerFailure.agda) | ML decoding of RM(1,7) repeated $r$ times, uniform weight-$w$ error: with $F$ the number of errors that have a strictly closer codeword, $S=254N_1$ and $Q=254N_1+64008N_2$ ($N_1,N_2$ binomial sums from `Probability.PairOverlap.pair-law`), $S^2\le FQ$ and $2\rho S+S\le\rho(\rho+1)F+Q$ (`Coding.ChungErdos.Events`). At $(r,w)=(3,169)$ and $(1,52)$ the printed bound of ePrint [2026/461](https://eprint.iacr.org/2026/461), Theorem 2, Eq. (10), is below $F$: $0.0947$ against $F/\binom{384}{169}\ge0.6873$, and $0.1089$ against $F/\binom{128}{52}\ge0.7990$. |
| [`Upper.halves-rm`, `Upper.guarded-rm`](src/HQC/ReedMullerUpper.agda) | Corrected Theorem 2 of ePrint 2026/461 for the actual code: ML decoding of RM(1,7) repeated $r$ times with uniform tie-breaking, weight-$w$ error, $w<64r$. With $C=\binom{128r}w$, $U=254N_1$ and $K=254M_1$ ($M_1=\binom{64r}{32r}\binom{64r}{w-32r}$ as a `pair-sum`), the expected failures satisfy $2(C-S)\le2U+K$, and $z^2(z+K)\le(z+K)^2S$ for $z=C-U\ge0$. The competitor counts are derived from distance comparisons with all 255 nonzero codewords (`U-value`, `K-value`); the all-ones word never competes for $w<64r$. |
| [`complements-exclusive`, `triple-meet`, `independent-exclusive`, `contribution-closer`, `contribution-ties`](src/HQC/ReedMullerLowWeight.agda) | RM(1,7) repeated $r$ times, error of weight $w$; a nonzero codeword $c$ competes with $0$ if $2\lvert e\wedge c\rvert\ge64r$. Complementary codewords both compete only if $w\ge64r$. Three codewords with independent slopes meet in $16r$ coordinates and all compete only if $w\ge40r$. So for $w<40r$ at most three codewords compete. With $k$ strictly closer and $t$ tied, $k+t\le3$, the uniform-tie failure probability equals $k+\tfrac t2-\binom k2-\tfrac{kt}2-\tfrac13\binom t2+\binom k3+\tfrac t2\binom k2+\tfrac k3\binom t2+\tfrac14\binom t3$. |
| [`walsh-butterfly`](src/HQC/Walsh.agda) | On signed scores, one stage of the cost recursion is the radix-2 butterfly with twiddle factor 1, i.e. one step of the [Walsh–Hadamard transform](https://en.wikipedia.org/wiki/Hadamard_transform). |

| [`spectrum-transform`, `walsh-hadamard`](src/HQC/Walsh.agda) | On signed scores the whole cost table is the Walsh–Hadamard transform of the leaves (ones minus zeros per coordinate): $\mathrm{signed}(\mathrm{spectrum}\,w)(s)=\sum_{x\in\mathbb F_2^d}(-1)^{s\cdot x}\,\mathrm{leaves}\,w\,(x)$. `transform` is the $d$-stage butterfly network; `walsh-hadamard` proves it computes the defining sum. |
See: MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, ch. 13–14 (first-order Reed–Muller codes and their Hadamard-transform decoding).

## Public-key encryption and KEM

[Sparse.agda](src/HQC/Sparse.agda) and [PKE.agda](src/HQC/PKE.agda) implement the quasi-cyclic products in $\mathbb{F}_2[X]/(X^N-1)$ and the HQC PKE equations; [Concatenated.agda](src/HQC/Concatenated.agda) composes the outer and inner codes; [Parameters.agda](src/HQC/Parameters.agda) holds the actual parameter sets; [OuterGuarantees.agda](src/HQC/OuterGuarantees.agda) states correctness. [Tutorial](docs/003_decryption.md).

| HQC | Length / data bytes | Minimum distance | Unknown errors corrected | Known positions corrected |
|---|---:|---:|---:|---:|
| 1 | 46 / 16 | 31 | 15 | 30 |
| 3 | 56 / 24 | 33 | 16 | 32 |
| 5 | 90 / 32 | 59 | 29 | 58 |

The signatures below are inside `Family … WithCode g root` and its submodules; [DecodingParameters.agda](src/HQC/DecodingParameters.agda) instantiates them as `Level1`, `Level3` and `Level5`.

| Agda | Mathematical content and assumptions |
|---|---|
| `outer-correct : ∀ w m → distance w (RS.encode g m) ≤ t → outer w ≡ m` | The executable Reed–Solomon decoder returns $m$ for every received word within $t$ bytes of $\mathrm{encode}(m)$. Error positions and values are arbitrary. The only hypothesis is the distance bound. |
| `Ring.decrypt-outer : ∀ h x y m r₁ r₂ e → Good m (encode m P.⊕ᵢ P.noise x y r₁ r₂ e) → decode (P.unmask y (P.encryptWord h (P.publicPart h x y) (encode m) r₁ r₂ e)) ≡ m` | Expanded PKE decryption returns $m$ whenever the inner Reed–Muller decoding of codeword plus noise $xr_2-r_1y+e$ is within $t$ bytes of the Reed–Solomon codeword (`Good`). Sampling is not modeled; $h,x,y,r_1,r_2,e$ are arbitrary words. |
| `failure-mass : mass weight failed ≤ mass weight outside-radius` | For any finite list of weighted trials, the total weight of decryption failures is at most the weight of trials with more than $t$ wrong inner symbols. No independence is assumed. |
| `key-failure-mass : mass weight key-failed ≤ mass weight outside-radius` | The same bound for disagreement of the keys returned by honest encapsulation and decapsulation. Trials may correlate seeds, salts and messages. |
| `honest-seeded : ∀ seed m salt → … → Good m (encode m P.⊕ᵢ P.noise x y r₁ r₂ e) → decaps seed ct ≡ key` | Honest seeded KEM: under `Good` for the derived randomness, decapsulation returns the encapsulated key. Seed expansion, sampling and hashing are deterministic function parameters. |
| `Level3.Minimum.minimum-attained` | The HQC-3 outer code has minimum distance exactly 33 (likewise for the other levels). |

**Scope.** Proved: correctness of the outer decoder within its radius, of expanded decryption and of the honest seeded KEM, both conditional on `Good`. Not proved: a numerical decryption failure rate (it needs the distribution of the samplers), byte serialization, IND-CPA or IND-CCA security, constant-time behaviour, and refinement of the C or SIMD implementations.

[Examples.agda](src/HQC/Examples.agda) and [InterpolationExamples.agda](src/HQC/InterpolationExamples.agda) evaluate encoding, decoding and PKE on small inputs by `refl`.

## Fixed-weight sampling

[Sampler.agda](src/HQC/Sampler.agda) instantiates agda-probability's sampler theorems with 32-bit words. Encryption samples $r_1,r_2,e$ with `SampleFixedWeightVect`: it reads $w$ words, takes $c_i=\lfloor \mathrm{word}_i\,(n-i)/2^{32}\rfloor$, and runs Floyd's algorithm in the array form of `vect_generate_random_support2`.

The chain of proofs:
- `Probability.FloydSupport.support-floyd`: the array form computes Floyd's algorithm.
- `Probability.Floyd.floyd-count`: with uniform choices, every $w$-subset is equally likely.
- `Probability.FloydLemire.sample-upper` and `sample-lower`: with Lemire's reduction, the number of word sequences producing a $w$-subset $S$ is between $\prod_M\lfloor 2^{32}/M\rfloor\cdot w!$ and $\prod_M(\lfloor 2^{32}/M\rfloor+1)\cdot w!$, for $M=n-w+1,\dots,n$.

So $\tau_{\min}\le\Pr[S]\big/\binom nw^{-1}\le\tau_{\max}$ with
$$\tau_{\max}=\prod_M\frac{(\lfloor 2^{32}/M\rfloor+1)M}{2^{32}},\qquad\tau_{\min}=\prod_M\frac{\lfloor 2^{32}/M\rfloor M}{2^{32}}.$$
`hqc1-ωr`, `hqc3-ωr` and `hqc5-ωr` decide $\tau_{\max}\le1.00016,\,1.00048,\,1.00102$ and $\tau_{\min}\ge0.99984,\,0.99952,\,0.99900$ for $w=\omega_r=\omega_e$. These agree with the specification's Table 17.

[EncryptionSampler.agda](src/HQC/EncryptionSampler.agda) proves this for the three encryption samples as one theorem (`encryption-transfer`, via agda-probability `SamplerTransfer.FloydTriple`). For any event $E$ on triples of words, $(10^5\binom nw)^3\cdot\#\{\text{seed triples in }E\}\le(aN^w)^3\cdot\#\{\text{weight-}w\text{ triples in }E\}$, that is, $\Pr_{\text{sampler}}[E]\le(a/10^5)^3\Pr_{\text{uniform}}[E]$. The event bound is the case $g=[E]$ of `function-transfer`: $E_{\text{sampler}}[g]\le(a/10^5)^3E_{\text{uniform}}[g]$ for every nonnegative $g$, for example the product $\prod_{j\in S}\#F_j$ of `MessageFailure`. `hqc1`, `hqc3` and `hqc5` instantiate it with the certificates above. The 32-bit words are assumed uniform and independent; producing them is the XOF's job.

Key generation samples $y$, then $x$, of weight $\omega$ with `vect_generate_random_support1` from one XOF stream. It reads 24-bit candidates $c$, accepts $c<T=kn$, reduces with `barrett_reduce`, and rejects positions already chosen. [KeygenRejection.agda](src/HQC/KeygenRejection.agda) and [Barrett.agda](src/HQC/Barrett.agda) prove that each position has exactly $k$ accepted candidates and that `barrett_reduce` computes $c \bmod n$. [KeygenSampler.agda](src/HQC/KeygenSampler.agda) instantiates agda-probability's finite-fuel rejection sampler (`Probability.RejectionSampling`, `RejectionLaw`, `RejectionBounds`) with these facts. With the stream cut after $F$ candidates, assumed uniform and independent:
- `law`: conditional on success, $(y,x)$ is uniform on pairs of weight-$\omega$ words, so $y$ and $x$ are independent and uniform.
- `key-transfer`: $E_{\text{sampler}}[g]\le E_{\text{uniform}}[g]$ for every nonnegative $g$ of the keys, counting exhaustion as $0$. Upper bounds proved for uniform keys therefore hold for the sampler.
- `hqc1-fuel`, `hqc3-fuel`, `hqc5-fuel`: with $18$, $26$, $31$ candidates per position ($2412$, $5252$, $8184$ candidates for $y$ and $x$) the stream runs out with probability at most $2^{-128}$, $2^{-192}$, $2^{-256}$. The reference loop has no bound; this is the probability that it reads more than that. Decapsulation reruns key generation on the same seed, and the encryption sampler reads a fixed number of words, so these are all the rejection loops.

[KeyFailure.agda](src/HQC/KeyFailure.agda) composes the three samplers with the failure bound of `SamplerFailure` (`key-failure`). Fix $h$ and a bound $Q(y,x)$ on the joint block-failure moment $\sum_{\text{weight-}w\text{ triples}}\prod_{j\in S}\#F_j(\text{noise})$ for every set $S$ of $k'$ Reed–Solomon positions. Then, over key-generation streams, encryption seeds and messages,
$$\binom{t+1}{k'}\Pr[\text{fail}]\le\Big(\frac{a}{10^5}\Big)^3\binom{n_1}{k'}256^{k-k'}\,E_{\text{uniform }y,x}\Big[\frac{Q(y,x)}{\#\text{triples}\cdot256^{k}}\Big],$$
stated in Agda with the denominators multiplied out. Key-generation streams that run out of fuel count as successes; their probability is bounded by `hqc1/3/5-fuel`. Assumptions: XOF output uniform and independent, message uniform and independent of the coins. The bound $Q$ for the actual parameters is not proved.

[EncryptionEvents.agda](src/HQC/EncryptionEvents.agda) applies it to decryption. For fixed keys and message, let $F$ be any decision on the decrypted codeword that gives equal answers on pointwise equal codewords, as `Concatenated.decode-cong` and `block-cong` show for the decoder and its blocks. Then the event "$F$ holds after encrypting with $(r_1,r_2,e)$" respects pointwise equality of the samples (`event-respects`, via `noise-cong` and `PKE.Core.residual`), and `decryption-transfer` gives $\Pr_{\text{sampler}}[F]\le(a/10^5)^3\Pr_{\text{uniform}}[F]$.

## Distribution of error coordinates

[ErrorCoordinates.agda](src/HQC/ErrorCoordinates.agda) gives the exact law of one coordinate of a sparse cyclic product. With $\sigma_i(j)=i-j$:
- `coordinate`: $(x\cdot r)_i=\bigoplus_j x_j\wedge r_{i-j}$ is the parity of $\lvert(x\circ\sigma_i)\wedge r\rvert$;
- `reflect`: $\sigma_i$ is a permutation, so $\lvert x\circ\sigma_i\rvert=\lvert x\rvert$.

`coordinate-count` uses agda-probability's hypergeometric parity count `odd-overlap` to count, for any fixed $x$, the weight-$b$ vectors $r$ with $(x\cdot r)_i=1$:
$$\sum_{j\le b,\ j\text{ odd}}\binom{\lvert x\rvert}{j}\binom{n-\lvert x\rvert}{b-j}.$$
The count is the same for every $i$. Divided by $\binom nb$, it is $\Pr[(x\cdot r)_i=1]$ for $r$ uniform among weight-$b$ vectors. This is the coordinate law used in the HQC decryption-failure analysis (ePrint [2026/795](https://eprint.iacr.org/2026/795)).

`parity-count` extends this to any parity of coordinates. For a test vector $a$, `parity-adjoint` proves $\langle a,x\cdot r\rangle=\langle u,r\rangle$ with $u=C(x)^{\mathsf T}a$, where `circulant x` is the matrix $C(x)$ of $r\mapsto x\cdot r$. So the number of weight-$b$ vectors $r$ with $\langle a,x\cdot r\rangle=1$ is the same hypergeometric parity sum, taken at $\lvert u\rvert$. In Fourier terms, $\widehat{\mu_{C(x)R}}(a)=\widehat{\mu_R}(C(x)^{\mathsf T}a)$. For two coordinates $i,j$, $\lvert u\rvert=2\lvert x\rvert-2A(i-j)$, where $A$ is the cyclic autocorrelation of $\operatorname{supp}x$. The joint law of $((x\cdot r)_i,(x\cdot r)_j)$ is therefore exact given $x$, and depends on $x$ only through $A(i-j)$.

The theorem describes one coordinate only. Different coordinates of $x\cdot r$ are dependent, and nothing here assumes otherwise. [ErrorCoordinateExamples.agda](src/HQC/ErrorCoordinateExamples.agda) checks the count against all $2^7$ vectors by `refl`.

[Failure.agda](src/HQC/Failure.agda) defines failure mass as the weighted event count `Pr` of agda-probability's `Probability.Counting`. `decoder-markov` composes a threshold decoder with per-symbol errors: if the decoder recovers whenever at most $t$ symbols are wrong, then $(t+1)\Pr[\text{failure}]\le\sum_j\Pr[\text{symbol } j\text{ wrong}]$. The proof is Markov's inequality on the Hamming distance plus linearity of expectation, so it needs no independence between symbols. `key-failure-symbols` in [OuterGuarantees.agda](src/HQC/OuterGuarantees.agda) applies it to the KEM key with the RS radius $t$.

This bound gives nothing for the actual parameter sets. For HQC-1/3/5 with the v5.1 weights, the expected number of bit errors in an RM block (about 132, 233 and 240) already exceeds the unique-decoding radius of the duplicated RM code (96, 160 and 160). A useful bound needs the maximum-likelihood RM decoder and the joint distribution of errors within a block.

[MaximumLikelihood.agda](src/HQC/MaximumLikelihood.agda) treats the RM decoder as a proved nearest-codeword decoder. `distance-flatten` identifies the RM distance with the Hamming distance of flattened blocks, and `symbols`/`complete` enumerate the $2^{d+1}$ symbols. With `ReedMuller.nearest`, agda-coding-theory's `Symbols.failure-bound` gives `Failure.block-failure`: for any distribution of sent symbols and received blocks,
$$\Pr[\text{block decoded wrongly}]\le\sum_a\Pr\big[a\ne\text{sent}\wedge 2\lvert e\wedge(c_{\text{sent}}\oplus c_a)\rvert\ge\lvert c_{\text{sent}}\oplus c_a\rvert\big],$$
where $e$ is the block's error pattern. `key-failure-blocks` in [OuterGuarantees.agda](src/HQC/OuterGuarantees.agda) composes it with `key-failure-symbols`:
$$(t+1)\Pr[\text{key}\ne\text{sent}]\le\sum_j\sum_a\Pr[\text{competitor }a\text{ of block }j\text{ is at least as close}].$$
No step assumes independent coordinates or a binary symmetric channel. A numerical bound from it still needs an estimate of $\Pr[2\lvert e\wedge c\rvert\ge\lvert c\rvert]$ for the actual error distribution restricted to one block. The specification (§6.1.2) evaluates that term under a binary symmetric channel.

The first moment cannot give a small failure rate: it is at least $\Pr[\text{one block fails}]/(t+1)$. `decoder-factorial` in [Failure.agda](src/HQC/Failure.agda) applies Markov's inequality to $\binom{N}{k}$, where $N$ is the number of wrong symbols. Since $\mathbb E\binom Nk=\sum_{\lvert S\rvert=k}\Pr[\text{all symbols in }S\text{ wrong}]$ (agda-probability `FactorialMoments.factorial-moment`), `key-failure-joint` gives, for every $k$,
$$\tbinom{t+1}{k}\Pr[\text{key}\ne\text{sent}]\le\sum_{\lvert S\rvert=k}\Pr[\text{every RM block in }S\text{ decodes wrongly}].$$
At $k=t+1$, if the blocks failed independently with probability $p$, the right side would be $\binom{n_1}{t+1}p^{t+1}$, the leading term of the specification's formula. This bound still assumes no independence. `key-failure-uniform` turns a bound on joint failures into a failure rate: if every set of $k$ blocks fails jointly with probability at most $q$, then $\binom{t+1}{k}\Pr[\text{key}\ne\text{sent}]\le\binom{n_1}{k}q$ (agda-probability `FactorialMoments.conjunction-sum-bound`). Bounding $q$ for the actual noise is open.

[TieFairness.agda](src/HQC/TieFairness.agda) analyzes the decoder's tie rule. `ReedMuller.decode` returns the lexicographically least nearest symbol (`decode-least`). The code is linear: the distance from $e\oplus c(x)$ to $c(m)$ equals the distance from $e$ to $c(m\oplus x)$ (`shift`). Let $e$ be an error block. If $0$ is the only nearest symbol, decoding succeeds for every $x$ (`unique`). If the nearest symbols are exactly $0$ and $a\ne0$, decoding $e\oplus c(x)$ succeeds iff $x$ comes before $x\oplus a$ (`correct-iff`). This holds for exactly half of all $x$ (`half`), so `two-way-tie` shows that $2^d$ of the $2^{d+1}$ sent symbols are decoded correctly. Over a uniform sent symbol, the deterministic decoder therefore fails a two-way tie with probability exactly $1/2$, as uniform tie-breaking does. Ties among three or more symbols need not have this property. [TieFairnessExamples.agda](src/HQC/TieFairnessExamples.agda) checks a tie in RM(1,1) with two copies.

[MessageAveraging.agda](src/HQC/MessageAveraging.agda) averages decryption over a uniform message. Block $i$ of $c\oplus e$ is $(\text{block } i \text{ of } e)\oplus\mathrm{RM}(u_i)$, with $u_i$ the RS symbol $i$ (`block-shift`). So whether block $i$ fails depends only on the noise and $u_i$ (`fails`, `wrong-shift`). The RS decoder corrects $t$ errors with $n=k+2t$, so every $k$-set of RS positions is an information set (`information`, via agda-coding-theory `Coding.MDS.from-decoder`). For every noise word $e$ and every set $S$ of at most $k$ positions, `joint-failure` proves
$$256^{\,n-k}\sum_m\prod_{i\in S}[\mathrm{fails}(e,i,\mathrm{RS}(m)_i)]=\prod_{i\in S}\#\{u:\mathrm{fails}(e,i,u)\}\cdot256^{\,n-|S|},$$
that is, $\Pr_m[\text{all blocks in }S\text{ fail}]=\prod_{i\in S}F_i(e)$ with $F_i(e)=\#\{u:\mathrm{fails}(e,i,u)\}/256$. Given the noise, failures of at most $k$ blocks are independent, and `TieFairness` gives $F_i(e)\in\{0,\tfrac12\}$ for a unique nearest codeword or a two-way tie. The message must be uniform and independent of the noise. That holds for the PKE with fresh coins, and for the KEM when its hash is modelled as a random function.

[MessageFailure.agda](src/HQC/MessageFailure.agda) composes this with the factorial Markov bound. Trials $i$ carry weights $w_i$ and noise words $e_i$, and the message is uniform and independent of the trial. Let $\#F_j(e)=\#\{u:\mathrm{fails}(e,j,u)\}$ and $\mathrm{joint}(S,i)=\prod_{j\in S}\#F_j(e_i)$. For $k'\le k$, if $E_w[\mathrm{joint}(S)]\le Q$ for every set $S$ of $k'$ RS positions, then `decryption-failure` proves
$$\binom{t+1}{k'}\sum_iw_i\,\#\{m:\text{decryption fails under }e_i\}\le\binom{n}{k'}\,256^{\,k-k'}\,Q.$$
Dividing by $256^k\sum_iw_i$: $\binom{t+1}{k'}\Pr[\text{fail}]\le\binom n{k'}\max_{|S|=k'}E\bigl[\prod_{j\in S}F_j(e)\bigr]$ with $F_j=\#F_j/256$. `failures` identifies the left-hand mass as $\sum_iw_i\#\{m:\text{fail}\}$. No independence among noise coordinates is assumed: the hypothesis concerns the noise distribution only.

[Agility.agda](src/HQC/Agility.agda) presents the salted transform as a `KEM` from agda-math's `KEM.Base`. The coins are the sampled message and salt. `correct` derives KEM correctness from PKE round-trip correctness, so the generic results `failure-bound` and `hybrid-failure` apply to HQC.

## Weight-two products

[WeightTwoProducts.agda](src/HQC/WeightTwoProducts.agda) studies $x\cdot r$ for $x=X^a+X^b$ (`pair a b`) in $\mathbb F_2[X]/(X^n-1)$.
- `pair-product`: $(x\cdot r)_i=r_{i-a}\oplus r_{i-b}$.
- `kernel-periodic`, `periodic-kernel`: $x\cdot r=0$ if and only if $r$ is invariant under rotation by $d=a-b$.
- `product-nonzero`, `product-weight`: if $d$ generates $\mathbb Z/n\mathbb Z$ and $0<\lvert r\rvert<n$, then $\lvert x\cdot r\rvert>0$. An invariant word is constant (`constant`), so its weight is $0$ or $n$ (`weight-constant`).

[WeightTwoPrime.agda](src/HQC/WeightTwoPrime.agda) shows that every nonzero residue generates $\mathbb Z/p\mathbb Z$ for prime $p$ (`generates`, via agda-number-theory's `Prime.Field.nonzero-inverse`). So `prime-product-weight`: at prime length, $\lvert(X^a+X^b)\cdot r\rvert>0$ whenever $a\ne b$ and $0<\lvert r\rvert<p$.

[Augmentation.agda](src/HQC/Augmentation.agda) proves `weight-parity`: $\lvert x\cdot r\rvert\equiv\lvert x\rvert\cdot\lvert r\rvert\pmod 2$ for all $x,r$. Evaluation at $X=1$ is a ring homomorphism to $\mathbb F_2$ (`augmentation`), and the proof reindexes the sum by the translation $i\mapsto i-t$ (`translate`). So, before truncation, the weight of the HQC error $x\cdot r_2+y\cdot r_1+e$ always has the parity of $\omega_e$.

[Runs.agda](src/HQC/Runs.agda) defines the cyclic autocorrelation $A(d)=\#\{t: x_t=x_{t+d}=1\}$ and proves `split`: $\lvert x\rvert=A(d)+E(d)$, with $E(d)=\#\{t:x_t=1,\ x_{t+d}=0\}$. For $d=1$, $E(1)$ is the number of runs, so $A(1)=\lvert x\rvert-\text{runs}(x)$. Given $x$, the covariance of coordinates $i\ne j$ of $x\cdot r$ depends on $x$ only through $A(i-j)$ (`ErrorCoordinates.parity-count`). [RunCount.agda](src/HQC/RunCount.agda) proves the classical count of $w$-subsets of the $n$-cycle with $b$ runs, $b\cdot N(w,b)=n\binom{w-1}{b-1}\binom{n-w-1}{b-1}$ for $1\le w\le n-1$, $b\ge1$ (`run-count`). Summing runs over words counts pairs (word, run end); rotations permute words and preserve runs, so every position contributes as much as position $0$ (`ends-at-zero`). A word with a run ending at $0$ has as many runs as descents (`runs-descents`), and removing its first letter leaves a word counted by agda-probability `Descents.starting-zero`. [RunsExamples.agda](src/HQC/RunsExamples.agda) checks the count at $n=7$, and that $A(d)$ has the law of $A(1)$ for every $d\ne0$. [Multipliers.agda](src/HQC/Multipliers.agda) proves the general statement: if a permutation $\mu$ of $\mathbb Z/n$ satisfies $\mu(t+s)=\mu(t)+d$, then $A(s)(x\circ\mu)=A(d)(x)$ (`transport`), so $(\lvert x\rvert,A(d))$ and $(\lvert x\rvert,A(s))$ have the same joint law over all words (`same-law`, from agda-probability `WordSums.count-permute`). Multiplication by a unit $u$ gives `unit-law`: $A(u)$ has the law of $A(1)$. For prime $n$ every $d\ne0$ is a unit (agda-number-theory `Prime.Field.nonzero-inverse`), which gives `MultipliersPrime.prime-law`. Together these give an exact formula for $\operatorname{Var}\lvert x\cdot r\rvert$ at prime $n$.

[SecondMoment.agda](src/HQC/SecondMoment.agda) proves the second moment of $\lvert x\cdot r\rvert$ for $r$ uniform of weight $b$. Let $H(m)=\sum_{j\text{ odd}}\binom mj\binom{n-m}{b-j}$ be the number of weight-$b$ words with odd overlap with a word of weight $m$, and $c_d(x)=\#\{t:x_t\ne x_{t+d}\}=2E(d)$ (`changes-ends`). For a fixed key $x$, `second-moment` gives
$$2\sum_{\lvert r\rvert=b}\lvert x\cdot r\rvert^2+n\sum_{d}H(c_d(x))=2n^2H(\lvert x\rvert).$$
The proof expands $\lvert z\rvert^2=\sum_{i,j}[z_i\wedge z_j]$ and uses $2[z_i\wedge z_j]+[z_i\oplus z_j]=[z_i]+[z_j]$ (agda-probability `WordMoments.pair-count`). Coordinate $z_i$ is the parity of $\lvert(x\circ\sigma_i)\wedge r\rvert$, so $z_i\oplus z_j$ is the parity of $\lvert(x\circ\sigma_i\oplus x\circ\sigma_j)\wedge r\rvert$, and $\lvert x\circ\sigma_i\oplus x\circ\sigma_j\rvert=c_{j-i}(x)$ (`row-changes`). Summing over keys of weight $a$, `averaged` gives the same identity with $\binom na$ on the right. `first-moment` and `averaged-first` give $\sum_{\lvert r\rvert=b}\lvert x\cdot r\rvert=nH(\lvert x\rvert)$.

[SecondMomentPrime.agda](src/HQC/SecondMomentPrime.agda) specializes to prime $n$. There $c_0=0$ and, by `prime-law`, every $d\ne0$ contributes the same sum, with $c_1(x)=2\,\text{runs}(x)$. Hence (`prime-moment`)
$$2\sum_{\lvert x\rvert=a,\ \lvert r\rvert=b}\lvert x\cdot r\rvert^2+n(n-1)\sum_{\lvert x\rvert=a}H(2\,\text{runs}(x))=2n^2H(a)\binom na,$$
and the last sum is $\sum_{B\ge1}N(a,B)H(2B)$ with the run count $N$ (`by-runs`). The proof uses agda-probability `WordMoments.same-sums` to pass from equal counts to equal sums. [SecondMomentExamples.agda](src/HQC/SecondMomentExamples.agda) evaluates both moments for the three HQC v5.1 parameter sets ($\lvert x\rvert=\omega$, $\lvert r\rvert=\omega_r$), with binomials computed by stdlib `_C_`. It checks the primality of $n$ by evaluation (stdlib `prime?`). The variances of $\lvert x\cdot r\rvert$ are 1403.2861, 3281.9547 and 5736.5805.

[NoiseMoments.agda](src/HQC/NoiseMoments.agda) treats the noise $z=x_1\cdot r_1+x_2\cdot r_2+x_3\cdot r_3$ with independent uniform words of fixed weights $a_k$, $b_k$. Over the list of all samples it computes the characters of one product term: $\chi(z_i)=\binom na(\binom nb-2H(a))$ and $\chi(z_i\oplus z_j)=\binom na\binom nb-2\sum_{\lvert x\rvert=a}H(c_{j-i}(x))$ (`term-single`, `term-pair`). The characters of $z$ are their products (`noise-single`, `noise-pair`), by agda-probability `Characters.xor-character`. HQC noise $x\cdot r_2+y\cdot r_1+e$ is the case $a_3=1$: $e$ enters as $u\cdot e$ with $u$ uniform of weight 1, a uniformly random rotation of $e$. [RotationLaw.agda](src/HQC/RotationLaw.agda) proves that this changes nothing: for $u$ uniform of weight 1 and $e$ uniform of weight $b$, $u\cdot e$ is uniform of weight $b$. The proof writes $u$ as a unit vector $\delta_s$ (`unit`), $\delta_s\cdot e$ as the rotation of $e$ by $s$ (`act-unit`), and uses invariance of sums over all words under coordinate permutations (`rotation-law`). `noise-rotation` lifts this to the noise: every statistic of $x_1\cdot r_1+x_2\cdot r_2+u\cdot e$ sums to $n$ times the same statistic of $x_1\cdot r_1+x_2\cdot r_2+e$.

[NoiseMomentsPrime.agda](src/HQC/NoiseMomentsPrime.agda) gives the closed form at prime $n$. Let $N$, $\kappa_1$ and $\kappa_2$ be the products over the terms of $N_k=\binom n{a_k}\binom n{b_k}$, $\binom n{a_k}(\binom n{b_k}-2H(a_k))$ and $N_k-2\sum_{\lvert x\rvert=a_k}H(2\,\text{runs}(x))$. Then $2\sum\lvert z\rvert=n(N-\kappa_1)$ (`noise-first`) and $4\sum\lvert z\rvert^2=n(n(N-2\kappa_1)+N+(n-1)\kappa_2)$ (`noise-second`). [NoiseMomentsExamples.agda](src/HQC/NoiseMomentsExamples.agda) evaluates them for HQC v5.1, both for the weight-one representation and, through `actual-first` and `actual-second`, for $x\cdot r_2+y\cdot r_1+e$ itself. The noise weight has mean 6094.6585, 13034.1898 and 21612.3437, and variance 2981.3748, 6541.0481 and 10986.1081. A binomial law with the same mean has variance 3992.3968, 8295.4070 and 13508.2890. Only pair laws of coordinates enter, so these values hold for the actual cyclic noise; no radiality or coordinate independence is assumed.

[NoiseCharacters.agda](src/HQC/NoiseCharacters.agda) gives the exact joint law of any set of decoder coordinates of the noise for fixed keys $x$, $y$. On the coordinates kept by `keep : Fin m → Fin n` the noise is $Xr_2\oplus Yr_1\oplus Ee$ with $X_{ij}=x(\mathrm{keep}\,i-j)$, $Y_{ij}=y(\mathrm{keep}\,i-j)$ and $E_i=\delta_{\mathrm{keep}\,i}$ (`noise-matrix`). agda-coding-theory `SourceCharacters` then gives the character of every parity $M$ (`noise-character`) and the number of $(r_2,r_1,e)$ with $c\oplus Z=z$ (`noise-law`):
$$2^m\,\#\{c\oplus Z=z\}=\sum_{u\in\mathbb F_2^m}(-1)^{u\cdot(c\oplus z)}K_{k_2}(|X^{\mathsf T}u|;n)\,K_{k_1}(|Y^{\mathsf T}u|;n)\,K_{k_e}(|E^{\mathsf T}u|;n).$$
The keys enter only through the weights $|X^{\mathsf T}u|=|\bigoplus_{i\in u}x\circ\sigma_{\mathrm{keep}\,i}|$. The cost is $2^m$ terms, so this is exact for few coordinates; it assumes nothing about the dependence between coordinates. [NoiseCharactersExample.agda](src/HQC/NoiseCharactersExample.agda) checks both sides at $n=5$, $m=2$ against enumeration of all 125 triples. Averaging over independent keys of weights $\omega_2,\omega_1$ factors the character (`averaged-character`): it is $(-1)^{M\cdot c}\,G_X(\omega_2,k_2;M)\,G_Y(\omega_1,k_1;M)\,K_{k_e}(|E^{\mathsf T}M|;n)$ with the key transform $G_X(\omega,k;M)=\sum_{|x|=\omega}K_k(|X(x)^{\mathsf T}M|;n)$ (`key-transform`). The example evaluates it for keys of weight 2: $G=-10$, total $100$.

## Exact laws against the model of ePrint 2026/795

[FisherChain.agda](src/HQC/FisherChain.agda) encodes the error-weight model of Annechini, Barenghi and Pelosi, [ePrint 2026/795](https://eprint.iacr.org/2026/795), Propositions 1–5, in exact rational arithmetic. `Model.chain` builds the law of $\lvert x\cdot r_1\rvert$ one rotation at a time. At each step, Proposition 3 takes the overlap of the next rotation with the partial sum to be Fisher's noncentral hypergeometric. `Sum.xorLaw` is Proposition 5, which treats the overlap of two summands as hypergeometric given their weights. The printed Proposition 2 sums over even $i\ge1$. This drops the $i=0$ term and gives a zero denominator at the second rotation (`literal-D₀`). The module uses the sum from $i=0$, which the proof of Proposition 2 requires.

[ProductCounterexamples.agda](src/HQC/ProductCounterexamples.agda) compares the model with exact laws for $x,r_1,r_2,y$ independent and uniform among weight-2 words. Exact values are counts over all tuples, checked by evaluation.

| $p$ | Exact | Model | Agda |
|---|---|---|---|
| 5 | $\lvert x\cdot r_1\rvert\in\{2,4\}$, each with probability $1/2$ | $\Pr[\lvert x\cdot r_1\rvert=0]=1/46$ | `exact-5`, `model-5`, `overlap-5` |
| 7 | only 21 of the 35 weight-4 words occur as $x\cdot r_1$ | — | `not-exchangeable` |
| 7 | $\Pr[\lvert x\cdot r_1+r_2\cdot y\rvert=0]=5145/194481=5/189$ | $17/945$ from Proposition 5 with the exact law of $\lvert x\cdot r_1\rvert$ | `exact-sum-7-0`, …, `proposition-5-7` |

At $p=5$ the model's mass at weight 0 is Proposition 3's $\rho(2,2)$ after one rotation: it gives positive probability to an overlap of 2 between $r_1$ and a distinct rotation of $r_1$. That overlap never occurs, since then $x\cdot r_1=0$, which `prime-product-weight` excludes for every prime $p$. At $p=7$ the law of $x\cdot r_1$ is not uniform given its weight. So the hypergeometric overlap in Proposition 5 fails even with the exact weight law as input.

These examples concern the model's exactness at small lengths. They do not estimate its error at HQC parameters or its effect on decryption-failure estimates.

## Counterexamples to propositions of ePrint 2025/2259

[Model2.agda](src/HQC/Model2.agda) defines Model 2 of Bitzer et al., [ePrint 2025/2259](https://eprint.iacr.org/2025/2259) (EUROCRYPT 2026), §3.1, by enumeration. It is the model, not the law of actual cyclic products.

[Model2Weights.agda](src/HQC/Model2Weights.agda) proves `weight-law`, the counting identity behind Eq. (5) of the paper and Eq. (8) of the [HQC specification v5.1](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf). Let $H(z)=\sum_j h(j)z^j$ have even and odd parts $E$ and $O$. Then the total mass of coordinate vectors with sum $s$ and exactly $m$ odd coordinates is $[z^su^m](E(z)+uO(z))^n$. It is `Coding.BlockFailure.block-shells` with each coordinate a block of values and odd values counted as failures. The binomial theorem then gives $\binom nm[z^s]E^{n-m}O^m$; that step is not formalized. [Model2WeightExamples.agda](src/HQC/Model2WeightExamples.agda) checks the identity against the enumeration in `Model2` at $n=5$, $|x|=|r|=2$.

[CompressionCounterexamples.agda](src/HQC/CompressionCounterexamples.agda) gives exact small counterexamples to three statements of that paper. The decoders are translation invariant, as in the paper's §2. `transversal` and `nearest` check, over all words, that each is a nearest-codeword decoder. All codes are duplicated first-order Reed–Muller codes.

| Statement | Counterexample | Agda |
|---|---|---|
| Proposition 2 | Inner code $\{00,11\}$, three blocks, $t_{RS}=1$, $w=0$. The bounds $\Gamma^{lb}$ (exact correctable counts) and $\Gamma^{ub}(w)=\binom2w$ satisfy the hypotheses, but Equation (7) gives $4>1=\lvert S_0\rvert$. With complementary counts, as in the proof, it is exact. | `Proposition2.independent`, `complementary` |
| Proposition 3 | $\{0000,1100,0011,1111\}$ with even-weight quantizer, $w=0$: failure probability $1/2$, right-hand side $1/4$. The single tie is broken towards the wrong codeword. | `Proposition3.failure`, `bound` |
| Proposition 6 | Model 2 with $n=3$, $\omega=\omega_r=1$; code and quantizer $\{000,111\}$; $w_{\max}=2$. The DFR is $11/18$; the bound evaluated at weight $w_{\max}$ is $7/27$. The maximum over admitted weights, $20/27$, is a valid bound. | `Proposition6.actual`, `shell-risks` |

The examples refute the statements in the generality in which they are made. They do not test the paper's numerical DFR estimates for its parameter sets.

## Executable implementation

[Implementation.agda](src/HQC/Implementation.agda) is an executable HQC KEM written after the reference code (v5.1.0). SHAKE256, SHA3-256 and SHA3-512 are module parameters. It reuses `SaltedKEM.Transform` (encapsulation, decapsulation with implicit rejection) and the concatenated code. [ImplementationLevels.agda](src/HQC/ImplementationLevels.agda) instantiates it for HQC-1/3/5 with the key-generation fuel of `KeygenSampler`.

Each part of the implementation is proved equal to a specification:

| Reference function | Executable | Specification | Theorem |
| --- | --- | --- | --- |
| `vect_generate_random_support1` (y, then x) | `support1`, `keypair` | `KeygenSampler.Candidates.keygen` (`RejectionSampling.Sampler.run`) | `ImplementationSamplers.Keygen.keypair-spec` |
| `barrett_reduce` | `_%_` | `Barrett.barrett` | `ImplementationBarrett.Level.candidates` |
| `vect_generate_random_support2` | `support2` | `FloydLemire.sample` | `ImplementationSamplers.Encryption.support2-spec` |
| sampler outputs | lists of positions | membership words | `ImplementationSupports` (`keypair-supports`; `support2-supports` from `FloydSupport.support-distinct`, `support-range`; `expand-member`) |
| `vect_mul` | `multiply` (rotations) | `Sparse.multiplyAt`, `PKE.Core._⋆_` | `ImplementationCorrect.multiply-spec`, `ImplementationPKE.product-spec` |
| code word layout | `toWire`, `fromWire` | `Concatenated.Family.wire` with `wireBit` | `ImplementationWire.Layout` (`toWire-spec`, `fromWire-spec`, `fromWire-toWire`) |
| `hqc_*_to_string`, `_from_string` | `bytes`, `serialize`, `parse`, `publicKey`, `parsePublic` | `Serialization.Layout` | `ImplementationEncoding.SpecLayout` (`bytes-serialize`, `take-parse`), `LayoutProperties` (`parse-serialize`, `parsePublic-publicKey`, `serialize-parse`) |
| ciphertext comparison | `equal` | `_≡_` | `Implementation.Level.same`, `sound` |
| `hqc_pke_decrypt` ∘ `hqc_pke_encrypt` | `decrypt`, `encrypt` | `PKE.Core.unmask`, `encryptWord`, `residual` | `ImplementationPKE.Words′.decrypt-spec`, `decrypt-noise` |

[ImplementationEndToEnd.agda](src/HQC/ImplementationEndToEnd.agda) composes these. `keygen-correct`: when `keygenPKE` returns (ek, y), the executable key pair (y, x) is the one `keypair-spec` relates to the specification sampler, and for every message m and seed θ, `decrypt y (encrypt ek m θ)` equals `decode (encode m ⊕ noise X Y R₁ R₂ E)`. Here X, Y, R₁, R₂ and E are the words of the sampled supports. So the executable decrypts correctly exactly when the specification decoder corrects the noise. Then the conditional failure bounds of [KeyFailure.agda](src/HQC/KeyFailure.agda) apply. [ImplementationEndToEndLevels.agda](src/HQC/ImplementationEndToEndLevels.agda) checks the parameter conditions for HQC-1/3/5.

Assumptions of the end-to-end theorem: SHAKE256 returns the requested number of bytes, and SHA3-512 returns 64 bytes. Results about distributions additionally assume that the hash outputs are uniform and independent. Key generation that runs out of fuel returns `nothing`; `KeygenSampler.hqc1/3/5-fuel` bound the probability. No theorem here proves unconditional decryption correctness, a numerical failure rate, IND-CCA security or constant-time execution.

Malformed ciphertexts ([ImplementationRejection.agda](src/HQC/ImplementationRejection.agda)): re-encryption always gives a canonical string of |u| + |v| bytes (`encrypt-canonical`, `encrypt-length`). So a body of another length (`rejects-length`), a body with a nonzero padding bit (`rejects-noncanonical`), and any body that no message and coins produce (`Implementation.Level.rejects-outside`) decapsulate to the implicit-rejection key.

The JavaScript backend evaluates strictly, which requires the following forms. A list type of its own (`Seq`) avoids array copies. `with` replaces `if_then_else_`, which evaluates both branches. `deduplicate′` and `value` avoid duplicated `where`/`let` computations, and Boolean comparisons replace standard-library decision procedures. Each is definitional or proved equal to the form it replaces (`deduplicate′-spec`, `value-number`, `sameBits-sound`).

## Verification

```sh
agda src/HQC/Everything.agda
```

checks all modules (`--safe`; components without integer or ring imports use `--cubical-compatible`, the rest `--without-K`). From scratch with prebuilt standard-library interfaces this took 10 min 24 s on Agda 2.9.0; the dependency libraries must be registered as above.

[tests/reference.mjs](tests/reference.mjs) compares the Agda JavaScript backend with the reference implementation's test vectors:

```sh
for entry in src/HQC/Parameters.agda src/HQC/Sparse.agda; do
  agda --js --js-es6 --js-optimize --no-main --compile-dir=build/js "$entry"
done
node tests/reference.mjs build/js "$HQC_REF" all 100
```

where `HQC_REF` is a checkout of the [v5.1.0 tag](https://gitlab.com/pqc-hqc/hqc/-/tree/v5.1.0). It matched all 2,400 published Reed–Solomon vectors (800 per level) and three expanded PKE traces. Compile [ImplementationLevels.agda](src/HQC/ImplementationLevels.agda) as above and run

```sh
ulimit -s unlimited
node --stack-size=500000 --max-semi-space-size=256 tests/kem.mjs build/js "$HQC_REF" all 100 10
```

The script supplies only SHAKE256, SHA3-256, SHA3-512 and the NIST DRBG that produces seeds, messages and salts; everything else runs in the compiled Agda KEM. For each known-answer vector (`kats/ref/hqc-*/PQCkemKAT_32.rsp`) it checks the public key, secret key, ciphertext and shared secret, and that decapsulation returns the shared secret. For the first 10 vectors per level it also checks that decapsulation returns the implicit-rejection key for a ciphertext with a padding bit flipped, with a bit of v flipped, and one byte too short or too long.

These comparisons are regression tests; the theorems above do not depend on them.

## Provenance

| Modules | Source |
|---|---|
| `HQC.WindowConventions` | Quest 30 `Spectral/ReedSolomon.agda` | Imports `Fourier.Vandermonde` and `Polynomial.Newton` from the libraries. |
| `HQC.Byte`, `HQC.ByteLaws`, `HQC.Field`, `HQC.SyndromeDecoder`, `HQC.KeyEquation`, `HQC.SyndromeColumns`, `HQC.Magnitudes`, `HQC.MinimumDistance` | Quest 28 `HQC/`, unchanged. |
| `HQC.ReedSolomon` | Quest 28 | Newton interpolation and `eval-append` from agda-polynomial-algebra instead of Quest 26 `PolynomialCRT.Newton` and `Shared.VectorPolynomial`. |
| `HQC.PolynomialDivision`, `HQC.PolynomialAction`, `HQC.PolynomialEuclid`, `HQC.TruncatedSeries`, `HQC.Forney`, `HQC.Evaluator`, `HQC.GeometricLocator`, `HQC.OneError`, `HQC.BMRecurrence`, `HQC.BMRegisters`, `HQC.BMInvariant`, `HQC.ErrorSupport`, `HQC.LocatedDecoder`, `HQC.EuclideanKeyEquation`, `HQC.DecodingExamples` | Quest 28, unchanged. |
| `HQC.ReedMuller`, `HQC.Radius` | Quest 28, unchanged. |
| `HQC.Walsh` | Quest 28 | The butterfly `forward` is defined on `ℤ × ℤ` instead of importing Quest 26 `Quadratic` and `Shared.Butterfly`. |
| `HQC.BMLocator` | Quest 28 | Newton interpolation from agda-polynomial-algebra. |
| `HQC.Sparse`, `HQC.PKE`, `HQC.Concatenated`, `HQC.Failure`, `HQC.SaltedKEM`, `HQC.Parameters`, `HQC.OuterGuarantees`, `HQC.DecodingParameters`, `HQC.Examples`, `HQC.InterpolationExamples`, `tests/reference.mjs` | Quest 28 | Binary words, commuting shifts, cyclic groups and finite sums from agda-coding-theory and agda-finite-fourier instead of Quest 26 copies. |
| `HQC.Moments`, `HQC.SymbolDistance` | Quest 28 | `weight`, `miss`, `distance`, `triangle`, `unique` and `certified` replaced by agda-coding-theory. |

Specification, reference code and research sources are listed in [docs/sources.md](docs/sources.md). Quest 28 is the latest archived HQC development. It is cumulative over Quest 27, whose archive was not recovered; Quest 30 contains ten of its modules unchanged.
