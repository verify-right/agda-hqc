# A coordinate of fixed-weight HQC noise

For independently enumerated fixed-weight words `x, r₂, y, r₁, e`, consider
one coordinate of `x·r₂ XOR y·r₁ XOR e`. The character of a bit is `1`
for zero and `−1` for one. The character sum over all five source words
therefore measures the number of zero outcomes minus the number of one
outcomes.

`CoordinateFiveSource.five-source-character` factors that sum into the
characters of the two product terms and the unrotated error. The product
factors reuse `NoiseMoments.term-single`, which already averages over the
fixed-weight secret and ephemeral words. For an error of weight `r+1`, the
number containing a selected coordinate is `C(n−1,r)`; this gives the
error factor `C(n,r+1) − 2 C(n−1,r)`. The example with one coordinate
checks a deterministic one.

The result concerns the independent fixed-weight sources in [ePrint
2026/461, Lemma 2](https://eprint.iacr.org/2026/461). It is an integer
signed-count identity. Normalizing it to a probability and deriving the
paper's monotonicity claims require further arguments. It makes no claim
that distinct noise coordinates are independent.

`actual-length` counts the five-source sample as the product of its five
binomial shell sizes. `five-source-count` states that the signed count plus
twice the number of one-coordinates equals that total. The identity requires
no division and remains valid if a weight describes an empty shell. To read
it as a probability, the total sample count must be nonzero.

`UniformSample` constructs a normalized uniform distribution on the five
source lists when each requested weight is at most `n` and the error weight
is positive. `probability-count` proves that its coordinate probability
multiplied by the product of the five shell sizes is the number of
one-coordinate outcomes. In the one-coordinate example that probability is
one. Combining this rational identity with the integer character formula
requires an integer-to-rational arithmetic bridge.

`error-scaled-bias` connects the error factor to the form used by the
monotonicity theorem: when `2w ≤ n`, multiplying its character by `n` gives
`(n − 2w) C(n,w)`. The proof uses binomial absorption and keeps the
nonnegativity condition needed for natural subtraction explicit.

`scaled-character-bias` also identifies the complete five-source character
with the numerator used in `ParityBias.theorem-6`, after multiplying by `n`.
The two product-character biases must be nonnegative and `2w ≤ n`; the two
secret shell sizes and the error shell size remain as multiplicative factors.
The statement is an exact integer count and does not itself prove a
probability comparison between different values of `n`.

`scaled-count-bias` turns the character identity into an equality of natural
numbers: the composite bias numerator times the two secret shell sizes and
error shell size, plus `2n` times the one-coordinate count, equals `n` times
the total sample size. It uses the same explicit nonnegativity conditions.
`NormalizedBias.probability-bias` transports the natural count identity to
the actual normalized rational law. It clears the sample-size denominator
and retains the same weight and nonnegativity hypotheses.
`NormalizedBias.normalized-bias` cancels the positive shell factor and proves
`numerator + 2p·denominator = denominator` over the rationals. The numerator
and denominator are exactly those in `ParityBias.theorem-6`; the shell
validity and nonnegative-bias assumptions remain explicit.

`CoordinateMonotonicity.Result.decreasing` proves the one-coordinate
probability decreases when `n` increases by one. It assumes all five weights
are valid, the four product-source weights are positive, and
`2a₁b₁ < n`, `2a₂b₂ < n`, `2w < n` for the two product terms and error
weight `w`. It composes the normalized identity with the guarded
cross-product theorem. The coordinates chosen at the two lengths may differ.
This is a one-coordinate statement; it does not establish a block decoding
failure rate or independence of coordinates.

`CoordinateRedistribution.Result.decreasing` proves one redistribution step
for the same normalized law. With equal secret weights `A`, equal product
weights `B ≥ 2`, and positive error weight `W`, it compares `(B,W)` with
`(B−1,W+2)`. It requires `2AB < n`, `2(W+2) ≤ n`, and the polynomial
guard stated by `Probability.Redistribution.step`. These conditions imply
the shell-validity and bias-nonnegativity premises used by the probability
identity. The guard remains an assumption; the theorem does not prove that
the paper's stated hypotheses imply it or that a full sequence of steps is
valid.
`CoordinateRedistributionChecked.Result.decreasing` accepts the existing
Boolean arithmetic certificate directly and derives the probability
comparison. This connects the certificate to the normalized law; relating
its intermediate weights to a complete redistribution sequence remains a
separate step.
`probability-proof-independent` shows that changing only the proofs of the
weight bounds leaves the normalized coordinate probability equal. This lets
successive comparisons use different proofs of the same bounds.
`CoordinateRedistributionChecked.TwoSteps.decreasing-two` composes two
certified steps. It proves equality of the intermediate probability using
proof independence and the weight arithmetic. Its additional condition
`3 ≤ wr − δ` ensures the truncated weights line up.

`CoordinateRedistributionChecked.Paths` composes any nonempty finite path
of certified steps at a fixed coordinate. Each transition requires the
checked arithmetic conditions and enough remaining product weight to align
successive models. `build` constructs such a path from indexed certificates;
`decreasing-path` proves its final probability is strictly below its initial
probability. The polynomial guard is still a hypothesis at each step.

`CoordinateRedistributionParameters` constructs certified paths for the
three parameter sets checked by `Redistribution.hqc-128`, `hqc-192`, and
`hqc-256`: respectively 9, 14 and 18 steps. The paths include the arithmetic
alignment proofs and reuse the checked guards. The generic `decreasing-path`
theorem applies to any such path; specializing its final probability
expression at these large lengths may require substantial normalization.
