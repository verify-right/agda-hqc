# Finite convolution and recurrences

For a coefficient vector `p`, `conv p y` applies a causal convolution to
the stream `y`. For example, `[a,b]` produces `a·y₀` at position zero and
`a·y₁ + b·y₀` at position one. Applying `[c,d]` first or second gives the
same result: distributivity and commutativity rearrange the same finite
products.

`HQC.TruncatedSeriesCommutation.conv-commute` proves this for all finite
coefficient vectors over the HQC field. Its induction uses the existing
linearity and delay laws. `HQC.BMFiniteConvolution.pair-commute` transfers
the result to bounded coefficient streams, and `pair-zero-on` shows that a
coefficient vanishes when each term in its finite sum is zero.

These identities support the Berlekamp–Massey recurrence invariant. They
are algebraic facts about the model; they do not establish that a syndrome
stream has a short recurrence or that a decoder meets a failure bound. For
background on recurrence synthesis, see Massey, “Shift-Register Synthesis
and BCH Decoding,” [IEEE Transactions on Information Theory, 1969](https://doi.org/10.1109/TIT.1969.1054260).

`BMFiniteConvolution.finite-fit` proves the finite-prefix degree step.
Suppose a normalized recurrence of degree at most `t` vanishes from `t`
through the end of the input, while a candidate of degree at most `d` has
already vanished from `d` up to position `m`. If `d + b = m + 1` and the
current discrepancy is nonzero, then `b ≤ t`. Otherwise `d + t ≤ m`;
commuting the two convolutions makes every term vanish and contradicts
the discrepancy. The reference recurrence need only hold on the specified
finite prefix.

`HQC.BMInvariant.Finite` applies this fit lemma to the existing
Berlekamp–Massey walk. If a normalized coefficient stream of degree at
most `t` satisfies the recurrence from `t` to the end of the input, the
executable locator is normalized and satisfies every recurrence row in
that interval (`locator-normalized` and `locator-recurrence`). The
reference recurrence need not hold beyond the input. The older
`Sequence.solve` interface still supplies the original error-node argument,
and `HQC.BMLocator.Pattern.locator-correct` continues to check.

`HQC.BMFiniteExample` runs the locator on four zero syndromes with capacity
one and checks the resulting register and recurrence. This example does
not cover arbitrary syndromes; the invariant supplies that guarantee under
the stated recurrence hypothesis.

`HQC.BMNoRoot.no-root-causal` concerns a different case: `t + 1` distinct
nonzero error nodes with nonzero magnitudes, and a normalized register of
length `t + 1` satisfying the `t` required recurrence rows. Its reciprocal
polynomial is nonzero at every error node. If it vanished at one node,
the weighted evaluation vector would have at most `t` nonzero entries;
the existing sparse-moment theorem would force it to vanish at every
node. Newton interpolation would then force every reciprocal coefficient
to zero, contradicting its leading coefficient one.

`HQC.BMReciprocal.reciprocal-eval` relates this reciprocal to the
register evaluated at the inverse node. `BMNoRoot.correct-symbol-unchanged`
therefore proves that the executable correction step leaves each active
error symbol unchanged, for any numerator and derivative registers.
Existence of the short recurrence and its connection to message failure
remain separate obligations.

`HQC.BMFiniteFailure.Case.unchanged` combines the finite invariant and
this root test for the actual locator computed from `2t` syndromes. Its
hypotheses include a normalized recurrence of degree at most `t` on the
last `t` rows. It proves that the symbol-correction step leaves each of
`t+1` active error positions unchanged. Establishing that such a recurrence
exists and identifying an erroneous systematic position remain necessary
before deriving message failure.
`Case.repair-fails` further shows that repair cannot equal the expected
message if such a node is a systematic position whose input symbol differs
from the expected one. The result concerns the repair branch and retains
the explicit recurrence and node-position hypotheses.

For interpolation nodes with invertible pairwise differences,
`HQC.BMInterpolationWeights.Leading.lower` and `top` give the standard
leading-coefficient identity using the leading coefficients of the Newton
cardinal polynomials as weights. In particular, the weights annihilate
powers below degree `t` and give one at degree `t`. These statements use
`Polynomial.Newton.at-nodes` and `recover`; the connection to the product
formula for barycentric denominators remains separate. See the discussion
of Lagrange cardinal polynomials in [UCLA interpolation notes](https://math.ucla.edu/~njhu/notes/na/interp/polyinterp/).

`HQC.BMBarycentric.Construction` interpolates the value
`weightᵢ/(eᵢ βᵢ)` at each node, where `weightᵢ` is the leading coefficient
of its cardinal polynomial. The resulting polynomial satisfies the first
`t` forward syndrome recurrence equations. If its leading coefficient is
nonzero, `normalized` makes it monic without changing those equations.

`HQC.BMBarycentricFailure.Case.Sufficient.repair-fails` composes that
construction with the executable BM proof. If the interpolation leading
coefficient is nonzero and an active node is a wrong systematic coordinate,
repair differs from the expected message. The node, error and coefficient
hypotheses are explicit; this is a deterministic statement.

`HQC.BMBarycentricPivot.Weights.nonzero` proves every cardinal weight is
nonzero using sparse moment recovery. With one error magnitude singled out
as the first vector entry, `First.unique` proves that at most one nonzero
pivot magnitude makes the interpolant's leading coefficient zero while all
other magnitudes remain fixed. `BMBarycentricFailure.Case.nonzero-window`
excludes an all-zero syndrome when the window contains at least `t+1`
checks.

`HQC.BMBarycentricProduct.At.weight-is-inverse` identifies each cardinal
weight with the inverse of the product of its differences from the other
nodes. `Exact.lower` and `Exact.top` give the Lagrange power-sum identities
in this explicit product form.

`HQC.BMBarycentricExplicit.Construction.value` and `leading` express the
interpolant and its leading coefficient using the product-of-gaps
denominators. These are the barycentric values used in the recurrence
construction.

For a fixed choice of all other blocks, suppose at least `L` candidate pivot
words decode wrongly. If every excluded candidate has the same output error
and at most `A` candidates produce that error, at least `L ∸ A` candidates
remain. `HQC.Model2PivotCount.admissible` proves this finite counting step
by splitting the wrong candidates into excluded and remaining words. It
assumes the excluded words lie in a bounded fibre; connecting that assumption
to the pivot uniqueness theorem and summing over block profiles are separate
proof obligations. No independence of the excluded event is required.

`HQC.Model2PivotCount.admissible-unique` handles an unknown exceptional
magnitude by searching the candidate list. If it finds an exception, the
unique-output hypothesis places all exceptions in that output fibre; if it
finds none, no candidates are excluded. `Barycentric.count-pivots` supplies
the uniqueness hypothesis from the barycentric construction. Its fibre
bound counts only wrong candidates. `contexts` sums such bounds over the
choices made outside the pivot block; the exceptional magnitude may change
with those choices.

For candidates with nonzero error magnitude, `concrete-pivots` uses the
actual Boolean zero test on the barycentric coefficient. A passing test
supplies the nonzero-coefficient hypothesis of `ActualChoose.choose-fails`.
The latter still requires the stated syndrome correspondence and a wrong
systematic coordinate; it is not a claim about a different implementation.
