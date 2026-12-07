# Counting high autocorrelation by runs

For a binary word of weight `W`, let `A(d)` count positions where both the
bit and its shift by `d` are one. Let `E(d)` count ones whose shifted bit is
zero. Every one belongs to exactly one of these two groups, so
`A(d) = W − E(d)`.

When the word length is prime and `d` is nonzero, iterating the shift visits
all positions. In this order, `E(d)` counts the ends of the one-runs. Thus,
to count words of weight `W` with `A(d) ≥ T`, count the run classes whose
number of ends `B` satisfies `W − B ≥ T`.

`HQC.AutocorrelationTail.tail-by-runs` proves this unnormalized count
identity using `HQC.PairLaw.ends-sum`. The checked example at length seven
counts seven weight-three words with autocorrelation at least two at shift
one. The individual run classes are counted by `HQC.RunCount.run-count`;
this is a specialization of the standard circular-composition count
`n/r · C(W−1,r−1) · C(n−W−1,r−1)`. The proof in `HQC.RunCount` double-counts marked run ends.

The theorem assumes a positive prime cycle and a nonzero shift. It does not
sum over shifts, normalize the count, or certify an HQC failure rate.

`ShiftUnion.union-tail` applies the finite union bound to any supplied list
of nonzero shifts. Its right side is the list length times the single-shift
run-class tail, even if shift events overlap. The seven-position example
bounds the union for shifts one and two by `2·7=14`. Applying the theorem
to all nonzero shifts requires an exhaustive list and its nonzero proof.

`nonzero-shifts` lists every nonzero shift, `shifts-complete` proves
coverage, and `all-shifts-tail` bounds the union mass by `(n−1)` times the
single-shift tail. The length-seven example checks this specialization.
`high-correlation-in-union` connects a specific nonzero high-correlation
shift to that union event. The example uses three consecutive one-bits as
a witness at shift one.

`run-class-upper` drops the positive run-count factor from the exact
identity to obtain a division-free upper bound. For seven positions, weight
three and two runs, the exact class has 21 words and the bound is 42. This
relaxation is convenient for integer certificates but can be loose.

`HQC.ZeroRuns.zero-run-class` covers the endpoint omitted by the positive
run formula: on a prime cycle, a word with no run ends is constant, so no
word of weight strictly between zero and the cycle length has zero runs.
The proof turns zero run ends into zero adjacent changes, then uses the fact
that the unit shift generates the cycle. The length-seven example checks
the zero count for weight three.

`DivisionFree.tail-upper` sums the positive-class bounds and removes the
zero-run class for proper nonempty weights. `all-shifts-upper` combines that
sum with the union over every nonzero shift. The resulting integer bound
contains no division. It still requires a numerical comparison and
normalization before it gives a probability estimate.

`DivisionFree.upper-tail-fast` proves that the same bound can be written
with the standard library's product-based binomial coefficients. The
length-seven example computes the resulting tail as seven. The full sum
still ranges over the cycle length; evaluating it at HQC size requires
truncating zero terms and checking the numerical comparison.

`DivisionFree.fast-tail-truncate` cuts the sum at any index after which
the threshold gate is false. It proves all later terms vanish using
monotonicity of subtraction. The seven-bit example checks the truncated
sum.

`HQC.AutocorrelationCertificate.certificate` checks the integer comparison
for length 17669, weight 67, overlap threshold 25, two keys and all 17668
nonzero shifts. It checks the truncated sum and the binomial denominator.
The arithmetic certificate is not yet connected to the general counting
theorem or a normalized key distribution.

`DivisionFree.all-shifts-truncated` combines the union bound with the
truncated product-binomial sum. This is an unnormalized count bound; the
seven-bit example checks its use.

`HQC.AutocorrelationHQC1.scaled-count` combines the count bound and the
integer certificate: twice the number of weight-67 words with some
nonzero-shift overlap at least 25, multiplied by `2^128`, is strictly
less than `C(17669,67)`. The factor two is the union-bound numerator for
two keys. The statement is an integer inequality; an explicit normalized
probability theorem and a decoder-event estimate are still required.

`HQC.AutocorrelationProbability.Cycle.normalization` relates the all-shift
count to the probability under a uniformly enumerated word conditioned on
its weight. It clears the binomial denominator and explicitly requires the
conditioning event to have nonzero probability. The theorem is generic;
it is not yet a checked specialization of the two-key HQC-1 probability.

`HQC.AutocorrelationProbability.Division.count-law` gives the same
normalization using opaque names for the conditional probability and event
count. Their defining equalities remain available. This form is intended
to avoid evaluating a large finite sample space during proof conversion.

For `w ≤ n`, `Shell.shell-nonzero` proves that conditioning on weight `w`
is valid: the shell has `C(n,w) > 0` words. Consequently,
`Cycle.normalization-valid` derives the nonzero condition from the weight
bound instead of assuming it.

`HQC.AutocorrelationHQC1Probability.scaled-valid` specializes the
normalization and the integer certificate: for one uniform weight-67 key,
the probability of an overlap of at least 25 at some nonzero shift,
multiplied by `2·2^128`, is less than one. The shell's nonzero condition is
proved. The two-key union and transfer to the implementation sampler are
separate obligations; this estimate does not bound decoder failure.

`HQC.AutocorrelationHQC1Probability.PairCertificate.Pair.scaled-union`
proves the two-event union is below `2^-128` for any finite nonnegative
joint law whose two event probabilities are each at most the uniform-shell
single-key probability. It does not assume the keys are independent. The
marginal upper bounds must still be established for the chosen key sampler.

`HQC.AutocorrelationSampler.Event.Sampler.transfer` moves the two-key
exceptional-event count from the finite key-sampler candidate streams to
the uniform fixed-weight pair count. It assumes the candidate model of
`HQC.KeygenSampler`: independent uniform candidates and the stated
rejection threshold. Exhausted streams contribute zero to this count, so
an application that counts exhaustion as failure must add its separate
exhaustion bound.

`HQC.AutocorrelationHQC1Sampler.bound` composes the numerical certificate
with the finite key-sampler transfer. For any fuel, successful outputs in
which either key has overlap at least 25 at some nonzero shift occupy less
than a `2^-128` fraction of ideal uniform candidate streams. Exhausted
streams are excluded from this event. The theorem does not establish that
SHAKE output is an independent uniform candidate stream, and it does not
bound decryption failure.

`DivisionSampler.Sampler.Certified.WithFuel.combined` combines the
successful-output certificate with a separate exhaustion count. If each
uses a `2^-b` budget, their sum is below `2^{-(b-1)}`. `HQC.AutocorrelationHQC1Sampler.combined` specializes this to 2412
candidates: the sum of successful bad-key and exhausted-stream counts is
less than a `2^-127` fraction of ideal uniform candidate streams.
