# Endpoint counts for cyclic unit shifts

Place three ones and three zeros around a cycle of length six. For a shift
`d`, call position `t` an endpoint when the bit at `t` is one and the bit at
`t + d` is zero. How many weight-three words have exactly one endpoint for
shift five?

Shift five is multiplication by `−1` modulo six, and is its own inverse:
`5·5 ≡ 1 (mod 6)`. Relabel every position `t` as `5t`. This is a permutation,
and it turns a step of one into a step of five. It preserves the weight of
each word, so the endpoint distribution at shift five is the same as for
ordinary adjacent positions. Exactly six weight-three words have one endpoint:
the six rotations of three consecutive ones. [PairUnitExample.agda](../src/HQC/PairUnitExample.agda)
checks the count and applies the general theorem.

[PairUnitLaw.agda](../src/HQC/PairUnitLaw.agda) takes a cycle of length at
least two and numbers `u, v` satisfying `vu ≡ 1 (mod n)`. Its
`ends-unit-law` proves equality of the joint laws of weight and endpoint count
for shifts `u` and `1`. For positive numbers of ones, zeros and endpoints,
`pair-unit-count` then applies the cyclic run count. The proof uses the
existing multiplier permutation and `weight = autocorrelation + endpoints`.
The earlier prime-length theorem now derives its result from this unit law:
primality supplies an inverse for each nonzero shift.

The inverse matters. On a six-cycle, shift two visits the two separate cycles
`{0,2,4}` and `{1,3,5}`; it is not a relabeling of a single six-cycle.
The unit theorem therefore does not determine the nonunit law. A decomposition
into cycles is still needed for those shifts.

Some facts hold without a unit assumption. The autocorrelation at shift zero
is the number of ones. Reversing any shift preserves autocorrelation: an
ordered pair `(t, t+d)` becomes `(t+d, t)`. The proof translates the index
around the cycle, a permutation for every shift. For the six-cycle with ones
at positions 0 and 2, both shifts 2 and 4 have autocorrelation 1. These facts
and the nonunit example are checked in
[AutocorrelationLaws.agda](../src/HQC/AutocorrelationLaws.agda) and
[PairUnitExample.agda](../src/HQC/PairUnitExample.agda). The sum of
autocorrelations over all shifts is the square of the word weight, because
each ordered pair of ones has one difference.
[AutocorrelationMass.agda](../src/HQC/AutocorrelationMass.agda) proves this
by reindexing sums and reuses the existing weight-square identity.

For an even cycle of length `2m`, shift `m` pairs opposite positions. Each
unordered pair appears in both directions, so its ordered autocorrelation is
twice the number of pairs with both endpoints marked. For example, on a
six-cycle with ones at positions 0 and 3, there is one unordered pair but the
autocorrelation is 2. [Antipodal.agda](../src/HQC/Antipodal.agda) proves this
for every positive `m`, and [AntipodalExample.agda](../src/HQC/AntipodalExample.agda)
checks the example. This distinction matches the
unit condition in Sendrier and Vasseur, [Proposition 2](https://eprint.iacr.org/2020/1232).

**Exercise.** On the six-cycle, find another unit shift and its inverse. For
shift two, draw the orbit of each position and count its distinct cycles.
