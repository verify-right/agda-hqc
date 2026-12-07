# Counting a fixed-weight XOR error

Fix a binary word `base`. To change it with a flip set of size `f`, let
`y` be the number of flipped one bits. The output weight `out` satisfies
`out + 2y = weight(base) + f`. There are
`choose(weight(base), y) * choose(zeros(base), f - y)` flip sets with that
value of `y`.

`HQC.FinalNoiseShell.kernel-count` sums these counts to give the exact
number of flip sets of size `f` producing each output weight. It reuses
`Probability.FixedWeight.overlap-law` and `Probability.WordMoments.xor-weight`.
The theorem is a single-region count. Applying it jointly to disjoint
regions while enforcing the global fixed weight requires an additional
coefficient-convolution argument.

`region-after-flips` gives the same relation inside any chosen coordinate
region. It uses a single shared flip word, so the statement preserves the
dependence between regions.
