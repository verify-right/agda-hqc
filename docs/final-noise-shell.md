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

A colour can represent a selected region together with the base bit value;
include the unselected coordinates as colours too. For one shared error
vector, `HQC.FinalNoiseProfile.weight-profile` proves that its colour counts
sum to its total weight. `shell-profile-count` combines this fact with
`Probability.Colours.colours`: a profile whose counts sum to the required
error weight has exactly the product of its binomial counts, and any other
profile has count zero. Thus regional error counts are coupled by the common
weight constraint. Summing these counts over profiles and relating them to
local XOR-weight kernels are separate steps.

`HQC.FinalNoiseRegionEvents.Joint.exact` gives an exact count for simultaneous
regional weight thresholds after XOR with one fixed-weight error vector. Its
colouring must refine each region and base-bit partition, and must classify
all coordinates. The theorem sums the compatible colour profiles; it does
not require the regions to be independent or even disjoint. The current
profile enumeration is finite and constructive, but is not an efficient
numerical algorithm for HQC parameters. `HQC.FinalNoiseRegionColour.Disjoint` constructs the required colouring
from an owner map, with owner zero representing the complement. Optimizing
the sum and averaging over the cyclic-product base remain separate steps.

`Joint.weighted-exact` extends the same sum to any natural-valued observable
of the regional XOR weights. The observable must respect pointwise equality
of the weight vectors. This covers products of profile-determined regional
bounds, provided the colouring refines every region they inspect. The
colouring for disjoint regions does not by itself refine overlapping rival
supports; those need a common refinement before applying the theorem.
