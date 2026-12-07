# Joint cost moments

Suppose a block contributes one unit when event A occurs and another when
B occurs. The total cost is the number of true events in the concatenated
families A and B. These events may overlap and need not be independent.
For example, one block with A and B both true has cost two.

`HQC.JointCostMoments.gated-cost-moment` applies the finite factorial-moment
identity to these two event families. It expresses the gated weighted sum
of `choose(cost, k)` as a positive sum of joint event counts. The gate can
represent a good-key condition. `gated-cost-bound` combines this identity
with the division-free factorial Markov inequality.

The joint sum is indexed by subsets of the concatenated event families.
It has not been regrouped into the smaller disjoint-block mixed sums, and
no numerical bound on these joint events follows from the identity. The
existing hard-decision decoder and an alternative threshold receiver require
separate event and implementation arguments.

A pointwise shell envelope can replace each event indicator. For a block of
weight `u`, `HQC.ShellCapMajorant.majorant` is one above a cutoff and counts
qualifying balanced rivals below it. `pointwise` proves domination if every
event is witnessed by a balanced rival or by an all-ones rival whose
threshold is at least the cutoff. These are deterministic hypotheses; no
uniformity within a weight shell is assumed.

`HQC.ShellCostBound.hard-bound` transfers this envelope to the existing
hard-decision joint factorial sum. `bound` does the same for two event
families and an optional gate. In both cases the remaining expectation is
under the original finite weighted law. The theorems do not supply the
Reed–Muller rival classification or a numerical estimate of that expectation.

`HQC.ReedMullerShellMajorant` instantiates the envelope with the existing
254 balanced Reed–Muller competitors and their actual overlap tests. Its
`hard-bound` and `cost-bound` apply to any finite weighted noise law. Their
left sides use the explicitly defined rival event; connecting that event to
an executable decoder's unsafe predicate remains a separate proof.

`HQC.ReedMullerShellHistogram.shell-total-balanced` computes the proxy sum
on a complete weight shell. Above the cutoff it is the shell cardinality;
below the cutoff it is 254 times the balanced-rival overlap histogram. Thus
dividing by the shell cardinality gives the uniform-shell proxy mean. This
is a reference calculation and does not assert uniformity for cyclic noise.

`HQC.WorstShellBound.Family.Code.Trials.bound` composes the envelope with
the existing fixed-message failure theorem for the original decoder. Its
rival-coverage premise is explicit, and the same joint-proxy expectation
bounds every message. The premise and a numerical bound for the actual
noise law remain to be established for HQC parameters.

`HQC.UnsafeRival.Block.rival` gives the next step for the original decoder:
if some sent symbol decodes incorrectly for a noise block, a nonzero
difference codeword is at least as close to that block as the zero
codeword. The proof uses the checked nearest-decoder property and code
translation; ties are included.

`HQC.UnsafeShellCoverage.coverage` completes the rival-coverage step for
the original repeated RM decoder. Every unsafe block has either weight at
least `64r` or overlap at least `32r` with one of the listed balanced
rivals. The proof covers ties and is independent of the noise distribution.

With an explicit crossing inequality, `shell-total-cap` identifies that
sum with the minimum of the shell size and the 254-rival count. The
crossing itself must be supplied or certified for the chosen parameters.

`HQC.WorstShellRM.Family.Code.Listed.Trials.bound` combines this coverage
with the original decoder's fixed-message theorem and the concrete rival
list. The same shell-proxy moment bounds every message. It holds for any
finite weighted noise law; a useful numerical estimate for actual correlated
noise is still required.
