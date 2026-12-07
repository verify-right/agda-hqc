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
