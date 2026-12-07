# The half-distance boundary

For a repeated RM(1,7) code, every nonconstant codeword has weight `64r`.
A codeword with support `C` competes with zero on an error support `E` when
`2|C ∩ E| ≥ 64r`. At error weight `|E| = 32r`, the overlap is at most
`|E|`, so competition forces `|C ∩ E| = |E|`. Thus `E ⊆ C`, and the
competitor ties zero rather than being strictly closer.

`HQC.ReedMullerLowWeight.boundary-overlap`, `boundary-contained`, and
`boundary-no-strict` prove these statements for every `r`. The containment
proof uses the general finite-set test in `Probability.JointInclusion`.
`HQC.ReedMullerBoundaryExample` checks a 128-coordinate example with a
32-position error support contained in a 64-position support.

This is one step in checking the first nonzero branch of Equation (10) of
[ePrint 2026/461](https://eprint.iacr.org/2026/461). It does not by itself
count the error supports contained in multiple codewords or establish the
paper's failure probability.

If two competing supports intersect in `32r` positions, they both contain
the error support and the three sets have equal weight. Therefore the
error support equals their intersection. This pointwise statement is
`boundary-pair-intersection`; `support-intersection` proves its finite-set
argument independently of the code.

For nonconstant codewords with distinct slopes, the existing
`overlap-codewords` theorem gives intersection weight `32r`.
`boundary-nonparallel-pair` combines it with the pointwise result, so any
boundary error on which both codewords compete is their intersection.

Two affine codewords also determine a third: the complement of their sum
contains their common support. `affine-third-support` proves this using
linearity and complementation. `boundary-third-competes` shows that this
third word also competes on a boundary error determined by two nonparallel
competitors. The statement does not yet count all competing words.

For `r > 0`, `boundary-third-slope` proves the converse for any third
competing codeword with a nonzero slope distinct from the first two: its
slope is their XOR. It uses `independent-exclusive`, which rules out three
independent competing slopes below weight `40r`. Complementary phases and
the total number of distinct intersections still require counting.

`boundary-unique-phase` proves that, for `r > 0`, two competing codewords
with the same slope have the same phase. It applies the complementary-pair
exclusion at weight `32r`.

`boundary-competitor-classification` combines these results: given two
competing codewords with distinct nonzero slopes, every competing
nonconstant codeword is one of those two or the complement of their sum.
The theorem assumes `r > 0` and makes no counting claim about how many
error supports arise.
