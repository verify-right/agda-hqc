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
