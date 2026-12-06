# Counting HQC error differences

How many distinct differences can arise from two HQC error words? Each error
is determined by two secret words of weight `w` and three ephemeral or error
words of weight `wr`. A pair of errors therefore uses four words of weight
`w` and six of weight `wr`. Some choices may give the same difference, so
the number of distinct differences is at most

```text
C(n,w)^4 · C(n,wr)^6.
```

`HQC.DifferenceCount.difference` computes the XOR of two unprojected noise
words using the existing HQC noise definition. `image` decides whether a
word is produced by a valid component tuple; `covered` and `complete` show
both directions of that interpretation. `lemma-4-count` proves the bound
above. It uses finite tuple image counting, then the existing fixed-weight
binomial count for each component. The
[length-one example](../src/HQC/DifferenceCountExample.agda) checks that
zero-weight components give exactly one difference.

This formalizes the component-count step of Lemma 4 of
[*HQC Beyond the BSC*](https://eprint.iacr.org/2025/648). It does not prove
the subsequent logarithmic dimension estimate or a numerical decoding
failure rate. The search defining `image` is finite and can be expensive;
the theorem makes no efficiency claim.

If the two errors use the same secret words, only two secret choices and
six ephemeral or error choices are needed. `HQC.SameKeyDifferenceCount`
constructs this image and proves the preliminary bound
`C(n,w)^2 · C(n,wr)^6`. Its `contained` theorem proves that every such
difference also belongs to the unrestricted image. The
[example](../src/HQC/SameKeyDifferenceExample.agda) checks both membership
and inclusion for zero-weight words of length one.

For fixed secret words, `HQC.PKE.Core.noise-add` proves that XORing two
noise words equals applying the noise map to the three pairwise XORs of
their ephemeral and error inputs. `SameKeyDifferenceCount.factorization`
specializes this identity to the vector enumeration above. Each pairwise
XOR belongs to a shell of weight `2j` with `j ≤ wr`. Consequently,
`HQC.SameKeyShellCount.theorem-1-count` proves the sharper bound
`C(n,w)^2 · (Σ_{j=0}^{wr} C(n,2j))^3` for the actual same-key difference
image. It constructs a five-component shell image, proves that every actual
difference belongs to it, and counts the image by its valid inputs. The
[length-one example](../src/HQC/SameKeyShellExample.agda) instantiates the
bound. The logarithmic dimension estimate remains separate.

`HQC.KnownKeyGilbert` uses that difference set as the forbidden set in the
constructive Gilbert scan. Given one secret word of weight `w` and one
error word of weight `wr`, it constructs a binary linear code and proves

```text
2^n ≤ |C| · C(n,w)^2 · (Σ_{j=0}^{wr} C(n,2j))^3.
```

The supplied words witness that the relevant sets are nonempty.
`HQC.KnownKeyGilbertBound` constructs them from the natural assumptions
`w ≤ n` and `wr ≤ n`, so callers need not supply words. The theorem
`unique-correction` proves uniqueness for each known pair of secret words
and each pair of valid HQC errors. The
[length-one instance](../src/HQC/KnownKeyGilbertExample.agda) checks the
construction and theorem. The scan is finite; no efficiency guarantee for
the construction or decoding algorithm follows.

`HQC.AllKeysGilbert` instead forbids differences between errors from any
two valid secret keys. Under `w ≤ n` and `wr ≤ n`, it constructs a binary
linear code with `2^n ≤ |C| C(n,w)^4 C(n,wr)^6` and proves unique correction
without requiring the decoder to know the key. It uses the same Gilbert
adapter and the unrestricted difference count. The
[length-one instance](../src/HQC/AllKeysGilbertExample.agda) checks both
the size and uniqueness statements. The logarithmic estimate in Lemma 4
and an efficient decoder remain separate.
