# Why the HQC decoder corrects $t$ errors

The decoder in `HQC.SyndromeDecoder` never sees the error positions. It computes $2t$ syndromes, runs Berlekamp–Massey to find a polynomial whose roots reveal the positions, and applies Forney's formula for the values. This tutorial outlines the proof that it returns the transmitted message whenever at most $t$ bytes changed.

## Syndromes are moments

Let the received word be $c+e$, with $e$ nonzero at $s\le t$ positions with locators $x_1,\dots,x_s$ and values $e_1,\dots,e_s$. Codewords vanish at $\alpha^j$, so the syndromes are

$$
S_j=e(\alpha^j)=\sum_i e_i x_i^{\,j},\qquad j=1,\dots,2t .
$$

## The locator satisfies a recurrence

Let $\Lambda(X)=\prod_i (1+x_iX)=1+\lambda_1X+\dots+\lambda_sX^s$. Since $\Lambda(x_i^{-1})=0$, every window of $s+1$ consecutive syndromes satisfies

$$
S_{j}+\lambda_1S_{j-1}+\dots+\lambda_sS_{j-s}=0 .
$$

Equivalently, $\Lambda(X)\,S(X)$ has no terms in a range of degrees, where $S(X)$ is the syndrome series. `key-equation` states the exact identity $\Lambda\cdot S=\Omega$ for the evaluator $\Omega$, coefficient by coefficient. `finite-recurrence` shows that passing $s$ consecutive checks implies passing all later ones.

## Berlekamp–Massey finds $\Lambda$

Berlekamp–Massey builds the shortest recurrence for $S_1,\dots,S_{2t}$ one syndrome at a time. Two facts give correctness.

* `identify`: a normalized polynomial of degree at most $s$ passing $s$ checks equals $\Lambda$. The proof evaluates both at the $s$ points $x_i^{-1}$ and applies uniqueness of interpolation (`Polynomial.Newton.recover`).
* `locator-correct`: the implementation's state satisfies an invariant (`HQC.BMInvariant`) through every iteration. Its registers have fixed capacity $t+1$; the proof shows that the coefficients shifted out of the backup register never affect the result, which is $\Lambda$ padded with zeros.

## Forney's formula

At each position $x_i$, the error value is

$$
e_i=\frac{\Omega(x_i^{-1})}{\Lambda'(x_i^{-1})}
$$

up to the normalization used by HQC. In characteristic two the derivative keeps only odd terms (`oddTerms`). `forney` shows that the implementation's correction adds exactly $e_i$, so the error cancels.

## Putting it together

`located` combines the branches of the decoder: zero syndromes, the root search over message positions and the correction. `outer-correct` (PKE section of the README) adds `locator-correct` and concludes: for every message $m$ and received word $w$ with $d(w,\mathrm{encode}(m))\le t$, the decoder returns $m$.

## References

* E. R. Berlekamp, *Algebraic Coding Theory*, McGraw-Hill, 1968.
* J. L. Massey, [Shift-Register Synthesis and BCH Decoding](https://doi.org/10.1109/TIT.1969.1054260), IEEE Trans. Inf. Theory 15(1), 1969.
* G. D. Forney, [On Decoding BCH Codes](https://doi.org/10.1109/TIT.1965.1053825), IEEE Trans. Inf. Theory 11(4), 1965.
* M. Bras-Amorós and M. E. O'Sullivan, [The Symmetric Key Equation for Reed–Solomon Codes](https://doi.org/10.3390/sym11111357), Symmetry 11(11), 2019.
