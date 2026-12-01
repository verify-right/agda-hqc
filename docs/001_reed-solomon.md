# Reed–Solomon codes in HQC

HQC encrypts a message by adding it, encoded, to noise. Decryption removes most of the noise and must correct the rest. The outer layer of that correction is a Reed–Solomon (RS) code over the field GF(2⁸) of bytes.

## Codewords are multiples of the generator

Fix $t$ and let $\alpha$ be the primitive byte `0x03`. The generator

$$
G(X)=(X-\alpha)(X-\alpha^2)\cdots(X-\alpha^{2t})
$$

has degree $p=2t$. A word $w=(w_0,\dots,w_{n-1})$ is read as the polynomial $w(X)=\sum_i w_iX^i$. To encode a message $m$ of $k$ bytes, HQC computes the remainder $r$ of $X^{p}m(X)$ modulo $G$ and sends

$$
c(X)=r(X)+X^{p}m(X)
$$

(in characteristic two, subtracting $r$ is adding it). So the codeword is the $p$ parity bytes followed by the message (`encode`, `systematic`), and $c$ is a multiple of $G$, hence $c(\alpha^j)=0$ for $j=1,\dots,2t$ (`code-root`).

The parity bytes are determined by these $2t$ conditions: $r$ has $p$ coefficients and must take the value $-\alpha^{jp}m(\alpha^j)$ at each root, so it is the interpolating polynomial at the roots (`parity-interpolation`, using `Polynomial.Newton.recover`).

## Why the minimum distance is $2t+1$

Let $e=c-c'$ be the difference of two codewords. It vanishes at all $2t$ roots. Suppose $e$ has at most $2t$ nonzero entries $a_1,\dots,a_s$ at positions with locators $x_1,\dots,x_s$ ($x_i=\alpha^{\text{position}}$, all distinct and nonzero). Then

$$
e(\alpha^j)=\sum_i a_i x_i^{\,j}=0\qquad (j=1,\dots,2t).
$$

These are the first $2t$ moments of the vector $a$. `positive-sparse-zero` shows they force $a=0$. The proof removes one locator $x$ at a time: multiplying $a_i$ by $(x_i-x)$ turns the moment sequence $M_j$ into $M_{j+1}-xM_j$, which still vanishes, while the support shrinks. No determinant is needed.

Hence distinct messages have codewords at distance at least $2t+1$ (`close-codewords`). The bound is attained: changing only the first message byte changes exactly $2t+1$ codeword bytes (`minimum-attained`). By `Coding.UniqueDecoding`, any received word is within $t$ of at most one codeword, and a decoder's answer can be certified by re-encoding (`certified`).

## Known error positions

If the positions of $s\le 2t$ errors are known, the syndromes are $s$ linear equations in $s$ unknown values with a Vandermonde matrix. `Magnitudes` solves them by Newton interpolation, so twice as many errors can be corrected as without position information (`Erasures.correct`).

## References

* I. S. Reed and G. Solomon, [Polynomial Codes over Certain Finite Fields](https://doi.org/10.1137/0108018), J. SIAM 8(2), 1960.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, ch. 10.
* HQC team, [HQC specification v5.1](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf), §3.5.
* Rocq: R. Affeldt, J. Garrigue and T. Saikawa, [infotheo `ecc_classic/reed_solomon.v`](https://github.com/affeldt-aist/infotheo/blob/master/ecc_classic/reed_solomon.v).
