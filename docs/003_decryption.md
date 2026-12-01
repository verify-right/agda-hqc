# Decryption correctness of HQC

HQC works in the ring $\mathcal{R}=\mathbb{F}_2[X]/(X^N-1)$ of binary words of length $N$, where multiplication is cyclic convolution. This tutorial follows `HQC.PKE` and `HQC.OuterGuarantees`.

## The equations

Key generation picks a random $h$ and sparse $x,y$ and publishes $s=x+h\,y$ (`publicPart`). To encrypt a codeword $c=\mathrm{encode}(m)$, the sender picks sparse $r_1,r_2,e$ and sends

$$
u=r_1+h\,r_2,\qquad v=c+\pi(s\,r_2+e)
$$

(`encryptWord`), where $\pi$ keeps the first coordinates (`project`). The receiver computes $v+\pi(y\,u)$ (`unmask`). Over $\mathbb{F}_2$, addition is subtraction, so

$$
v+\pi(y\,u)=c+\pi\bigl(x r_2+h y r_2+e+y r_1+y h r_2\bigr)=c+\pi\bigl(x r_2+y r_1+e\bigr).
$$

The terms $h y r_2$ and $y h r_2$ cancel because multiplication in $\mathcal{R}$ is commutative. In the library, multiplication is an action of cyclic shifts (`Coding.CommutingShifts.GroupAction`), and `commute` supplies the cancellation. `residual` is this identity.

## Decoding the residual noise

So decryption sees the codeword plus the noise $\pi(x r_2+y r_1+e)$ (`noise`). The concatenated decoder first decodes each block with the duplicated Reed–Muller code (`HQC.ReedMuller`), producing one byte per block. The predicate `Good m w` says that at most $t$ of these bytes differ from the Reed–Solomon codeword of $m$. Under `Good`, `outer-correct` returns $m$, and `decrypt-outer` lifts this to the full PKE.

`Good` is the exact boundary of what is proved. Whether it holds depends on the weights of $x,y,r_1,r_2,e$ and on the inner decoder; its probability is the decryption failure rate analysed in §6.1 of the specification, which this library does not compute.

## Counting failures

`failure-mass` states a deterministic inequality: in any finite list of weighted trials, the total weight of decryption failures is at most the total weight of trials where `Good` fails. Because it is a sum over trials, it holds for correlated randomness. A bound on the probability of `Good` failing for the actual samplers would turn it into a failure-rate bound.

## The KEM

The seeded KEM derives the randomness from a hash of the public key, the message and a salt, and rejects implicitly on mismatch. `honest-seeded` proves that, when `Good` holds for the derived randomness, decapsulation returns the encapsulated key. Seed expansion and hashing are parameters, so the theorem holds for every choice of these functions.

## References

* C. Aguilar-Melchor, O. Blazy, J.-C. Deneuville, P. Gaborit and G. Zémor, [Efficient Encryption from Random Quasi-Cyclic Codes](https://arxiv.org/abs/1612.05572), IEEE Trans. Inf. Theory 64(5), 2018.
* N. Aragon, P. Gaborit and G. Zémor, [HQC-RMRS, an Instantiation of the HQC Encryption Framework with a More Efficient Auxiliary Error-Correcting Code](https://arxiv.org/abs/2005.10741), 2020.
* HQC team, [HQC specification v5.1](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf), §3.5–3.6 and §6.1.
