# Decision log

**Fixed field representation.** All coding results are proved for GF(2⁸) as HQC represents it (bytes, modulus `0x11B`, primitive element `0x03`), so the executable decoder is the object of the proofs. Many proofs use only the commutative-ring laws, field inverses, decidable equality and characteristic two. Generalizing the Reed–Solomon development to any field of characteristic two with decidable equality, and moving it to agda-coding-theory, is open.

**Propositional equality on bytes.** `ring` uses `_≡_`, so proofs rewrite with ring laws. Polynomial modules from agda-polynomial-algebra are instantiated at this ring.
