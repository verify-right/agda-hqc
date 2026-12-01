# HQC in Agda

Constructive proofs about the error-correcting codes and the public-key encryption of [HQC](https://pqc-hqc.org/), the code-based key-encapsulation mechanism selected by NIST in 2025. The executable target is the HQC team's specification v5.1 and reference implementation v5.1.0.

Depends on the Agda standard library 2.4.1, [agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra), [agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier) and [agda-coding-theory](https://github.com/verify-right/agda-coding-theory); register all four in `~/.agda/libraries`. CI pins agda-polynomial-algebra at `1f31bf1`, agda-finite-fourier at `933bd1b` and agda-coding-theory at `a8f860a` in [agda.yml](.github/workflows/agda.yml).

[Tutorials](TUTORIALS.md) · [Decisions](DECISIONS.md)

## The field GF(2⁸)

[Byte.agda](src/HQC/Byte.agda), [ByteLaws.agda](src/HQC/ByteLaws.agda), [Field.agda](src/HQC/Field.agda). A byte is a vector of eight Boolean coefficients. Multiplication reduces modulo $x^8+x^4+x^3+x+1$ (`0x11B`), as in the reference implementation's `gf.c`.

| Agda | Mathematical content |
|---|---|
| `ring : CommutativeRing 0ℓ 0ℓ` | Bytes with XOR and `_⊗_` form a commutative ring, with propositional equality. |
| `inverse-law : ∀ x → x ≢ 0𝔽 → x ⊗ inverse x ≡ 1𝔽` | Every nonzero byte is invertible, so the ring is the [finite field](https://en.wikipedia.org/wiki/Finite_field) GF(2⁸). Checked by exhausting all 256 bytes. |
| `xor-zero : ∀ a b → a ⊕ b ≡ 0𝔽 → a ≡ b` | Characteristic two: subtraction is addition. |
| `distinct? : ∀ {n} (rs : Vec Byte n) → Dec (Distinct rs)` | Decidable pairwise distinctness, used to certify interpolation nodes. |

`inverse-law` is `opaque`, so open proofs do not unfold the 256-case table; closed examples still compute `inverse`.

Isabelle's [Finite_Fields](https://isa-afp.org/entries/Finite_Fields.html) develops the general theory of finite fields; this library instead fixes HQC's representation and checks the field laws on it.

## Provenance

| Modules | Source |
|---|---|
| `HQC.Byte`, `HQC.ByteLaws`, `HQC.Field` | Quest 28 `HQC/`, unchanged. |

Quest 28 is the latest archived HQC development. It is cumulative over Quest 27, whose archive was not recovered; Quest 30 contains ten of its modules unchanged.
