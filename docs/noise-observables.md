# Joint events from noise characters

A decoder event can depend on several noise coordinates at once. For
example, in the checked length-five experiment in
`HQC.NoiseCharactersExample`, the first two selected coordinates are both
one for 29 of the 125 fixed-weight source triples. Their joint event is
counted directly; no independence between these coordinates is assumed.

`HQC.NoiseCharacters.noise-observable-walsh` evaluates any integer-valued
observable of the projected noise. It sums the observable against the
exact fixed-key noise fibres and expresses the result in terms of Walsh
characters and the fixed-weight Krawtchouk kernels. The theorem clears the
factor `2^m`, where `m` is the number of selected coordinates. The example
`joint-walsh` specializes it to the two-coordinate event and `joint-count`
checks the resulting count.

The input vectors for the two products and the additive error are
independent uniform fixed-weight samples; the keys are fixed. The formula
preserves correlations between output coordinates. It enumerates `2^m`
output words and `2^m` masks, so its general statement does not by itself
give a practical bound for large decoder blocks. It also does not model the
executable samplers or prove a decryption-failure rate.
