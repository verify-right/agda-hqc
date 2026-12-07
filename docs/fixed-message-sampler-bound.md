# Fixed-message failure and joint block events

Suppose an outer code corrects up to `t` erroneous inner blocks. For each
noise vector, mark a block unsafe if its inner decoder can fail for some
symbol. A fixed message can fail only when more than `t` blocks are unsafe.
For example, when `t=1`, two unsafe blocks are necessary for failure.
Counting pairs of unsafe blocks therefore bounds the failure indicator,
without assuming that block events are independent.

`HQC.SamplerFailure.Family.Code.Keys.FixedMessage.sampler-worst` combines
this factorial-moment bound with `EncryptionSampler.function-transfer`. It
fixes the public and secret keys and a message, counts the executable
sampler's seed triples, and bounds that count by a sum of joint unsafe-block
events under independent uniform fixed-weight reference samples. The
sampler certificate `Upper` is an explicit hypothesis. The statement is a
natural-number inequality with all sample-space factors retained; it does
not assume that a normalized sampler output is uniform.

The joint-event sum still depends on the fixed secret keys. To obtain a
numerical decryption-failure bound, one must bound this sum and account for
the distribution of generated keys and the sampler certificate at the
chosen parameters. No numerical or security guarantee follows from this
bridge alone.

`sampler-worst-uniform` accepts one bound `Q` on the unnormalized mass of
every selected set of `k′` unsafe blocks. It bounds their conjunction sum
by `C(n_RS,k′)·Q`. For example, with `k′=2`, the certificate must bound the
joint unsafe mass for every pair of blocks. This hypothesis is about joint
masses, not the product of individual failure probabilities.
