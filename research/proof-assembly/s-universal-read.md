# One test against all correspondence words

[GSTSUniversalRead.lean](../../GSTSUniversalRead.lean) joins [native S pulses](../../GSTSNativeFlux.lean) to [the single-word construction](s-word-fusion.md). The independent Hodge fiber U and the image A of the cycle-class map are kept separate throughout.

The earlier `point_gap` finds a point that distinguishes a proposed word W from a transfer D. That point may depend on W. The new `uniform` gives one scalar read that works for every W, including sums of letters of arbitrary rank.

## Construction

1. In `build`, run the physical S construction for d = dim A steps. At each step the existing reserve grows until it equals A. This gives a fixed list of d whole pulses, each supported on at most two genuine codimension-p points. The list is chosen before D and W.
2. In `all_cycles`, equality on the list puts its entire span inside the kernel of the difference. Hence the two actions agree on every native class, with no assertion about a complement.
3. For each word record the ordered list of its d responses. Concatenation gives the sum and scaling the coefficients gives scalar multiplication. Consequently every element of this subspace is the response of an actual word.
4. If every word fails somewhere on a native cycle, D's list lies outside this subspace. Separate it and normalize the result to obtain F. The same F gives zero on every word and one on D.

## Starting without a supplied seed

`whole_chart` assumes finite dimension of U and A. The zero fiber has the empty-word certificate with zero seed. Otherwise select a nonzero class of U. If it lies outside A it witnesses source failure. If it lies in A take its native preimage and invoke the coupled fold construction. The result is a cyclic certificate, an outside class, or a square-zero transfer between two nonzero native Hodge classes together with the uniform read F.

The last case challenges any proposed correspondence compiler on the original point classes. Testing a new genuine word with a nonzero F read would contradict the obstruction. Constructing such geometric actions or ruling out missing sources for every original variety is still necessary for Universal GST. Neither the dimension of A nor its equality with U is inferred from the number of points in the test.

The separation and seed choices are existence proofs using classical choice. Run `lake build GSTSUniversalRead` to check the construction and its axiom receipts.
