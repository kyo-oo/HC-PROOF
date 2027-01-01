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

## Pulling a scalar obstruction back to X

For each slot i put a class y in slot i and zero in every other slot. Write the resulting list as eᵢ(y). The Lean map `fluxCycle` returns the actual rational cycle

```
B(y) = ∑ᵢ F(eᵢ(y)) zᵢ.
```

The reciprocity identity holds for every probe r, including a probe chosen after B is formed. With R(A) denoting the list of responses of A on the bank, it reads

```
r(cl B(y)) = F(R(x ↦ r(x)y)).
```

There is a stronger identity. Whenever each A(cl zᵢ) lies in the line through y, write it as tᵢy. Linearity gives

```
A(cl B(y)) = ∑ᵢ F(eᵢ(y)) tᵢ y = F(R(A)) y.
```

In the third case of `whole_chart`, set y = cl c. The blocked transfer has output y and input read g. Its F value is one, so g(cl B(y)) = 1. The square-zero law gives g(y) = 0. Thus B(y) has nonzero class outside the line through y. Every realized word with bank responses in that line kills cl B(y). This includes words of higher rank on the ambient space.

`probe_zero` only needs the word to agree with x ↦ r(x)y on the classes of codimension-p point cycles. The native atomic expansion extends that agreement to all cycles. Consequently r(cl B(y)) = 0. One genuine pointwise construction with nonzero read on this B(y) would exclude this obstruction. The input B(y) is native. Its Hodge type or primitivity would need separate justification before a geometric argument uses either property.

`native_alternative` gives the resulting chart theorem with the same finite-dimensional assumptions. It does not rule out a Hodge class outside the native range. This is the proof interface for the GLM geometric return.
