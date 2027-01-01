# Native return on the original variety

The Lean file [GSTSNativeReturn.lean](../../GSTSNativeReturn.lean) uses the owner's `canonicalGenuineFamilyOf inp`. The record `ClassicalG0Inputs` is an input throughout. Its geometric spine gives the Hodge type of every native class and the point action of every actual graph. The statements do not supply an independent construction of that record.

## From the whole test to a single letter

For the pulses zᵢ on X and the simultaneous response test F from [UniversalRead](s-universal-read.md), set qᵢ(y) = F(eᵢ(y)). The map eᵢ puts y in slot i and zeros elsewhere. For an individually realized correspondence R define

```
score(R) = ∑ᵢ qᵢ(cl(R.nativeOperator(zᵢ))).
```

`score_eq` identifies this scalar with F on the response list. `select_letter` extracts a member with nonzero coefficient and nonzero score from any successful signed word, retaining membership in the given word. An individual letter can have arbitrary rank.

The theorem `inspect_chart` starts with finite dimension of the Hodge fiber U only. If a Hodge class lies outside the native range A, separation gives a detector of value one on that class and zero on every native cycle. In the absence of that detector, the geometric spine gives A = U. The S bank then has exactly dim U entries. Failure of the cyclic construction gives an actual nonzero output y = cl(c) and native input B = ∑ᵢ qᵢ(y) zᵢ with cl(B) outside the line through y. Both classes are Hodge here. Every realized letter has zero score, in particular every canonical graph of an endomorphism of X.

`family_alternative` quantifies over the original varieties and weights. It returns the original `GSTHypothesis` or an obstruction on one chart. The alternatives are not claimed to be exclusive. Finding a nonzero score for a particular proposed obstruction defeats that witness. It does not by itself produce the source of every Hodge direction.

## Two actual points suffice in dimension two

`same_rate` compares x, y and x+y. If each stays on its own line and x is nonzero, the same multiplier works on both. Applied to the actual codimension-p atoms, their reduced unions, and the native atomic expansion, this proves `two_point_test`. Either the operator is scalar on all native classes or it moves a genuine one- or two-point pulse off its line.

In dimension at most two, that movement already fills the independent fiber. The two native classes force the range equality, so the actual letter preserves the entire fiber. `one_letter_plane` builds a certificate with the original letter at coefficient one. Conversely, in dimension exactly two, `compress_plane` takes any cyclic certificate and finds a single correspondence **from its own word** and a reduced physical seed on at most two points that still generate the fiber. The new seed may differ from the supplied seed.

## One graph in higher dimension

For an actual scheme endomorphism, follow an initial point through n successive images of the same codimension with nonzero right residue weights. Assume the last point has nonzero class and the following image leaves the codimension stratum. The graph then gives a nonzero n-th iterate and a zero (n+1)-st iterate. Each restriction to the next kernel removes at least one dimension. Thus every invariant space containing that seed has dimension at least n+1.

If the independent Hodge dimension is finite and at most n+1, `graph_exit` constructs the required certificate with exactly that graph and the original single point. No intermediate class independence, supplied Hodge compatibility of the graph, or prior equality of the range and the Hodge fiber enters the hypotheses. Existence of such an endomorphism and point path on arbitrary charts is not asserted.

Run `lake build GSTSNativeReturn` for the module and its printed axiom receipts.

## A graph built from sections

`section_reset` builds the endomorphism f = b ∘ π directly from morphisms between X and a parameter scheme Y. Let a and b be sections of π and ρ respectively. Then f ∘ a = b and ρ ∘ f ∘ a is the identity. On residue fields the composite is surjective, while the map of residue fields for a is injective. Hence the residue map for f at a(s) is surjective. The Lean lemma `split_weight` proves its right residue degree is one.

If a(s) and b(s) have grade p and b(π(b(s))) leaves it, the graph sends the first atom to the second and the second to zero. Only the second class needs a nonvanishing check. Under the independent upper bound of two on Hodge dimension the actual certificate uses one seed and one graph. This covers a reset on two factors whenever the specified sections, grades, base compatibility, bound and final class are available. No particular product's Hodge data are postulated in the proof.

## The product construction and geometric return

[GSTSProductShift.lean](../../GSTSProductShift.lean) works on a smooth projective X identified over the complex base with the (n+1)-fold scheme product of a pointed factor Y. DOT's [coordinate maps](../../GSTNativeProductGraphReset.lean) construct the morphisms on the product. The identification brings each one back to the original X.

Choose a scheme point s of Y. Write xᵢ for the point with s on axis i and the marked base section on the other coordinates. The chart assumptions are that all xᵢ have codimension p, the fully reset point has a different codimension, at least one axis class is nonzero, and the independent Hodge fiber is finite dimensional with dimension at most n+1. The family input is the repository's `ClassicalG0Inputs`.

The shift inserts the marked point at the front and drops the final coordinate. On successive live axes a coordinate projection gives the inverse on the section, so every right residue weight is one. The final shift lands at the fully reset point and has zero action in grade p.

For indices i and j, `route` reads coordinate i and inserts it on axis j, resetting everything else. On the actual classes vₖ of xₖ its graph sends vᵢ to vⱼ and every other vₖ to zero. Applying these graphs to a relation between the vₖ isolates each coefficient on the one known live axis. This proves independence. The dimension bound and the canonical Hodge-type law then force the span to equal the entire Hodge fiber.

The same graphs generate independent responses in every slot of the S bank. The word given by `compile_axes` agrees with a prescribed Hodge-preserving linear map on every native class. The proof makes no claim about the ambient complement. In `orbit_and_return` the first part is the cyclic certificate from one graph and the initial atom. The second produces a read r with r(cl B)=1 for any nonzero input class and a word implementing x ↦ r(x)cl(b) on every actual cycle class. In particular it satisfies the requested point identities. The chart assumptions are still necessary inputs to this construction. The proof does not extend the product presentation to arbitrary smooth projective varieties.

Run `lake build GSTSProductShift` for the product proofs.

## What survives extra Hodge directions

The independent dimension bound in `orbit_and_return` matters. A product may have Hodge classes outside the axis span. The proof of `unit_action` does not use a dimension bound or a nonzero axis assumption. It controls the axes and by itself makes no assertion about other classes.

For the stronger result `native_projection`, assume s specializes to every point of Y. Each projection followed by reinsertion lands on one axis. A point of the same grade as that axis's generic point is equal to it by the owner's equal-grade closure theorem. Other grades push to zero. Thus each routing graph sends the entire native image into the corresponding line.

Summing the diagonal graphs gives an actual word P fixing every axis class. For every native class x the class P(x) lies in the axis span and P(x − P(x)) = 0. This holds without a dimension bound and without a nonzero axis assumption. The proof retains the residual x − P(x). It makes no claim that P is the identity on all native classes, or that a class outside the native range has acquired a cycle.
