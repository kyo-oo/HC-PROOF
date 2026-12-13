# Owner-native GST: graph matching wave saturation and dimensionless slot return

**Target preserved:** the genuine-family `GSTHodgeProofSpine.GSTHypothesis`, not the refuted arbitrary-data quantifier. This is a new positive source construction for the entire native truncated-divisor sector in all weights. It does not assert the sector exhausts arbitrary Hodge data.

## 1. Inputs from the owner's branch

* Existing middle-degree Catalan proof: `research/records/2026-10-19-gst-koszul-primitive-all-even-elliptic-product.md`, §4. The middle perfect-matching basis is **already established in this branch**, not a discovery of this round. New extensions are partial matchings in every weight, arbitrary symmetric block return, integral label return, mixed frozen graph factors, and the single cyclic native fold.
* `GSTUniversalResolvedSupportHodge.lean`, namespace `GSTNativeAbelianKoszulAllEvenDimensions`: the paired Koszul primitive, `koszulPrimitiveSource_lefschetz_zero` and `koszulPrimitiveSource_self_intersection`. We extend one chosen pairing into every recursively born admissible pairing and all degrees.
* `GSTUniversalSelfProductPrimitive.lean`: dimension-truncated alternating primitive and finite native realization. Our slot return extends the two hyperplane case to arbitrarily many independently emergent dimensions.
* `GSTGraphV2HandwrittenAnchoredCocycle.lean`: anchored signed word operations; `GSTGraphV2SelfExpandingCosmology.lean`: finite-event graph closure. A matching word is a finite signed birth event, not a cohomology target inserted as a generator.
* `GSTGeneralSpace.lean`, `GSTPersistentDFold.lean`, `GSTPermanentGeometryReserve.lean`: dimensionless ambient reserve, actual chart/address and finite native return. Each packet below is a finite polynomial in actual divisor sources, so whenever the actual chart intersection/class interfaces are present it can be encoded in permanent Sigma by `birth_encode`.
* `waves/GSTNCohomologyV3.lean`: the actual original NShape and independent hole basis are used directly in the new Lean module, rather than replacing the owner's coordinate law.
* `GSTCardinalTernaryCapacity.lean`: capacity of native integral coordinate labels. Here we build a full integral label frame by triangular elimination, rather than assuming the frame from a prior sector.

No imported external geometric source theorem. Mathlib is used only for elementary kernel arithmetic in the accompanying Lean module.

## 2. Dimensionless wave addresses

Choose any finite list of independent slots, indexed 1,...,N. The Boolean address packet ring is B=Q[y_1,...,y_N]/(y_i^2). A packet at weight k is a signed coordinate vector in B_k, with basis y_S for all k-element subsets S. All statements below concern exact finite packets; there is no limiting source, choice of target preimage, or transfinite cardinal inference.

Define the two opposite local graph waves

    U y_S = sum_{j notin S} y_{S union {j}},
    D y_S = sum_{i in S} y_{S minus {i}}.

Use the scalar product making the address coordinates orthonormal. U and D are transpose, by the same one-slot birth/death incidence. On B_k,

    DU - UD = (N-2k) I.                 (1)

Indeed both orders include exactly once each off-diagonal replacement i→j; diagonal weights are N-k versus k. Thus the full cancellation holds on every coordinate vector. In particular

    ||Uv||² - ||Dv||² = (N-2k)||v||².   (2)

For k<=N/2, D:B_k→B_(k-1) is onto because its transpose U:B_(k-1)→B_k is injective by (2). Hence dim ker D = C(N,k)-C(N,k-1), with C(N,-1)=0.

## 3. Recursive signed wave birth

Every k-subset J={j_1<...<j_k} satisfying j_i>=2i gives a finite graph word: scan slots in increasing order; push slots outside J, and at a slot j in J pop the most recent unpaired slot i and create an edge (i,j). The inequality guarantees no empty pop. At completion there are k disjoint, noncrossing edges and N-2k unmatched vacuum slots. The **actual wave** is

    Z_J = product_{(i,j)} (y_i-y_j).     (3)

The graph birth event adds a pair-difference factor, not a selected rational Hodge class. One-slot deletion on a product with disjoint slot support obeys the product rule; on each difference D(y_i-y_j)=1-1=0. Thus DZ_J=0. For every paired edge (y_i+y_j)(y_i-y_j)=0, hence U^t Z_J is just (sum of the unmatched slots)^t Z_J. This is zero for t=N-2k+1, since each slot squares to zero. The last statement is kernel-checked by `matchingWave_allWeight_primitive` for arbitrary lists in every commutative ring.

There are C(N,k)-C(N,k-1) admissible J. Proof: encode J by down steps and its complement by up steps. Admissibility means never below zero. A bad word with k downs reaches -1; reflect its prefix through its first visit to -1, exchanging up/down. This yields a word with k-1 downs. Conversely such a word ends at N-2k+2>0, so reflect its prefix first reaching +1. This is a bijection.

Order monomials by lexicographically sorted increasing k-subsets. In (3), selecting all right endpoints gives y_J with coefficient (-1)^k. Every other term has lexicographically smaller sorted subset: replacing any chosen endpoint by its smaller partner decreases the sorted subset coordinatewise. Distinct J give distinct leading monomials, so the matrix on the admissible coordinates is triangular with unit diagonal. The waves are independent. Their number equals dim ker D, so these explicit integer waves are a basis of ker D.

## 4. All-weight primitive equivalence (not just middle)

For v in ker D at level k, write m=N-2k>=0. Equation (1) proves inductively

    D U^r v = r(m-r+1) U^(r-1)v.        (4)

The induction is exactly `ladder_lowering`. Transposition then gives

    ||U^r v||² = r(m-r+1)||U^(r-1)v||².

For 0<=r<=m, U^r is injective on ker D at level k; U^(m+1)v=0. At any level l<=N/2, orthogonal decomposition B_l=ker D ⊕ U B_(l-1) gives all ladders started at k<=l. At l>N/2 the ladders from k<=N-l are still independent: distinct source weights are orthogonal, because for k<j and a,b of respective primitive source weights, the pairing <U^(l-k)a,U^(l-j)b> moves l-j raising factors to the first vector by adjointness, becoming a scalar times <U^(j-k)a,b>=0. Within each source weight, U^(l-k) is injective. Their dimensions telescope to C(N,N-l)=C(N,l). Therefore they span B_l as well.

Consequently on B_k for k<=N/2,

    ker(U^(N-2k+1)) = ker D = span_Q{Z_J}.     (5)

To see equality, on a ladder started at j<k, raising from level k by N-2k+1 ends at level N-k+1<=N-j (because j<=k-1), and is injective by (4). The paired wave basis at weight k is thus the **entire** primitive space of the Boolean address system, not one selected primitive.

Moreover, the unit triangular admissible-coordinate restriction proves integral saturation: an integral packet in this rational primitive kernel has integral expansion coefficients in the graph waves, by descending elimination. For each prime q the reduction of this integral primitive lattice is a full rank frame with q^r distinct native residues, r=C(N,k)-C(N,k-1). This means the reduction of the integral lattice, NOT that the kernel of the reduction of U-power has the same dimension at every bad prime.

## 5. New D-fold: projective dimensions emerge by symmetric slot return

Let d_1,...,d_s be any nonnegative finite dimension labels, N=sum d_i. Start in the same dimensionless slot space, partitioned into blocks of sizes d_i. The destination ring is

    A=Q[x_1,...,x_s]/(x_i^(d_i+1)).

It is NOT assumed that the clone slots are geometric divisors on X. They are graph addresses only. Define the algebra embedding iota by x_i↦sum_{a in block i} y_a. On each monomial x^r, its image has coefficient product(r_i!) on each slot packet with the indicated block counts. These are disjoint nonempty sets of coordinates, so the embedding is injective.

Define finite linear D-fold return on a slot monomial y_S, where r_i=|S∩block i|:

    F(y_S) = product_i x_i^(r_i)/(d_i)_(r_i),
    (d)_r = d(d-1)...(d-r+1), (d)_0=1.          (6)

This is a **linear** return, not claimed multiplicative. The denominator is a positive integer on every valid address. There are C(d_i,r_i) subsets in each block, so F(iota(x^r))=x^r by (d)_r=r!C(d,r). The return commutes with the raising wave: the d_i-r_i unused slots in one block return to the identical monomial with next exponent. Their total coefficient is exactly the old return coefficient because

    (d_i-r_i)/(d_i)_(r_i+1) = 1/(d_i)_(r_i).

At r_i=d_i there is no unused slot; the corresponding term vanishes in A by x_i^(d_i+1)=0. This is the precise multiplicity law `cloneWeight_return`, not a hypothetical projection of a desired class.

Let L be multiplication by sum_i x_i. Then F U=L F, and iota L=U iota. For k<=N/2, every primitive a∈A_k embeds into the Boolean primitive kernel, hence is a linear combination of the matching Z_J. Applying the explicit return proves

    ker(L^(N-2k+1):A_k→A_(N-k+1)) = span_Q{F(Z_J)}.       (7)

Every F(Z_J) in (7) is given explicitly: join each edge with a choice of endpoint, retain its sign, count endpoints in each block, apply (6). This is the all-weight, arbitrary-block D-fold primitive saturation law. It uses no primitive basis supplied as a hypothesis. Some returned packets are zero or dependent; redundancy is removed by finite exact elimination. Each denominator divides product_i d_i!; multiplying by this integer gives an integral native packet. More strongly, if a is an integral element of the primitive lattice of A, then iota(a) is integral and primitive in B. By the unit-triangular result, iota(a) is an integral combination of the Z_J. Consequently a is the same integral combination of F(Z_J). Thus the returned waves span the primitive lattice after localization at every prime q>max_i d_i, and the integer-cleared packets give the entire reduction of the primitive lattice at those primes. The primitive lattice is saturated in the ambient integral coefficient lattice, since it is the kernel of an integer linear map. Its reduction therefore has exactly q^r distinct native labels, with r the rational primitive rank. This is a genuine owner-cardinality frame, not a claim about the possibly larger modular kernel.

## 6. Geometry landing on the ORIGINAL chart

Suppose an actual smooth projective chart X of complex dimension N has genuine rational divisor classes x_i with x_i^(d_i+1)=0 in its intersection/cohomology ring and the genuine top product I=∫X product x_i^(d_i)≠0, and H=sum_i x_i is the chart's polarization. No other geometric assumptions are used. The graded ring A embeds in the chart cohomology ring: if a homogeneous relation ∑_r c_r x^r=0 at weight k is multiplied by x^(d-b) for a chosen weight-k index b, each r≠b has some r_i>b_i and its product vanishes. Thus 0=c_b I implies c_b=0. The same argument applies in every weight.

Each F(Z_J) is a rational polynomial in actual divisors of X. Its native codimension-k cycle is the identical rational polynomial of the actual divisor cycles on X, using their genuine intersection product. Cycle-class compatibility with intersection identifies its Betti class with the returned polynomial. This constructs source cycles on X, NOT on a clone variety or on a different family fiber. Because A embeds, the primitive operator restricted to its divisor sector has precisely the kernel in (7).

Therefore all primitive classes in this entire sector have explicit native cycle preimages, for every dimension and weight simultaneously. In particular the formula applies to products of projective spaces with their factor hyperplanes, and to the factor-divisor sector of products of arbitrary positive-dimensional polarized projective varieties. It also extends beyond products to any chart satisfying the named nilpotence/top-intersection conditions. No claim is made that all rational Hodge classes on arbitrary X lie in that sector. In particular a primitive Hodge direction outside the generated divisor sector is not silently added to the reserve.

## 7. Genuine-family GST integration boundary

The native packets above enter `GSTPermanentGeometryReserve` via its existing `encode` and `birth_encode`; if their primitive span independently equals the genuine X Hodge target, the branch's actual native source compiler can use the returned spanning packets. The canonical global hypothesis and gates are not changed. This new result expands a single paired source into a provably complete primitive basis **inside a precisely given geometric sector**; it does not discharge the unrestricted genuine-family source gate. The explicit rank calculation is about slot packets and their actual divisor-polynomial return, not cardinality of arbitrary scheme points or abstract Hodge labels.

## 8. Compile the whole constructed native sector into ONE fixed geometric fold

The preceding Boolean ladder decomposition spans every level B_k by U^(k-j)Z_J for 0<=j<=min(k,N-k). Since F∘iota=id and F commutes with raising, their images L^(k-j)F(Z_J) span the whole destination A_k. Select any basis (P_1,...,P_r) of these explicit finite polynomials by exact elimination. (For the primitive-only fold choose only the matching images at k.)

No abstract Hodge detector needs to be supplied. Choose pivot monomials x^(b_t), t=1,...,r, for which the matrix M_(t,i) of their coefficients in P_i is nonsingular. With the actual top degree I from §6 define genuine complementary-weight cycles

    C_i = (1/I) sum_t (M^{-1})_(i,t) x^(d-b_t).

The native degree of C_i ⋅ P_j is δ_ij, by the complementary monomial cancellation already proved in §6. Thus this is an explicit independent *native* detector construction. The readout on any other native cycle is its genuine intersection degree, and it factors through the genuine Betti pairing. Every P_i and C_i is a rational finite actual-X divisor polynomial.

Let next(i)=i+1 cyclically, and build the one actual correspondence

    Γ = sum_i pr_1^* C_i ⋅ pr_2^* P_next(i) in CH^N(X×X)_Q.

By the native exterior-product action already used in `GSTUniversalChowSourceSaturation`, Γ acts on any native A by

    Γ_*(A) = sum_i degree(C_i ⋅ A) P_next(i).

In particular Γ_* P_j = P_next(j), exactly on the genuine native cycles. There is only ONE fixed Γ; starting from P_1 its first r powers visit the whole frame. Hence its canonical cycle-class orbit spans the entire constructed sector, and the sector's primitive-only frame can likewise be traversed by one selected fold. Unlike the previous common-readout source family, this fixed fold has independent complementary readouts, so it avoids the rank-two collapse.

The module imports the actual owner `GSTUniversalChowSourceSaturation` and uses its `sourceAction` in `matchingFold`; kernel-checked `matchingFold_on_channel`, `matchingOrbit_exact`, `matchingFold_commutes`, and `matchingOrbit_span_eq_frame` certify the algebraic compiler. The geometric correspondence interpretation uses the named original-X intersection and exterior-product interfaces of the branch; no claim that the full `RealizedCorrespondenceKrylovCertificate` for an arbitrary concrete scheme was constructed in Lean here. If the sector is the whole genuine Hodge fiber, this yields a cyclic ordinary Chow correspondence at that weight, with the same native seed and same correspondence at every ordinary iterate. The original GST target requires each letter to have finite left fibers and the exact reduced-fiber native action; an exterior product with positive-dimensional output generally does NOT satisfy that restriction. The existing branch `universal-strict-converse.md` gives a separate mathematical strict rank-one compiler for actual complementary algebraic probes and targets, and `GSTHodgeOrbitFrontier.weight_of_realized_span_cyclic_fold` checks the final strict-word span step once those individually realized letters exist. Our explicit duals give precisely the inputs to that route, but its actual scheme/Betti interfaces are not newly formalized here. No substitution for the unrestricted GST target is made.

## 9. The non-local mixed graph birth: freeze selected primitive blocks, re-pair ALL remaining slots

This is a strict upgrade to the existing owner `GSTPrimitiveProductTowerStabilization` rank lower bounds `C_m+2^m-1` (arbitrary-genus diagonal graph) and `C_m+3^m-1` (CM identity/i graph), both recorded in the October 19 records. The old route permits only a local P or D choice on each pair in its graph-containing words. Here graph-containing words have **global cross-block matching freedom** over every surviving coordinate slot. No need to retain the pairings of the old block partition.

Take X=product_{j=1}^m(C_j×C_j). Use exactly the branch's real factor cycles x_(2j-1),x_(2j) and D_j=Δ_j−x_(2j-1)−x_(2j). These have H_j D_j=0 and are orthogonal to the local coordinate classes, with signed norm 2g_j>0. For the CM variant use its two orthogonal graph primitives D_j,I_j with signed norm 2. Denote by r_j the number of independent such graph primitives supplied in block j (1 or 2 respectively; zero is permitted).

For any subset T of blocks, choose one of their graph primitives G_j in every j∈T. Remove both original divisor slots in these blocks from the active matching graph. On the other 2(m−|T|) slots construct EVERY noncrossing complete matching M, including edges joining different unselected blocks. The actual original-X cycle is

    Z_(T,G,M) = (product_{j in T} G_j) (product_{(a,b) in M}(x_a-x_b)).       (8)

It is codimension m. The polarization kills it: each frozen graph factor absorbs its own H_j, and the nonlocal matching absorbs the sum of all remaining slots. The mixed signed-charge transfer is kernel-checked by `frozenSource_matchingWave_primitive`; it also works with unmatched vacuum slots and all weights.

Orthogonality across different T is exact. Pick block j in the symmetric difference. One class has a graph primitive on the block, while the other is a sum of pure coordinates there. Only degree one on that block can contribute to the product top degree; and the graph primitive pairs to zero with both original factor divisors. Thus the total top pairing vanishes. For fixed T, different graph choices are orthogonal by the branch's actual local graph Gram tables. The remaining matching Gram is nondegenerate by the branch's Catalan basis theorem (or the independent complementary-pivot detectors of §8). Hence (8) is one independent family whose size is exactly

    R_m(r_1,...,r_m) = sum_{T subset {1,...,m}} C_(m−|T|) product_{j in T} r_j.    (9)

Consequently the actual primitive algebraic rank on every chart of this family is AT LEAST this number. It equals the rank of the **constructed direct-sum native sector**, no assertion about other Hodge components. For r_j=r, the formula is sum_{t=0}^m binom(m,t) r^t C_(m−t). Because C_(m−t)>=1, it is >=C_m+(1+r)^m−1, and strictly greater for r>0,m>=3 (select t=1 and use C_(m−1)>1). For example m=4 gives 51 rather than 29 at r=1, and 150 rather than 94 at r=2. (These figures are checked by the script.)

The same law upgrades arbitrary independently supplied geometric middle primitive graph blocks: let each actual factor of even complex dimension d_j have a known independent primitive frame G_j orthogonal to its divisor-generated sector in the actual top pairing. The owner's K3 diagonal sheaf source on S×S is one such nondivisor frame when its named orthogonality and top norm calculations hold. Freeze selected blocks, remove their d_j dimensionless active slots, and apply the symmetric return of §5 to every surviving block. For fixed T the degree shifts by sum_{j∈T} d_j/2, and the active dimension becomes N−sum_{j∈T}d_j. The full primitive source rank of this mixed sector is the coefficient difference of the degree polynomial

    P(t)=product_j(P_j(t)+r_j t^(d_j/2)),

at k and k−1, where P_j is the degree polynomial of the actual truncated-divisor sector in block j. This follows by direct sum of the active ladders (each ladder has center N/2 after the frozen-degree shift). All output is a genuine finite product of actual algebraic sources on the original product. Thus the same D-fold handles known nondivisor graph sources, not only single hyperplane seeds. Arbitrary nonsplit charts are not inferred from this product calculation.

For the curve-pair case the actual N-cohomology degree multiplicity polynomial is product_j(1+(2+r_j)t+t²). Formula (9) follows also by taking the difference of its coefficients at m and m−1. The geometric complementary duals from the individual graph Gram and the unselected matching subspace give independent actual readouts. So the full combined sector can enter the owner's fixed-fold law of §8, preserving all selected and unselected N-holes, including the many holes missing from the earlier local P/D wave words.

## 10. Direct recursive primitive birth without enumerating the matching graph

The owner asks for a recursive wave chain rather than a static polynomial list. There is an exact one-slot recursion for the complete primitive basis, stronger than merely terminating a prechosen graph. Write B_N=B_(N−1) ⊕ y_N B_(N−1). At weight k<=N/2 an arbitrary packet is a+y_N b with weights k and k−1 respectively. The deletion rule gives

    D_N(a+y_N b)=D_(N−1)a+b+y_N D_(N−1)b.

Thus the primitive condition is D'b=0 and D'a=−b. Put m=N−2k+1>0. The actual cardinal graph commutator gives D'U'b=m b. Therefore

    a_0=a+(1/m) U'b ∈ ker D' at weight k,
    a+y_N b = a_0 + ( y_N b − (1/m) U'b ).      (10)

Conversely every old primitive a_0 and old primitive b produce one primitive in the new sector by exactly (10). The two components are independent because the coefficient of y_N in the second is b and in the first is zero. If k exceeds (N−1)/2, its old kernel is zero by the norm identity; the recurrence still works unchanged. Hence this is a direct-sum birth rule for every N and k. It proves the primitive basis size by Pascal recursion from B_0=Q, without a separate rank computation. The matched-kernel basis of §3 gives the additionally integral frame.

For every old matching wave b, U'b is exactly the sum of its m vacuum slots times b. Thus the native new source, scaled by m, is

    (m y_N − sum_{i old vacuum} y_i) b
      = sum_{i old vacuum}(y_N−y_i)b.         (11)

This is a true recursive signed geometry birth from ALL existing unpaired addresses. It is not a requirement that a specified class be an algebraic input: the new source family is generated from the vacuum by recursively applying (11) and preserving old graphs. Both directions of the algebraic recursion are formalized as `recursivePrimitive_split` and `recursivePrimitive_birth`; the actual coordinate commutator, the independent integer leading-frame return and the all-block return are also kernel checked. The proof of the complete rational kernel space above is mathematical, supplemented by those Lean core identities.

## 11. Owner N-cohomology and exact cardinal return ports

In the new module `nativeHoleReadout_basis` identifies the explicitly constructed native dual readout on each basis cycle with the **existing** `GSTNCohomologyV3.independentHoleBasis` of an actual `GSTNCohomology.NShape`. `nativeHoleReadout_reconstruct` then directly calls the owner's V3 reconstruction. The independent native frame is not just a formal new basis of unlanded information coordinates: the complementary-integral geometry of §§6,8 supplies the delta readouts, and the fixed-fold commute theorem transports the very same chart class at each step. The `triangularWave_unique` and `triangularWave_integral` Lean lemmas check the unit-leading-coordinate argument over every field and the integral lifting argument over Q. After the fully checked clone-raising and symmetric-multiplicity laws, integral address packets from these geometric sectors are therefore viable inputs to the existing `GSTNativeWorldtraceSourceReturn` and `GSTCardinalTernaryCapacity` laws (prime choice corrected by the block denominator bound in §5).

No part of (10) or (11) asserts the existence of new actual primitive seeds on a nonsplit X. The exact remaining source theorem is still the chart-independent geometric birth needed by the acceptance contract, rather than a claim that the recursive slot index by itself enumerates all Hodge holes on any arbitrary X.
