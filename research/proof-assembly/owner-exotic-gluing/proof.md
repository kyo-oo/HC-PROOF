# Exotic-space transfer into the owner's GST D-fold
2026-12-14. Domain: genuine native cycle and Betti charts; the original GSTHypothesis is unchanged.

## Source study and scope
Primary source: [OpenAI's Khovanov exotic-four-sphere manuscript](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026), especially `build/X-param.tex`, `X-jets.tex`, `X-sew.tex`, `X-close.tex`. It proposes independent classes via nonconstant squared traces, arc jets, and injective derived sewing. The [companion gluing/skein-width manuscript](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026) supplies the bounded-interface analogy. These are research manuscripts, not imported theorems. Their claimed conclusions are not independently verified by this work.

The separate [Anthropic construction](https://github.com/manolesc/ExoticFourSphere/blob/main/outline.pdf), sections 2–7, uses two copies of a truncated line-arrangement complement, gluing and multiplicity-three torus surgery, an energy identity/proper moment map, then a compact signed degree comparison: zero on the comparison path to the round sphere versus twice an odd number near the seed. The outline explicitly omits parts of the proof of the degree computation. We use the logic of bounded comparison and contradictory counts, not the gauge-theoretic conclusion. These are attempts on smooth dimension-four Poincaré, not the classical three-dimensional theorem.

## Owner ingredients
`GSTPersistentDFold`: Sigma = finite-support cardinal packets, birth = linearCombination of native letters, reached cycles under D-fold naturality. `GSTPersistentDFoldGraph`: graph overlay and permanent seven-axis reserve. `GSTCarrierAlgebraFlatComplex`: iterated error/curvature and flat tower. `GSTVandermondeKrylov`: explicit adjugate interpolation. `GSTOwnerNumericalVisibleFold`: visible source pairing. `GSTOwnerDefectAmplification`: independent tag quotient injections and target wave. `GSTOwnerGradedDefectAmplification`: exact all-weight padding count. `GSTNativeCalibrationCancellation`: absolute-vs-relative defect distinction. No claim that these establish the external manuscripts or that a topological exotic structure carries algebraic cycles.

## 1. New GST interface compression equation
Let X,Y denote rational chart spaces, U,W the images of genuine native cycle maps. Let I be independent cardinal tags, with deposit e_i and native read r_i satisfying r_i e_j = delta_ij id. Let K be the boundary/interface space. Suppose we have a native repair F, interface write B and read C and error E with
```
id - E = F + B C,   im F ⊆ W.
```
If id-E is onto, applying the quotient q:Y→Y/W proves q B onto. This is NOT a bound on the whole chart or an assumption of an original target's source. It yields dim(Y/W) ≤ dim K. Even better, an error need not terminate on the whole chart: if E^n(Y)⊆W, sum the finite jet return S_n=id+E+...+E^(n-1). Then
```
id = F S_n + B C S_n + E^n.
```
The first and last terms are actual source-valued, so the same q B remains onto. The interface budget does not accumulate with jet depth. If E^n=0 then S_n is an inverse return. This is the owner's N-cohomology terminating jet mechanism in the interface equation; identification of E on specific geometric charts must still be proved.

Kernel-checked: `finite_jet_telescoping`, `surjective_return_of_nilpotent`, `residual_rank_le_interface`, `residual_rank_le_eventually_native_interface`.

## 2. Native packet source birth
Let cl:A→Y, cl0:A0→X and native letters L_j∈A; packet p:Y→Q^(J) (finite support). Put F=cl∘birth_L∘p. Require cl0 R_i = r_i cl for the native read maps. For any x∈X, form T_x(c)=Σ c_i e_i x, without a preimage of x. Choose a linear section S of id-E. If dim K < |I|, the map C S T_x has a nonzero kernel vector c. Choose i with c_i≠0 and put z=S T_x(c). Then C z=0 and F z=T_x(c). An actual native cycle is
```
Z = c_i^(-1) R_i (Σ_j p(z)_j L_j),   cl0 Z=x.
```
This is a constructive algebraic formula up to choices of section and kernel vector. It does not add the target to the reserve as a premise. All operations on the source side are native rational sums or native reads. A finite matrix kernel can be computed after chart maps are supplied. The eventual-native variant gives existence via the previous rank/collision theorem even when the error is not globally nilpotent.

Kernel-checked: `source_birth_of_interface_collision`, `native_cycle_of_packet_interface_collision`. For two cuts A,B with id-A and id-B source-valued, their composite remains the identity modulo W. If BA=0, W=Y. Neither cut individually need be zero. Kernel-checked: `compose_cut_repair`, `sources_of_disjoint_cut_returns`.

## 3. A cut restriction version
For restriction R:Y→L, one does not need a globally general source theorem: require coverage of the restriction image only, R(W)=im R, and ker R⊆im B for a finite interface write B. Given y, select w∈W matching R(y); then y-w lies in im B. Consequently q B is onto. This is an ordinary linear version of a gluing argument. A geometric implementation must check restriction, native local coverage by globally available cycle letters, and genuine boundary maps. Local classes alone do not automatically extend. Kernel-checked: `cut_kernel_interface_bound`.

Apply to the owner graded padded chart Y=X×(P¹)^(n+2r) at weight q=n+r. Under the exact graded padding identities, if outer weights p<2 or p>n-2 are already covered, the threshold is M=binom(n+2r,r+2). Thus a geometric cut/interface budget <M suffices for every original weight simultaneously. For n=4,r=4 it is 924; for n=4,r=8 it is 184756. These are thresholds, NOT established bounds on the genuine interfaces. The existing mathematical padding argument supplies the tag push/read identities; formal setup is still abstract.

## 4. Independent trace route
The exotic Khovanov argument depends on trace powers surviving sewing. GST already has exact Vandermonde interpolation, but its inputs must be actual source letters and genuine probes. If ρ_i(cl z_k)=λ_i^k v_i with pairwise distinct λ_i and v_i≠0, the owner's adjugate provides explicit native linear combinations with δ_ij probe readings. This also gives independent sources via the genuine probe matrix. Kernel-checked: `source_trace_interpolation`.
A raw trace arc cannot be transferred unchecked. E.g. on P¹, automorphisms diag(a,1) have squared trace (a+1)^2/a varying with a, whereas their graph cohomology classes are identical (both intersection degrees one). The trace parameter has no corresponding class variation. `fixed_class_cannot_read_distinct_trace` checks the linear obstruction. Therefore the arc must vary geometric source/read classes, not merely the matrices defining the GST graph. Formal infinite powers in an auxiliary jet space do not imply independence on a fixed genuine chart.

## 5. Count-comparison route
The Claude outline compares zero to a nonzero integer. In GST the precise integer is d=dim(X/U). For two independent cardinal patterns with different counts a,b on a common chart, require source-preserving maps and only residual-completeness, i.e. y-Σ e_i r_i y∈W (not ambient completeness). Then exact quotient transport gives dim(Y/W)=a d=b d; a≠b implies d=0. This is strictly weaker than ambient completeness, which would itself force a=b if X is nonzero. Kernel-checked: `defect_count_of_quotient_complete`, `sources_of_unequal_complete_counts`. An actual geometric construction of two such patterns has not been established. Simply comparing projective pads with different multiplicities fails: their defects can grow at the same rate as their tag counts.

## 6. Adversarial tests and exact frontier
The exact script uses rational matrices for a nonzero boundary map and nilpotent error, recovers an original vector from a signed wave, tests successive cardinal windows, and checks the variable-trace/constant-class obstruction. It also exhibits an abstract nonsaturated model: X=Q², U=Q×0, Y=X^m, W=U^m; E projects to W; B,C are the coordinate injection/projection of the m residuals. Then E lands in W already but dim K=m, precisely the equality case of the theorem. All independent tags commute with source classes. Therefore adding arbitrarily many tags, a dimensionless ambient space, or terminating error alone cannot imply the desired strict bound. This is an abstract model, not a counterexample for a genuine smooth projective variety.

The exact new sufficient target is a geometric local-interface calculation using independent genuine native letters, with width strictly below the padded tag count; or a construction of two distinct quotient-complete cardinal counts. This work establishes the downstream source formula, the finite-rank compression, and the independent trace and count lemmas. It does not establish the unrestricted geometric interface estimate or the universal original GST hypothesis. The numerical visible-sector universal theorem remains proven for supplied actual pairing data, and no original target was weakened silently.
