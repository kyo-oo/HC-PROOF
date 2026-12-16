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

## 7. Direct integration with the owner's actual graph and navigation
The subsequent implementation keeps all original wave definitions and theorem names. The dimensionless portion of `GSTPersistentDFold` is now `GSTPersistentDFoldCore`; the seven-axis overlay in `GSTPersistentDFoldGraph` is now `GSTPersistentDFoldGraphCore`. The remaining original geometric realizations and Worldtrace returns are unchanged. The moved and remaining declaration text was compared exactly against the preceding commit. This removes historical imports from the new graph lane without rewriting the physical graph or its wave law.

The new `GSTOwnerExoticNHole` consumes the **actual** `GSTNCohomology.NShape`, `GSTNCohomologyV3.HoleCoordinates`, `independentHoleBasis_reconstruct`, and `GSTCardinalIndexedNativeHodge.FinitePacket`. It has both the arbitrary finite boundary version and an N-shape-to-N-shape count version. An abstract address is not a genuine geometric cohomology coordinate unless the chart's actual readback is established.

`GSTOwnerExoticPersistentWave` takes the original `Program`, `response`, `nativeRun`, `run_permanent` and `response_eval`, so the repair comes from the original recursive D-fold; `GSTOwnerExoticGraphWave.source_birth_at_reachable_exotic_node` uses the original `GraphWave.graph`, `GraphWave.schedule`, `GraphWave.node`, and `GraphWave.reachable_node`. These are kernel-checked imports, not separate names for an invented replacement graph.

## 8. Stronger weakening: mixed read, finite-jet compensation, and partial navigation
On finite tag/read sets I,J define the owner's generalized receipt
```
(M c)_j = Σ_i m_{ji} c_i,
r_j e_i(x) = m_{ji} x,
T_x(c) = Σ_i c_i e_i(x).
```
No Kronecker-delta, square-matrix, full-column-rank, injective deposit, or all-on navigation requirement is imposed. Let S_n = 1+E+...+E^(n-1). With actual native maps F and G, assume
```
id - E = cl F + B C,
E^n = cl G.
```
Then id = cl(F S_n+G)+B C S_n. Let D_x=C S_n T_x. If rank M > dim K, rank-nullity gives ker D_x not contained in ker M: otherwise rank M ≤ rank D_x ≤ dim K. Choose c with D_x c=0 and (M c)_j≠0. The exact original native cycle is
```
Z = ((M c)_j)^(-1) R_j [F(S_n T_x(c))+G(T_x(c))],
cl_0 Z = x.
```
This eliminates invertibility of id-E and global nilpotence of E. It also allows a singular, rectangular mixed receipt. The formula works even if X and Y are infinite-dimensional (the finite tag coefficient space and interface are what the rank argument uses). A nonzero terminal error must genuinely be native; none is declared native for free. Kernel-checked in `GSTOwnerExoticMixedReceipt`.

For the owner's actual V3 navigation constant κ, M_{ji}=δ_{ji} κ_j. The old navigation-gated hole read is exactly the mixed receipt and
```
rank M = #{j : κ_j ≠ 0}.
```
Both inequalities follow by embedding the active coordinates into the full coefficient domain and reading the image back only at active channels. `GSTOwnerExoticNavigation.navigation_rank_exact` proves the exact count, including the all-off and zero-hole case (zero rank). It is the number of actual surviving channels, not the total formal address count.

The new unified graph theorem `GSTOwnerExoticGraphWave.native_birth_of_navigation_exotic_graph_jet` substitutes the actual recursive responses for F and G:
```
F(y) = response_γ(depth)(packet(y)),
G(y) = response_γ(tailDepth)(tailPacket(y)).
```
Both source outputs are reached nodes of the same seven-axis schedule γ, and no permanent packet is consumed. With rank M > dim K the returned original cycle is a native read of a sum of two actual D-fold waves, scaled by the inverse nonzero navigation receipt. The full equation is kernel-checked against the original Program and GraphWave constants. Geometry must still establish gluing, terminal repair, and the mixed native read identities on the actual charts.

## 9. Rank-free exotic surgery route: two seam profiles
The Claude doubling/comparison idea suggests using a swap symmetry rather than comparing large counts. Introduce TWO boundary interfaces, with
```
id-E = cl F + BC,
E^n = cl G+B'C'.
```
Take two tag maps e,f and a native read r,R such that r e(x)=u x, r f(x)=v x, u≠v. Require only
```
C S_n e(x)=C S_n f(x),   C'e(x)=C'f(x).
```
Then for w=e(x)-f(x), z=S_n w, both boundary terms cancel.
```
cl(F(z)+G(w))=w,
Z=(u-v)^(-1) R(F(z)+G(w)),    cl_0 Z=x.
```
Neither interface nor chart needs finite dimension. In particular if f=T e for a genuine fold symmetry T, E commutes with T, and C T=C, C'T=C', both seam equalities follow for every x. This is the kernel-checked `GSTOwnerExoticPairCollision.surjective_of_boundary_invisible_fold`. It is a genuinely different sufficient criterion: no dimension or rank estimate appears.

### Actual projective padding check
For Y=X×P¹×P¹, use e(α)=α⊗h₁ and f(α)=α⊗h₂ in weight p+1, and the actual factor-swap involution τ. The native readback pr_X*(− intersect h₂) has r e=id, r f=0, by h_i²=0 and ∫h₁h₂=1. The quotient to X×Sym²(P¹)=X×P² is algebraic; its pushforward has equal seam profiles on e,f. Thus the swap and distinct readback identities have concrete geometry, rather than existing only in an abstract matrix. The algebraic half-symmetrizer E=(id+τ)/2 commutes with τ. Its complementary (anti-invariant) cohomology image is exactly the weight-p rational Hodge fiber of X tensored with h₁−h₂ (the other P¹×P¹ degrees are fixed). The anti-invariant *cohomological* projector is algebraic as a correspondence, but that does NOT prove its value on an arbitrary non-source Hodge class is an actual algebraic cycle. If native anti-invariant repair is available, the rank-free theorem reads it back to X. Conversely, if the original cycle class is surjective onto weight p, a finite basis of genuine cycles tensored with h₁−h₂ holds the entire anti-invariant image, giving that repair. Thus this simple padding symmetry is exactly equivalent to original source existence, not a completed proof of the missing repair. This explicit check prevents treating an algebraic projector or a topological exotic diffeomorphism as a new algebraic source.

## 10. Exact genuine chart bridge and final target preservation
`GSTOwnerExoticStage2G.ChartJet` and `ChartPair` put the two new sufficient constructions on the branch's ORIGINAL `HodgeBigradedBettiData`, actual `codimensionCycles`, and exact `nativeClass` maps of both projective charts. `chart_of_exotic_jet`, `chart_of_exotic_pair` and `stage2G_of_exotic_atlas` prove the unchanged Stage-2G target from the corresponding geometric input. Either route may be chosen at each weight. Neither certificate has a field containing a chosen preimage of a target.

The original `GSTHodgeProofSpine.GSTHypothesis data` still quantifies over actual realized native cyclic words at every weight; it is not renamed as numerical visibility, Stage-2G alone or existence of an abstract program. The separate existing formal `GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply` consumes Stage-2G plus strict realized-letter supply. The mathematical strict compiler is documented in `universal-strict-converse.md`; the full scheme instantiation is not supplied by these linear proofs. The earlier numerical visible-sector and genuine-source orbit results remain intact. The new genuine chart bridge is an exact conditional source discharge, not a proof of the original universal GST hypothesis.

## 11. Adversarial evidence and focused self-audit
The exact rational tests now also cover rank-2 singular mixed receipt with one boundary dimension, idempotent nonnilpotent error repaired at the terminal step, sharp rank=width countermodel, signed/zero navigation gates, and a rank-free symmetric double-seam example. These are finite diagnostics, not universal geometric experiments. In the sharp example the residual directions have the same rank as the boundary, so no collision with nonzero receipt follows. With arbitrary large abstract hole counts and an interface of matching rank, a nonsaturated abstract model still exists.

For the mixed and paired theorem statements, type, quantifier, sign, scalar normalization, zero-channel, zero-depth and source-read naturality checks pass. The finite-rank implication is a kernel-checked proof, and the rank-free equality cancellation is a kernel-checked proof. For the original universal GST claim the verdict remains incomplete: the existence for each genuine geometric chart of one of these native repair constructions (or another actual source production) is not established. The explicit P¹ padding verifies the simple tag and symmetry geometry but not the anti-invariant repair. The independence of the two external December exotic-four-sphere proof claims is not asserted or used as an axiom. Review provenance: mathematical self-audit, exact local Lean kernel and rational scripts; no independent expert review.

Independent Wolfram Language evaluation in this round returned MatrixRank=2 for [[1,2,3],[0,1,1],[1,3,4]], interface sum 0 and receipt (-1,-1,-2) on c=(1,-1,0), and rank 3 for diag(1,0,-2,0,3), agreeing with the rational script. For n=4 the inner-shell thresholds at r=0,1,2,4,8,16 are 6,20,70,924,184756,9075135300. These are exact capacities; no geometric interface estimate is inferred from them.

## 12. Higher-order OpenAI trace jets compiled into actual GST reads
The new `GSTOwnerExoticJetTrace` proves the finite-jet independence mechanism at an arbitrary positive first nonzero order d. For g∈Q[t] with g(0)≠0, consider f=t^d g and sample the powers f^j at degree d i, 0≤i,j<n. The matrix
```
J_ij = [t^(di)] (t^d g)^j
```
vanishes for i<j and has diagonal g(0)^i. Thus rank J=n, including when the first derivative of f vanishes. The proof is triangular induction and exact polynomial coefficients. It applies to finite truncations of a scalar formal arc with known first nonzero order, without convergence or an infinite-dimensional Betti identification.

Crucially, the scalar jet is now compiled into actual readback maps. Start with genuine independent tags and native read maps R_i,r_i satisfying cl0 R_i=r_i cl and r_i e_k=δ_ik. Set
```
R^jet_j=Σ_i J_ji R_i,   r^jet_j=Σ_i J_ji r_i.
```
The class square is preserved by the sum, and r^jet_j e_k=J_jk id. This is an actual native linear-combination law; on projective padding the R_i are genuine algebraic push/read maps and the J_ji are rational. The trace matrix rank and native read identities are therefore **proved**, not both left as external input. `native_source_of_compiled_trace_jet` composes this compilation with the mixed eventual-jet source formula. The genuine repair is the input not produced by this scalar construction.

Wolfram exactly verifies the squared trace of diag(1+u,1):
```
t(u)-t(0)=(2+u)^2/(1+u)-4=u²/(1+u).
```
At sampled degrees 0,2,4,6,8,10 the six power columns have determinant 1; the finite exact rational script checks additional sizes. This links the previously studied exotic-paper squared-trace detector to native GST reads without falsely treating varying matrix traces as varying Betti classes. The original independent tags are not enlarged by the change of read coordinates.

For the rank-free projective swap: the Chow projective bundle formula gives CH^(p+1)(X×P¹×P¹)_Q ≅ CH^(p+1)(X)_Q ⊕ CH^p(X)_Q^2 ⊕ CH^(p-1)(X)_Q. The antisymmetric summand is precisely Z⊗(h₁−h₂); product padding alone cannot introduce a genuinely new original source. A repair using a nontrivial geometric cut, correspondence or auxiliary geometry must establish the actual cycle-valued step. See the owner's atlas route R138 and the exact prior graded padding proof.

The direct weak-GST assembly uses `GSTOwnerExoticStage2G.full_native_orbit_of_exotic_atlas`: once either actual geometric repair certificate is supplied at each weight, the previous numerical/visible native fold spans the ENTIRE genuine original Hodge fiber, using the faithful pairing already required on its actual algebraic source image. This is still the native-linear weakened orbit law. The literal original strict realized-word GSTHypothesis has not been modified. The separate strict assembler, applied to the new all-weight Stage-2G consequence and the strict realized-letter supply, gives the unchanged GSTHypothesis. No strict supply or universal repair is assumed to be proven by this composition.
