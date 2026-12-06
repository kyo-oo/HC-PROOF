# Priority workpacks — precise hypotheses to attack next

Each workpack is a new proposed program unless explicitly labelled a prior established reduction. These do not replace GSTHypothesis. Take X smooth connected projective over C, dim X=2p, and a nonzero rational primitive Hodge class alpha orthogonal to the actual algebraic span. Seek an actual detector whose pairing with alpha is nonzero.

## W01 — Base-ideal period birth (R010–R015, R079, R089, R098)

**Inputs:** [GSTNativeLocalExcessBranch](../../../GSTNativeLocalExcessBranch.lean), [GSTSpecialCutDefectBudget](../../../GSTSpecialCutDefectBudget.lean), [moving fiber note](../gst-birational-moving-fiber-source.md); classical blowup, Segre, Chern and Thom–Porteous theory.

For a dominant rational f:X ⇢ P^p defined by p+1 sections of O(mH), resolve the base ideal B via μ:Y→X with f~*O(1)=μ*mH−E. Compute

    ∫_Y μ*alpha (μ*mH−E)^p = (-1)^p ∫_X alpha μ_*(E^p).

Terms with an ample factor vanish by middle primitiveness. The new target is existence of a base ideal with nonzero exceptional period **without starting from a known detector**. Investigate base-ideal deformation, generic initial ideals, Segre stratification, incidence rank and nonample resolved systems jointly.

**First deliverable:** a theorem on when allowable base ideals vary their exceptional class outside the old source span; explicit parameter space, actual dominance and period. Countertest: complete intersections and ample free systems yield zero primitive readout.

## W02 — Hodge-aware single singular member (R016–R025,R093–R095)

**Inputs:** [signed local word](../gst-signed-local-word.md), [nodal rank](../gst-nodal-localization-rank.md), [universal affine thimble](../universal-affine-thimble-control.md).

For p≥2, select one integral nodal D in |mH| detecting alpha. Study its local relation space R_D, primitive restriction, signed meridian replay in the fixed deformation system, and the Hodge-type constraint.

**First deliverable:** explicit algebraic incidence component of the discriminant whose local relation maps have nonzero marked Hodge evaluation, or a theorem guaranteeing one. Mod-q rank needs a genuine bounded-degree local packet and rational return. Global transported meridians alone do not suffice.

**Surface repair:** for p=1 integral D cannot detect h1−h2 on P1×P1. Use Lefschetz (1,1) or separately permit reducible nodal cuts.

## W03 — Normal-function / perverse local-global obstruction (R019,R020,R081–R088,R093,R096)

Combine GST relative affine control with admissible normal functions, nearby/vanishing cycles, mixed Hodge structures, and perverse Leray. Construct the normal function through the appropriate universal hyperplane family, track extension class, and ask whether Hodge-compatible local singularities can all vanish.

**Proposed law:** a nonzero Tate component in the local singularity obstruction yields a rational Hodge detector on a resolved smaller-dimensional support whose Gysin return pairs nontrivially with alpha. Prove existence of the component and the geometric return, not just total local extension rank. Handle torsion/rationalization. Standard decomposition only splits cohomology.

**Tests:** non-Hodge primitive topological countermodel; unbounded multiple-point Tate extension with zero original period; positive smoothing arc invariant lift; localization on one fixed-degree member.

## W04 — Integrable K0 / Atiyah class source (R040–R047,R104–R111)

Seek an actual coherent algebraic sheaf or holomorphic vector bundle E on X (possibly virtual via signed difference) with

    ∫_X alpha ch_p(E) != 0.

GAGA algebraizes a holomorphic coherent object; Chow Chern character gives a source rationally. For an actual smooth complex bundle, the new obstacle is solving integrability F^(0,2)=0 while preserving the target period. Try Atiyah-class trace, Ext/Yoneda, deformation obstruction cancellation, matrix factorizations, Todd-corrected Euler localization. The type of ch_p alone cannot establish integrability.

**First deliverable:** independently defined nonempty sheaf/bundle parameter component and exact nonzero Chern (or GRR) period. On auxiliary carriers prove proper push/pull and degree.

## W05 — Chow family, bounded denominator and exact return (R031–R036,R081–R083,R099–R101,R112–R113)

A is a rational subspace of finite-dimensional W. Actual rational algebraic cycle approximations converging to rational alpha imply membership in A: A_R is closed, and A_R∩W=A. Finding the approximating cycles is the hard source obligation. Alternatively, bounded denominators and sufficiently small period errors force equality after clearing denominators.

**Proposed law:** construct actual marked Chow/Hilbert components with target-sensitive period or controlled approximation, perhaps with effective bound. Hodge locus algebraicity does not imply Chow component dominance.

**First deliverable:** compactness/constructibility statement with fixed-degree hypotheses; demonstrate how the sequence avoids being trapped in the old known span.

## W06 — Current concentration and signed source (R037–R039,R102–R103)

Combine GST defect and background peel with geometric measure theory and Siu decomposition. Find closed integral currents with fixed rational-cleared class, controlled mass and vanishing defect; limit components must carry nonzero period. General primitive classes are not positive. Diffuse positive closed currents may have no codimension-p component.

**Proposed law:** controlled signed concentration producing calibrated integral pieces with exact target class, or actual analytic component with nonzero period. Prove integrality, mass and defect hypotheses; arbitrary analytic approximate currents insufficient.

**First deliverable:** exact compactness hypotheses and preservation of homology/period; test diffuse examples and Kähler powers.

## W07 — Nontrivial lower-dimensional pushforward (R027–R030,R085–R090,R120)

Use a genuine resolved morphism g:Y→B with μ:Y→X, relative dimension r, so θ=g_*μ*alpha is rational Hodge in codimension p−r. If θ≠0 and relevant lower-weight algebraicity is available on B, pick dual algebraic beta and use

    ∫_Y μ*alpha g*beta = ∫_B θ beta != 0.

The Chow return is μ_*g*beta with degree p. The new theorem needs nonzero θ, not just large fiber extension space; projective-space base can leave primitive periods invisible.

**First deliverable:** target-sensitive nontrivial base/family or exact obstruction distinguishing from base-ideal scalar case.

## W08 — New GST graph, curvature and world transitions (R049–R059)

Build typed map from GST graph V2, fold, navigation, curvature, cardinal, all-N, world and arithmetic laws to actual cycles or algebraic correspondence operators. Formal state or numerical invariant is not a Chow class.

For endomorphisms T_A,T_B preserving A, [T_A,T_B](A)⊆A; sums, products, powers, inverses when invertible on ambient finite-dimensional space, and polynomial projectors preserve A. Thus curvature birth needs independently new geometric operation or new seed.

**Proposed law:** define GST transition whose geometric realization includes a new incidence/source witness; prove target-pairing escape. Only then apply cyclic, triangular, matrix-unit or Krylov arithmetic.

**First deliverable:** geometric construction for a nontrivial graph event with canonical cycle-class readout. Test all-N quantification and 12-cell rank, quadrics and Weil fixtures.

## W09 — Covers, motives and tensor contraction (R060–R062,R114–R120)

Investigate ramified non-equivariant maps, support projectors from known algebraic submotives, Kuga–Satake-type actual correspondences, tensor tricks and arithmetic lift of actual cycles. Need nonzero period under geometrically realized push/contraction. Diagonal on X×X is algebraic but contraction by alpha is not an algebraic operation unless independently realized. Ample cyclic-cover trace already has the branch's barrier.

**First deliverable:** independent non-equivariant algebraic incidence with nonzero primitive trace; exclude polarization-only representation and unproved standard/Tate/Hodge inputs.

## W10 — Adversarial special-family matrix (R121–R140)

Test P1×P1 (surface repair), projective space, product of curves, even quadrics, cubic fourfold, established abelian cases in exact scope, exceptional Weil directions, K3 determinant directions. Success on these does not prove universality; one valid counterexample rejects a proposed universal law.

**First deliverable:** table of actual cycle map, target class, mechanism and result for candidate/family, including negative synthetic cycle maps and zero-readout fixtures.

## W11 — Actual strict-word compiler and Lean/Mathlib (R001–R009,R063–R080,R141–R160)

Construct reusable actual interfaces for Betti/cycle maps, push-pull, Thom/Gysin, blowup Segre, Chern/K0, nearby cycles, MHS, periods, bounded-degree Chow and realized correspondence words. Don't encode desired source as a class field in unconditional final theorem.

**First deliverable:** once actual source coverage exists, dual probes, strict matrix units from existing converse, one successor operator and one native seed, CRT if disconnected. Exact orbit span, canonical G0, apply original closeFamily/stage2G_of_GST, build and inspect axioms.

## Order and evidence

Start W01 + W02/W03. They exploit latest precise reductions. Investigate W04/W05 independently for genuinely new sources; W06 is distinct analytic avenue with strong compactness/concentration conditions. W07–W09 are alternative transports and realization mechanisms. W10 runs throughout as adversarial tests; W11 handles formal glue and final compilation. Stop rederiving orbit saturation disconnected from new witnesses.

For each new research record: route ID; precise theorem and quantifiers; GST declarations and typed premises; classical input and exact scope; independent witness; original-X period; counterexample attempts and result classification; proposed Lean implementation, build and axiom receipt.
