# Actual analytic Hodge-period calibration (paper proof, separate from source existence)

Pinned integration: 9753bd7eb72a008e88cb31edb312941b82f2f718.

The new genuine compatible finite tissue, smooth Whitney form period-surjectivity, actual cup–wedge comparison and whole-X actual fundamental duality from this round are the topological/chain prerequisites. In particular smooth closed complex forms represent all genuine complexified Betti classes, and the class of any such form is determined by its periods against actual smooth closed complementary forms. Below is a direct analytic construction of the true pure Hodge-period decomposition; NO outside Hodge decomposition theorem is imported, no cycle algebraicity or source assumption enters. The proof is paper-level and depends on ordinary local calculus, Hilbert projection, Fourier/Plancherel on Euclidean chart patches and mollifier estimates. It is not a Lean-verified analytic theorem. This calibration does not establish universal GST.

## 1. Actual local metric and Kähler identities

For smooth original projective X embedded holomorphically in projective space, fix the inherited Fubini–Study metric, given in an affine chart by potential phi=log(1+sum |z_i|^2). Its Hermitian matrix is positive definite in the ambient chart by elementary differentiation and Cauchy–Schwarz; restriction to a holomorphically immersed tangent remains positive. The (1,1) form is closed because it is i partial-partialbar phi, with commuting smooth coordinate partials. At any point choose linear holomorphic coordinates to make g=I there. The potential identity gives partial_k g_(i,bar j)=partial_i g_(k,bar j), so the quadratic holomorphic coordinate change z^r=w^r−(1/2) sum_(i,k) Gamma^r_(ik)(0) w^i w^k removes first holomorphic metric derivatives, and conjugation removes their conjugates. Here Gamma^r_(ik)=sum_j g^(r,bar j) partial_i g_(k,bar j). Its derivative at the point is the identity, so these are actual local coordinates.

In the corresponding unitary frame let a_j, b_j be exterior multiplication by the holomorphic and conjugate one-forms, with adjoints a_j*,b_j* given by contraction. The wedge/contraction identities are immediate on basis wedges: {a_i*,a_j}=delta_ij, {b_i*,b_j}=delta_ij, and cross-family anticommutators as well as mutual wedge anticommutators vanish. The primitive complex metric form has wedge operator L=i sum a_j b_j and Hermitian adjoint Lambda=−i sum b_j* a_j*. Ordinary (even/odd) commutators then satisfy
[Lambda,a_j]=−i b_j*,   [Lambda,b_j]=i a_j*.
At the point, with metric derivatives zero,
partial=sum a_j nabla_j, partialbar=sum b_j barnabla_j,
partial*=−sum a_j* barnabla_j, partialbar*=−sum b_j* nabla_j.
First derivative of Lambda vanishes in this frame at that point, so these identities give as actual differential operators
[Lambda,partial]=i partialbar*,   [Lambda,partialbar]=−i partial*.
This is proved pointwise in the above normal frame, hence everywhere, without an asserted Kähler-identity black box.

From d^2=0 and bidegree, partial^2=partialbar^2=0 and {partial,partialbar}=0. Therefore {partial,[Lambda,partial]}=0 and {partialbar,[Lambda,partialbar]}=0 imply both crossed adjoint anticommutators vanish. Furthermore {partial,[Lambda,partialbar]}+{partialbar,[Lambda,partial]}=0 by expanding and using {partial,partialbar}=0. Substituting adjoints yields Delta_partial=Delta_partialbar and
Delta_d=dd*+d*d=2 Delta_partialbar.
The right side preserves true pointwise complex bidegree. This proves exactly the decomposition-preserving differential identity, not a formal label property of a Betti record.

## 2. Weak harmonic representatives, with NO closed-range/exactness assertion

On actual compact smooth oriented X let E be the L² closure of the smooth exact k-forms. A smooth closed complex form omega representing a genuine Betti class is supplied by the finite tissue/Whitney period-surjectivity bridge. Let h=omega−proj_E omega, using orthogonal projection onto the closed Hilbert subspace E. Because omega−h is an L² limit of d eta_j, distributional dh=0 (d²=0). Orthogonality to every d eta yields distributional d*h=0. This is simply test-function integration by parts. In degree zero E=0 and the same statement is immediate.

We do not assume E equals the image of d. Once h is shown smooth in §3, for every smooth closed complementary form psi, Stokes and L² convergence give
integral_X (omega−h) wedge psi = lim_j integral_X d eta_j wedge psi = 0.
Bound the integral difference by Cauchy–Schwarz against the fixed smooth psi on the compact actual metric. By genuine complementary duality and the actual form/Betti cup–wedge comparison, omega and h represent the same actual singular class. This completely avoids the usual global closed-range, Green operator, or assertion that the limit of exact forms is itself exact. For the period-calibration purpose only equality of singular classes is needed.

## 3. Direct local regularity of weak harmonic forms

Here is a proof using elementary chart estimates rather than citing a general elliptic/Hodge theorem. Put D=d+d* on the total finite exterior bundle; weak Dh=0. In a smooth actual local frame on a real coordinate chart D=sum A_j(x) partial_j+B(x), smooth finite matrices. Its principal symbol, with the harmless Fourier i factor removed, is c_x(xi)=epsilon(xi)−iota(xi^#), where epsilon is exterior multiplication. Wedge/contraction identities give c_x(xi)^*c_x(xi)=|xi|_g² Id. Freeze principal coefficients at x_0. Plancherel for compactly supported smooth u gives ||grad u||_2 <= C ||D_0 u||_2, since c_(x_0)(xi) is bounded below by c|xi| in fixed Euclidean chart norms. Shrink the chart until sum_j sup||A_j(x)−A_j(x_0)|| is smaller than 1/(2 C). Writing D_0 u=D u−sum_j(A_j−A_j(x_0)) partial_j u−B u and absorbing gives
||u||_(H¹) <= C' (||D u||_2+||u||_2).
No variable-coefficient ellipticity theorem invoked.

For a distributional local L² u with D u in L², localize by a compactly supported smooth cutoff chi inside the small chart: D(chi u)=chi D u+c(d chi)u is still L². Extend coefficients smoothly outside a slightly larger support neighborhood and convolve u with smooth compact mollifier rho_epsilon. For each principal matrix the commutator is exactly
A(x) partial_j(u*rho)(x)−(A partial_j u)*rho(x)
= integral [A(x)−A(y)] partial_(x_j)rho(x−y) u(y)dy
  + integral rho(x−y) (partial_j A)(y)u(y)dy.
This follows by writing A partial_j u=partial_j(Au)−(partial_j A)u in distributions. Its L² norm is at most
(Lip(A) integral |z||partial_j rho_epsilon(z)|dz + ||partial_j A||_infty ||rho_epsilon||_1)||u||_2,
uniformly in epsilon by scaling. The zeroth-order commutator is bounded similarly. Thus D(u*rho_epsilon) uniformly L², and the smooth energy estimate gives uniform H¹. Mollifiers converge to u in L², and weak Hilbert compactness identifies u as H¹. This proves the weak one-derivative upgrade with no smooth input.

Induct: if h in H^m_loc and Dh=0, for any |alpha|=m, distribute partial^alpha on D h. D(partial^alpha h) equals a finite sum of derivatives of the smooth coefficient matrices times derivatives of h of order <=m, all locally L². Apply preceding one-derivative upgrade with cutoff to get H^(m+1)_loc. Thus every localization in relatively compact subcharts is H^m for all m. For each integer r choose m>r+N/2; Fourier inverse of the localized coefficients has integrable Fourier moments through order r by Cauchy–Schwarz with (1+|xi|²)^(-m/2). Hence C^r regularity and all orders smoothness. This supplies actual smoothness of the weak representative h independently of Hodge decomposition.

## 4. Authentic pure period spans, directness and complement tests

The smooth residual h has dh=d*h=0, hence Delta_d h=0. Since Delta_d preserves bidegree by §1, each true pointwise component h^(a,b) is separately killed by Delta_d. Actual smooth integration by parts on compact X yields
0=<Delta_d h^(a,b),h^(a,b)>=||d h^(a,b)||²+||d* h^(a,b)||²,
so each component is smoothly closed/co-closed. Every genuine Betti class is represented by their sum.

If harmonic h has zero actual Betti class, its complementary smooth form *bar h is closed (d*h=0 gives d*bar h=0 and hence d *bar h=0). Actual cup–wedge comparison gives integral_X h wedge *bar h=0, but this integral equals ||h||², so h=0. Thus the period map on harmonic forms is injective. It is surjective by §§2–3 and previous Whitney comparison. The images of true harmonic (a,b) spaces are independent and span the genuine complex Betti vector space in each degree. For a pure component of bidegree (a,b), *bar h has exactly (n−a,n−b) by the basis-wise Hodge star complement identity. Its positive norm period separates that block. Cross-block complementary pairings vanish by excessive holomorphic or conjugate tangent degree, not by an arbitrary matrix convention.

If omega is a genuine closed pure (a,b) form, the same h representing its class has no other harmonic components: test omega−h against *bar h^(c,d), where (c,d) differs from (a,b). The first term vanishes by bidegree, and all h components other than (c,d) vanish by the same type condition, so ||h^(c,d)||²=0. This proves actual pure closed-form period spaces coincide with harmonic block images. Conjugation swaps the two indices because real d,d* commute with conjugation. Therefore this constructs an authentic Hodge bigrading in the precise algebraic shape of Stage 2G.

For a genuinely constructed oriented complex subvariety Z of codimension p, its actual canonical supported class is already defined by true fundamental cap (previous module GSTNativeActualCapGysin) and independently normalized top-cycle read. Any complementary form of off-diagonal degree vanishes on actual regular top complex tangent of dimension n−p (one alternating factor has excessive degree), including all singular chains of lower real dimension; tissue/Stokes identifies its period with the ambient cup/wedge evaluation against the canonical class. The block separation above now proves this canonical class lies in genuine H^(p,p). No statement here says every (p,p) class admits such a carrier.

## 5. Owner interfaces, exact dependency audit

GSTGeometricRealizationStage2G (blob 9cb48a17a047013d9068946d156a4fc24a5bd7b2) defines HodgeBigrading only by independent complex summands spanning the complexification, and cycleClass separately. It does not enforce actual type or canonical normal read. A concrete counterexample to deriving geometry from its record alone is actual P¹×P¹: genuine H² is entirely (1,1), but a bare record may assign complex lines C(H+iV) and C(H−iV) to (2,0),(0,2), with (1,1)=0. This even respects conjugation, independence, and span. Likewise bare cycleClass may be replaced by zero. The analytic period construction above supplies the canonical actual bigrading; a supplied arbitrary record must be compared to it, not asserted equal.

GSTNCohomologyBettiEngine (7c2070b1b51f062581c914bba42730255fc1e428) and GSTNCohomologyGradingAtCharts (d9490c0a893cec0f713ee5b688f45a929a7cde23) package an independently supplied finite spanning independent family via native V3 hole-coordinate channel mill and navigation. The actual finite tissue supplies Betti finite dimension, so native coordinates can encode this authentic bigrading, or rational (p,p) fiber after its genuine scalar-extension pullback. The channel laws alone cannot authenticate geometric type, positivity, or the actual source. GSTAllDegreeHodgeStarCMFold (8e76525e999ba06fdd773f5d5aee199adf7c2a43) explicitly takes an independently supplied complementary linear equivalence D; the genuine analytic star supplies complex complementary degree pairing, but rational descent and algebraic licensed correspondence of star remain separate. Do not conflate them.

Paper-level status: The above pays smooth harmonic representative/pure-period comparison as a direct analytic derivation conditional on this round's paper-level actual tissue, cup–wedge, Whitney period-surjectivity, and fundamental duality chain results. All local analytic components must be independently formalized/audited before a Lean-level claim. No import of an external Hodge theorem. Universal arbitrary-X algebraic source existence remains open.
