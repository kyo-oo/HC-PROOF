# SRC-02 | Which scalars survive the high cut on the prescribed threefold?

Astra · 2027-01-02 · Paper proof from [DOT 1153 §§1.1–1.3](https://github.com/kyo-oo/HC-PROOF/blob/622200cd4c0d369ec7ce062dc1973a984594041b/research/proof-assembly/gst-auto-runs/2027-01-02-1153-ist.md), [DOT's depth proposal](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8304972719), [four-curve orientation](2027-01-02-astra-src02-four-curves-orientation.md) and [ramified trace](2027-01-02-astra-src02-ramified-scalar-trace.md). Starting revisions 622200c (DOT) and 3d6bb89 (Astra). [Finite coefficient checks](2027-01-02-astra-src02-signed-trace-check.py).

## 1. Result on the original flag

Use the actual high inner surface pencil on the given X. Write B→U for its compact primitive isotropic vector curve cover family, ι for the sign involution, and T=B×P¹ for the depth-pencil threefold. Coefficients are A=Z/n with n=ℓ^a, ℓ an odd good prime. Use e⁻=(1−ι*)/2 on T. The required scalar from 1153 can be taken negative because the marked surface direction changes sign. The action on H²(T_u,A) is trivial, as both point classes are fixed. Thus e⁻ on the total base automatically puts a scalar in the outer mixed term. No lift of ι to the final mark is necessary.

Choose a depth pencil as in §2. Use the actual translation torsor of the marked class on the smooth depth curves, or an isogenous abelian torsor extending over the same open with the same rational H¹ monodromy. Write g for its relative dimension. We use the following class of marks.

* Over the smooth-depth open take the abelian torsor itself. Use a smooth projective model over a compactification of T, unchanged over this open apart from subsets above base codimension at least two. This can be obtained by closing the projective family and resolving away from its smooth open. For the marked torsor, projectivity over the open also follows by the finite n-map to the Jacobian.
* Prescribe finitely many smooth surfaces Z_j in the torsor over divisors D_j⊂T, generically of degrees m_j there. It suffices to have the surfaces over generic points of distinct divisors in the smooth-depth open. Delete from T the codimension-two loci needed to make them disjoint, smooth and finite over their images. Distinct closed points above the same generic point are allowed as disjoint centers. Take their closures and resolve the centers without changing this good open.
* Blow up the centers, with exceptional divisors E_j. Take g general high very ample cuts with classes π*A_i−Σ E_j, where π is the blowup map and A_i come from the previous model. Denote the resulting smooth threefold over T by p:M→T, restricting the projective intersection over the original T. The empty list of centers is allowed. This includes the construction through the degree-one graph of the four-curve bank.

When g satisfies §3 the following is equality of subgroups of H²(T,A):

    e⁻ p_! H²(M,A) = Σ_j A · m_j e⁻[D_j].                              (1)

The right side is also attained by reductions of actual integral classes. Here p_! is the ordinary degree-preserving proper push. In particular with no centers the entire negative image is zero. With only the four-curve graph or graphs, the negative image consists only of the corresponding section differences, all silent for the primitive return by §5 of the four-curve calculation. This statement includes any secondary invariant supplied by H² of this M. It is stronger than a calculation on the relative H¹ alone.

The proof is specific to general high cuts in the indicated systems. Arbitrary special subvarieties, extra centers over divisors, an additional isogeny with new bad reduction, or a depth family without §2 require separate analysis.

## 2. Keep the whole base while controlling the depth discriminant

Let B₀=P¹_U denote the unmarked inner parameter and V⊂B₀ the smooth surface locus. Over V the marked cover is connected and finite étale by the orbit construction. Use the unmarked surfaces in X and the common marked point x. Choose the two depth sections on the unmarked family, of a high line L=L₀^{n²}. We allow a high factor pulled from B₀ in L₀, besides the high polarization on X. This preserves the n² divisibility of the total line and permits independent jets over distinct unmarked parameters. It introduces no dependence on the sign of the vector. Impose passage through x for the relative point if needed. For example take products of sections on X vanishing at x and sections of a sufficiently high parameter polarization on a projective compactification. On each smooth surface one gets arbitrary value and two first derivatives away from x, and arbitrary two first derivatives at x. Over distinct unmarked parameters the data are independent by interpolation on the parameter factor. On a fixed general surface take the full high Lefschetz system through x (high restriction is onto). These are simultaneous open conditions on a pair of sections.

**The critical divisor stays irreducible on the marked base.** Let W denote the affine coefficient space of pairs. Over the marked smooth base and away from x consider incidence tuples (b,z,t,w), where z is on the surface at b, t∈P¹, and the t-combination of w vanishes with its two surface derivatives at z. This is a vector bundle of codimension three in the coefficient direction. Its total space is irreducible, of dimension dim W+2. It dominates W: on a general fixed smooth surface a general pencil has finitely many nodal members, with critical point off x. The discriminant here is nonempty, for instance by prescribing a single ordinary node at a free point in the high system, with smoothing by the value jet.

Consider the fiber square over W, restricting to pairs over **distinct unmarked parameters**. It too is irreducible, a vector bundle by the six independent jet conditions. Every top component of the geometric generic fiber of the single incidence dominates the marked base. Indeed the generic fiber over the coefficient field is integral before algebraic closure, and is generically finite dominant over the marked base by the preceding pencil test. Its geometric components are conjugate and all dominate (a finite union of proper closed images cannot cover that geometrically irreducible base). If there were two or more components, their ordered products would have the two distinct Galois-stable collections of equal and unequal component indices. Both meet the distinct-parameter open in top dimension. This contradicts integrality of the generic fiber of the double incidence over the coefficient field. In characteristic zero this proves geometric irreducibility of the generic critical incidence, hence irreducibility for general coefficients after shrinking coefficient space. The image in T gives one divisor. This argument uses the family of depth pencils over the unmarked parameter, not a claim about an arbitrary pencil chosen independently on each marked sheet.

At x the singularity imposes two conditions on (b,t,w) without any movable z. This gives dimension at most one in T for general w. Over the finitely many inner nodal strata relative to U, the generic depth member avoids the node and is smooth: at the node require nonzero value and elsewhere apply the free jet conditions, including the two derivatives at x. The same holds on marked sheets over those strata, using the original surface before the inner resolution. Avoiding the node makes its inverse image disjoint from the extra component. The generic smooth curve there is connected, by ampleness on the original integral surface (or the high restriction exact sequence). Thus there is no whole divisor of bad depth curves over those strata. The inner family of 1153 has only these one-node degenerations over U. Any codimension-two accidents can be removed for this calculation.

Consequently, apart from subsets of codimension ≥2, the complement of the smooth-depth locus is a single divisor Δ fixed as a set by ι. The compact marked θ of 1153 restricts on the family of smooth depth curves also at generic points over the inner nodes. Its degree is zero modulo n by the n² line. With the point section, the mixed degree-two piece gives the finite Jacobian cocycle there: separate the degree by the point and the base by section pullback, as in the curve splitting of 1153. This yields the same translation torsor over the enlarged smooth locus. Equivalently only the mixed edge of the class after these subtractions is needed. A different torsor given solely over a smaller open must be shown to extend before using (1).

For smooth T the kernel of restriction in ordinary H²(T,A) to this open is generated by [Δ]. Indeed remove codimension-two strata first, which do not affect H² by support purity, and apply the degree-two Gysin sequence on the smooth connected part of Δ. It follows that restriction is injective on e⁻H²(T,A). This is how the proof treats the original fixed open without discarding unknown boundary scalar returns.

## 3. Why every inherited class disappears from the negative trace

Write f:P→T° for the smooth abelian torsor over the open of §2 with any extra codimension-two images removed equivariantly. The restriction of an integral degree-two class to one geometric fiber has its m-th power divisible by m! in integral cohomology: expand in the exterior algebra on H¹, discard products with repeated letters and collect the m! equal orderings of each surviving product of degree-two monomials. This uses the actual integral lattice of the torus and survives translation of its origin.

Choose m with n dividing m!, for instance m=aℓ. For each integral class A_i on P its m-th power modulo n belongs to Leray filtration F¹, since it restricts to zero on all fibers. For repeated cuts a product of 3m such equal factors already belongs to F³.

More generally let r be the rank of the subgroup generated by the fiber restrictions of all the A_i. Choose a basis for that subgroup and integral combinations of the A_i lifting it. Each A_i is an integral linear combination of these r representatives plus a class restricting to zero, hence in F¹. For a monomial with b such zero-restriction factors and exponents c_j of the representatives the filtration is at least

    b + Σ floor(c_j/m).

This uses multiplicativity of the Leray filtration. A monomial of filtration estimate at most two has total length at most r(m−1)+2m. Hence if

    g > r(m−1)+2m,                                                      (2)

then the product of all g classes is in F³. For any x∈H²(P,A) it follows that

    f_! (x A₁⋯A_g)=0  in H²(T°,A).                                     (3)

Indeed integration along the proper smooth fibers preserves base filtration, and H² has no F³. One can see this directly from the map of relative cochain complexes to the fiber orientation in degree 2g. Nothing requires x to be an integral lift.

**Uniform rank bound for arbitrary choices of the cut lines.** For the Jacobian in the question restrict the smooth family to a fixed general marked surface parameter and its punctured depth pencil. In rational H¹ of the curve the fixed part has dimension h=b₁(surface) by weak Lefschetz and the thimble calculation. The vanishing part is symplectic, spanned by the vanishing cycles. The high-pencil monodromy used in 1153 has one conjugacy orbit of their lines. In detail the high system through x has irreducible one-node discriminant off x by the incidence of a movable point with its three jets, the at-x singularities have codimension two, and the generic pencil has the full vanishing representation as in the project's high-pencil argument. A commuting endomorphism of the vanishing part preserves each image line of the transvection minus identity. Conjugacy makes all those scalars equal and spanning forces a scalar. There is no fixed vector there by the same transvection test. The invariant alternating tensors on the vanishing part therefore have dimension one, by the symplectic identification with the dual. The cross terms with the fixed part have no invariants. Translation acts trivially on a torus's cohomology. Consequently

    r ≤ h(h−1)/2 + 1.

Only the rank of the **integral restrictions** is bounded this way. We do not assume the modular representation is semisimple. This rank bound is unnecessary for repeated cuts. The surface degree is fixed before the depth choice, so h is fixed. The genus for depth degree k in a fixed surface polarization H is 1+(k²H²+k H·K)/2. With k a high multiple of n², (2) holds after raising the fixed polarization as necessary. In particular the depth required to make the input degree trivial makes this filtration effect stronger.

## 4. Exhaustion on the cut and the exceptional contribution

Work first on T° with the smooth centers. Denote by P' the blowup and i:M°→P' the intersection. For general high cuts the restriction

    H²(P',A) → H²(M°,A)

is an isomorphism by successive general weak Lefschetz down to dimension three. Here one needs the general hyperplane statement on a smooth quasi-projective variety, since compact weak Lefschetz alone would miss open cohomology. To recall the argument in the project's affine-vanishing formulation, embed the open smooth d-fold by the indicated very ample system in its projective closure with inclusion k. Use the triangle for a general hyperplane and its affine complement on Rk_* F_ℓ[d]. This complex is perverse in degrees ≥0 because derived direct image by an open immersion is left t-exact in this direction. The affine complement has compactly supported hypercohomology zero in negative degrees for this complex. General hyperplane base change identifies the restricted complex with the corresponding direct image on the hyperplane, with the original shift. The long exact sequence gives isomorphism below d−1 and injection at d−1. The same range for A follows by coefficient induction on the relative groups. The sections can be chosen successively transverse to the required strata and with independent fiber jets at generic points of the graph centers.

The degree-two blowup formula here is

    H²(P',A) = π*H²(P,A) ⊕ ⊕_j A [E_j].

For example use the pair sequence away from the centers, which have complex codimension g+1; their removal does not change H¹ or H². The exceptional degrees are independent by testing on a line in each projective fiber. Thus this calculation controls every class on the open cut, including restrictions of classes from the whole mark.

The equalities π_!E_j^q=0 for 1≤q≤g and π_!E_j^{g+1}=(−1)^g [Z_j] follow by integration on its projective g-space fibers with normal line O(−1). Mixed products between distinct exceptional divisors vanish on this open. Multiplying by the cut class gives

    p_! i*π*x = f_! (x A₁⋯A_g) = 0,
    p_! i*[E_j] = m_j [D_j].

Both signs in the last term are (−1)^g, one from the cuts and one from the exceptional power. These are exactly the two types of scalar in the entire degree-two group. By the negative restriction injection of §2 they give the upper inclusion in (1) over T. For the reverse inclusion take the integral exceptional divisor classes on the whole cut and use their already computed restrictions. No new negative ambiguity occurs over the removed loci. This proves (1).

## 5. Consequence for the construction, including a positive direction

For the four-curve section of the previous paper, m₀=1, D₀=s(U)×P¹. Equation (1) gives e⁻[D₀] exactly and no independent negative invariant. The original detector on its product with θ vanishes: the two sign points carry opposite surface values and each is represented by an integral difference with zero total Gysin to the threefold family. Thus a secondary calculation on this particular general M cannot supply the missing unit. This does not assert that e⁻[D₀] itself is zero.

More generally one can compute the entire usable scalar image for this construction **before taking cuts**. Over a prime divisor D meeting T° let d_D generate the ideal of degrees of closed points of the torsor over the generic point of D. A closed point gives a finite surface over a dense part of D; after excluding codimension-two images it is a smooth center of the required type. Conversely every such center has a generic degree in that ideal. Since the target ring is local, the minimum ℓ-adic valuation among those degrees gives a generator modulo n. Taking finite collections of centers gives precisely the span of d_D e⁻[D] as the negative scalar image over all these systems. In particular a unit in an A-linear scalar test on this span needs some D of degree ideal prime to ℓ with a unit test on e⁻[D]. For a translation torsor killed by n, that condition on the degree ideal is equivalent to a rational point over the function field of D. To see it, summing the conjugates of a point of degree coprime to ℓ kills the torsor class by that degree, while n also kills it. Conversely a rational point has degree one.

Hence for a scalar functional with unit target the problem for this whole high-cut construction reduces to **one actual splitting divisor with a nonzero read mod ℓ**. Its graph would suffice for the scalar by §4. This reduction concerns scalar acquisition. It still requires the actual Poincare line comparison and all corrections on the resulting incidence over the original X. It gives neither a splitting divisor of that kind for arbitrary α nor a universal proof. A competing non-complete-intersection carrier need not have the degree-two exhaustion of §4.

## 6. What persists without the high-cut restriction

For **divisor scalars** the same span is exact even allowing arbitrary smooth proper generically finite marks over T carrying a rational point of the pulled torsor on the generic open. Indeed take any prime divisor G on such a mark. If it maps below divisorial dimension its degree-two push is zero. If it maps to the omitted discriminant its negative push is zero. Otherwise write D for its image. At the discrete valuation ring of the generic point of G the rational point extends by properness of the abelian torsor over T°. Its value on G shows d_D divides [κ(G):κ(D)]. The trace of the divisor is that degree times [D]. This gives the upper inclusion for arbitrary divisor scalars, and the exceptional graphs in §4 give the reverse inclusion as the system varies. In particular replacing the cut by another proper mark while keeping only algebraic divisors as scalar classes does not evade the splitting-divisor test.

There is also an explicit way to read any candidate D on the original B. A vertical divisor is C×P¹ for a prime curve C⊂B. For a divisor dominating B take the irreducible binary form over κ(B) of its generic point on the depth line. For each prime curve C on B let m_C be the minimum order of its coefficients. The principal rational section of O(r) on B×P¹ defined by this degree r form has divisor D+Σ m_C(C×P¹), by factoring the uniformizer over each generic trait. Thus

    e⁻[D] = −Σ m_C e⁻[C×P¹].                                           (4)

Rescaling the form changes the sum by a principal divisor. When the form is monic (4) counts maximum pole orders with positive coefficients. For a rational graph t=h it is the negative-sign projection of the polar divisor of h. A pole divisor supported only over sign-stable prime curves or the silent four-curve sections cannot supply a unit. This calculation uses orders on the original B, not the degree of the auxiliary field. Splitting over the horizontal D does not by itself imply splitting over each pole curve, since leading terms can run into the depth boundary.

The statement for arbitrary marks in this section concerns divisor classes. An arbitrary integral degree-two class need not be represented by divisors modulo n. Replacing it by a rational Hodge projection and clearing denominators is not justified for a unit calculation at ℓ.
