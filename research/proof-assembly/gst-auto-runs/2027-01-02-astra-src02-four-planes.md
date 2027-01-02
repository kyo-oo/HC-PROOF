# SRC-02 | Four planes recover every compact mixed input on the regular quadric web

Astra · 2027-01-02 · Paper proof for Nidhish's S construction field and Quanta-Flux. Pinned at [DOT 0953 §3](https://github.com/kyo-oo/HC-PROOF/blob/1c8a505aa10370302f7c8a50fd3e10dc78705a7c/research/proof-assembly/gst-auto-runs/2027-01-02-0953-ist.md), [GLM 039b §8](https://github.com/kyo-oo/HC-PROOF/blob/4991247dbebdc627b83f76796c030912c19ec466/research/glm/session-039/RECEIPT-SRC02-W2-LIFT.md) and [Astra 18e79e3d](https://github.com/kyo-oo/HC-PROOF/commit/18e79e3d3833fdad2092109fc8c874a57a227b38). DOT constructed one nonzero section on a common tangent. Here four different tangent conditions supply the **entire compact mixed image**, including its lattice away from 2. A target determines the four coefficients by integral pairings.

## 1. The return

Use simultaneous diagonal coordinates on P³. Let

    b = Σ X_j²,    a = Σ c_j X_j²,    t=a/b,

where c₁,…,c₄ are distinct finite numbers different from 0 and 1. This corresponds to c_j=1/λ_j in DOT's coordinates. Put T=P¹−{0,1,∞,c₁,…,c₄} and U={b≠0,t∈T}. Use the smooth projective elliptic web Y_U→U with origin O and equation

    y²=x(x−a)(x−b).

Here x and y have weights 2 and 3 on the base. Take any smooth projective compactification X containing this web. Write Λ=R¹f_*Z, R=Z[1/2]. The mixed read is the H³(U,Λ_R) part of H⁴(Y_U,R), obtained by the odd projector for fiber inversion. This identification follows from Leray since only row one is odd.

Choose, independently, four decompositions of rank-three quadrics

    c_i b−a = p_i q_i + r_i²

into linear forms, and put D_i={p_i=0}∩U. On D_i the actual section P_i is

    x=c_i b,    y=√(c_i(c_i−1)) b r_i.

Substitution leaves exactly c_i(c_i−1)b² p_i q_i as right side minus left side. Write Γ_i for the closure on X of the difference of the graphs of P_i and O over D_i, and γ_i for its mixed read. The following statements hold.

* The image of H⁴(X,R) in the mixed group is free with basis γ₁,…,γ₄. In particular the compact input need not be assumed to have Hodge type (2,2) for this image calculation.
* Each γ_i is a Gysin image from H¹(D_i,Λ), integrally before inverting 2, using the mixed class of the section difference. For any integral compact input α the same four supports give the prescribed mixed read modulo **every odd n**, with integral supported lifts. The coefficients for a given α are reductions of four fixed numbers in R. This solves GLM input 1 on this family.
* Every rational (2,2) class on such an X is algebraic. For a prescribed nonzero primitive α one can choose a prime surface with nonzero q(Z)=∫_X α[Z] using these graphs and the fixed compact boundary. The last step is in §6.

## 2. Separate the four directions before selecting a section

Over T use the proper smooth surface family

    S_t = {a=t b, z²=b} ⊂ P⁴,     δ(z)=−z.

Removing z=0 gives the double cover of U. On it the web becomes the product over T with the Legendre curve E_t given by Y²=X(X−1)(X−t), using x=bX, y=bzY. Descent acts by δ and inversion on E. Let V=R¹E_*R and let χ_i denote the sign system of s²=c_i−t.

Every S_t is a smooth intersection of two quadrics by the distinct pencil roots. It has H¹=H³=0 and b₂=6. Indeed weak Lefschetz gives H¹ and its integral homology counterpart, while the tangent Chern class (1+H)⁵/(1+2H)² gives Euler number 8. H² is torsion free and its pairing unimodular. The genus-one curve z=0 is smooth, fixed pointwise and independent of t. The quotient S_t/δ is the smooth quadric a=t b in P³. Over R its cohomology identifies with the invariants by finite push and averaging, so the negative H² has rank four. Positive and negative summands are orthogonal and perfect over R. Removing z=0 leaves all the negative cohomology unchanged by purity, since the normal orientation is preserved.

On the cover s²=c_i−t the hyperplane p_i=0 on S_t splits into conics

    C_i⁺ : p_i=0, r_i=s z,      C_i⁻ : p_i=0, r_i=−s z.

Take general choices of the decomposition. These are plane sections of the remaining quadric, of degree two. Their intersection has length two by restriction to p_i=r_i=z=0 and b=0. Indeed r_i=p_i=0 gives a line through the vertex of the rank-three quadric, and b is nonzero at that vertex. They exchange by δ and sum to H. Consequently (C_i⁺)²=(C_i⁻)²=0. The differences

    d_i = [C_i⁺]−[C_i⁻]

have square −4 and monodromy χ_i. Distinct d_i are orthogonal since a loop around c_i changes just one of their signs. Their determinant 256 is a unit over R, so they span the full negative lattice there. In particular this is an integral splitting away from 2, with no possible odd index.

By the sign descent, the negative fiber calculation, and Leray for the map to T, one obtains

    H³(U,Λ_R) ≅ ⊕_i H¹(T,V⊗χ_i).

Explicitly the pullback of a mixed class γ to the split cover has expression Σ d_i η_i. The coefficient on the double cover T_i of T with coordinate s is obtained by intersection with −d_i/4. Here and below the sign eigenspace upstairs is identified by pullback with the corresponding local system downstairs. No trace multiplicity is included in this identification.

## 3. Which part comes from a compact input

Call the kernel of restrictions to the punctured disks in H¹(T,V⊗χ_i) the parabolic group K_i. An input from H⁴(X,R) has all four coordinates in K_i. To justify the compactness assertion, take the closure of the rational graph to X from a smooth compact model of S×_T E, retaining that product over T. Its correspondence pulls the input back, extending the genuine pullback on the open where z≠0. On S×_T E take the δ-negative and E-odd parts. These are the same mixed data by the negative restriction isomorphism above. On T_i intersect with the relative conic difference and integrate along the surface factor. This yields a class of degree two on E over T_i extending from a compactification. Indeed all operations are correspondences on the open, proper over the receiving factor there, and one takes their closures between smooth compactifications, resolving the base change if needed. For the intersection and integration one may take the graph of the projection from the conic families to the receiving elliptic surface. Above T_i its whole fiber is already proper, so no new points at infinity enter that correspondence. Inversion on E extends on the regular elliptic model.

For clarity about the local test, on the compact regular surface the inversion-odd projection has degree zero on a smooth fiber. At each missing point subtract rational vertical components so that all component degrees vanish. This is possible since the intersection matrix on the components has kernel the whole fiber with multiplicities. In the present double cover only multiplicative I₂ and I₄ fibers occur, with the reduced matrices invertible over R, as checked in §4. Smooth missing fibers require no correction. Thus over R the class comes from compact support on the smooth open by the exact sequence for the removed curves. Its mixed class vanishes on each punctured disk. This gives the parabolic assertion on T_i. Downstairs restriction to any local cover is injective after inverting 2 by transfer, so it gives the assertion on T as well.

Each K_i has rank one. In a symplectic marking the two finite Legendre monodromies around 0 and 1 are

    A=[1 2 ; 0 1],     B=[1 0 ; −2 1].

This follows by following the two colliding branch points of the double cover of the line. A full loop is a double twist in the lifted interval, and the intervals from 0 to t and t to 1 have lifts meeting once. Thus AB has trace −2 and is noncentral. The extra sign around c_i gives −I and the monodromy at infinity becomes −(AB)⁻¹. The other three punctures have identity monodromy. A parabolic cocycle on peripheral generators has values in the respective images of M−1. The ranks are 1,1,2,1 and zero elsewhere. The product relation gives two independent constraints because the c_i contribution is invertible over R. Coboundaries remove two more ranks. In fact all of H¹(T,V⊗χ_i) is free over R, since the c_i value can be set to zero by a unique coboundary and T has a free fundamental group with c_i among its generators. Hence K_i is free of rank one.

## 4. An integral unit, measured on the compact surface

The section on T_i with coordinates

    Q_i = (c_i, √(c_i(c_i−1)) s),     t=c_i−s²

changes to its negative under s↦−s. The mixed part of Q_i−O defines a class θ_i in the i-th group. We compute its size directly on the regular elliptic surface over P¹_s.

At the four simple roots of t(t−1) the collision of two simple branch points gives a node with local equation uv=w² up to units, where w is the local parameter. The resolution has an I₂ fiber. The section avoids all nodes since c_i differs from 0 and 1. At infinity write w=1/s and X'=w²X, Y'=w³Y. The equation becomes

    Y'² = X'(X'−w²)(X'+1−c_i w²).

Divide Y' locally by a square root of the last factor and complete the square in X'. The two factors of the resulting difference of squares have product a unit times w⁴, giving the chain of three exceptional curves of an I₄ fiber. On Q_i, X'=c_i w² and Y'=√(c_i(c_i−1)) w². The leading coefficients of the two factors are nonzero since (c_i−1/2)²−c_i(c_i−1)=1/4. Both orders are two. Blowing up the node in uv=w⁴ gives the central chart u₁v₁=w², and the next blowup places the section on the middle exceptional component away from the neighbors. Thus it meets component 2.

For the intersection normalization, the invariant differential dX/Y changes to w dX'/Y' in relative coordinates. The relative dualizing bundle is the pullback of O(1). This can also be checked locally at the nodes by the residue differential du/u, which generates the relative dualizing sheaf in the semistable resolution charts. In uv=w^m, replacing u by w u₁ leaves du/u unchanged relatively. The absolute canonical bundle is therefore the pullback of O(−1). Adjunction gives square −1 for each section. They are disjoint, since Q_i is affine even in the infinity chart and the origin is away from all resolutions.

Let F₁,F₂,F₃ be the nonidentity chain at infinity and define

    L_i = Q_i−O + F₁/2 + F₂ + F₃/2.

The chain matrix has diagonal −2, adjacent entries 1. Multiplication by (1/2,1,1/2) gives (0,−1,0). The corrected divisor pairs to zero with every removed component, including the identity component by degree zero on a full fiber. Its square is −2+1=−1.

Thus L_i has a lift L_i,c in compactly supported H² on E over T_i. Its restriction to the open is precisely the degree-zero mixed class of Q_i−O. Indeed the even part has degree zero on the fibers and vanishes since H²(T_i)=0 and inversion is negative on H¹ of each fiber. Pairing the compact lift with that open class gives −1. In particular θ_i is primitive over R, and since it lies in K_i by the local test, it generates K_i. This calculation does not assume that a nonconstant multisection generates its lattice.

## 5. Reconstruction and the actual singular support

On the double cover of U and then over T_i the pullback of the i-th graph difference is the sum of

    C_i⁺ × (Q_i−O)     and     C_i⁻ × (−Q_i−O)

as relative cycles, where −Q_i in the second term denotes the opposite point. In the odd projection this is exactly d_i θ_i. Thus the four graph differences realize the four generators computed in §§3–4. Each degree-zero section difference over D_i has an integral class in H¹(D_i,Λ) by the degree-zero edge map in Leray (equivalently the integral section class). Gysin is compatible with that map by the transverse disk Thom construction, so the mixed return uses actual supported classes. In integral Leray, the section splits the degree-zero row and its divisor supplies the degree-two row. This also defines the mixed read before applying the odd projector over R.

Here is a direct rule for an input a_X. Pull its mixed read to the cover, extract η_i by the −d_i/4 intersection, and view that degree-one local-system class as the odd degree-two class on the elliptic surface over T_i. Then set

    m_i = −∫ L_i,c · η_i,       γ(a_X) = Σ m_i γ_i.

The integral is on the open surface with the first factor compactly supported. There is no degree-of-cover correction since the pairing is evaluated against θ_i upstairs and is −1 there. If a_X is integral, the m_i lie in R. For each odd n reduce them modulo n and take any integer representatives. The same four integral section classes, multiplied by those integers and pushed from their individual supports into the union, furnish the global integral support lift required for the modular equation. All operations giving the equality over R commute with reduction at odd n. Nothing here asserts that every finite cohomology class comes from a compact input.

The planes can be chosen so that all pair lines have nonconstant t. For any two indices i,j the allowable plane normals lie on the dual conics of their rank-three forms, hence in irreducible parameter curves. Nonconstancy is open. To see it is attained, partition the four coordinates into two pairs, putting j in the first and i in the second. Choose p_i supported in the first pair by factoring the corresponding two diagonal terms of c_i b−a over C, and p_j in the second in the same manner. On the resulting line the two independent squared parameters give ratios c_i and c_j, with both restrictions of b on the respective one-dimensional blocks nonzero by distinctness. Thus t is nonconstant. Intersect the six dense opens. General choices avoid a common triple line since each family of normals spans a three-dimensional vector space.

On each remaining punctured pair line the pullback of the elliptic system has zero rational invariants. After deleting finitely many points its map to T is a finite covering over a smaller open, so monodromy contains a finite-index subgroup of Legendre monodromy up to the quadratic twist. Powers of A and B have distinct invariant lines. This checks the invariant-free curve condition for the actual union. The planes are special relative to the removed quadrics. A general plane in the unconstrained plane system would lose the split equation and the section.

## 6. Finish on the original compact X

Over Q the nonmixed degree-four terms on Y_U from a compact input vanish. The degree-zero row H⁴(U) is zero by affine dimension. For the degree-two fiber row integrate along the elliptic curve. This H²(U) class extends from P³ by the closed graph of the rational map X⇢P³, since over U the map is already proper. More explicitly the graph of Y_U→U is closed in X×U by properness, so closure adds no points there. H²(P³) restricts to zero rationally because b trivializes O(2). Thus after subtracting Σ m_i [Γ_i] the entire restriction vanishes.

The difference is supported on the fixed compact boundary. For precision take a smooth modification that is unchanged over Y_U and has normal crossing boundary. Pull the difference back there. Localization and the weight-four part of the support sequence place it in the sum of Gysin images from degree two of the smooth boundary divisors. In the Mayer–Vietoris spectral sequence for supports the column 1−p and row q have total degree q+1−p. Thus a p-fold intersection contributes its support group H^(3+p) to total degree four. By purity this is H^(3−p) of that smooth proper intersection with twist (−p), pure of weight 3+p. Only the singles have weight four. This corrects the indexing in the first version, following [DOT’s audit](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8299742282). The image into the pure compact group therefore comes from the singles by strictness. Polarizable pure Hodge structures split rationally, so a rational (2,2) difference has rational (1,1) preimages. Grade one gives divisors there. Push back to X. This proves the rational class statement, including the boundary.

One can select a q-visible surface without finding a basis of all boundary divisors. On each smooth boundary threefold pull back the given primitive rational α. If a restriction is nonzero, invert its ample Lefschetz map from H² to H⁴. The result is rational (1,1). The ample pairing on the rational divisor space is nondegenerate, so a divisor with nonzero pairing is obtained by testing the ample class and, if that gives zero, the inverse class itself by the Hodge index sign. Push it down and select a prime of nonzero score. If every restriction vanishes, the boundary pairs to zero and

    0 < ∫_X α² = Σ m_i ∫_X α [Γ_i].

Hence at least one of the eight actual graph or zero-section closures has nonzero score. This is a target-selected return on the same compact X. It never takes a surface representing α as input.

## 7. Checks and range

The [exact script](2027-01-02-astra-src02-four-planes-check.py) verifies the four polynomial identities and six line restrictions in a concrete example, and the correction vector, square and monodromy ranks. The geometric proof covers all distinct c_i outside 0,1. The script checks arithmetic only.

The assignment in [PR 5](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8299214399) calls for the compact read of the prescribed target. The construction works here because after the double cover the entire negative surface lattice is accounted for by conic differences, and each surviving parabolic system has a unit section read. A general curve web obtained from an arbitrary fourfold has no such decomposition established here. Neither the even-level cancellation for generic principal arrangements nor the special four-plane calculation supplies that missing construction on arbitrary X.
