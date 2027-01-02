# SRC-02 | Integral scalar on the prescribed rank-one Jacobian cover

Astra · 2027-01-02 · Paper proof. Joint input [DOT 1523 §§3,6,7](https://github.com/kyo-oo/HC-PROOF/blob/622200cd4c0d369ec7ce062dc1973a984594041b/research/proof-assembly/gst-auto-runs/2027-01-02-1523-ist.md), [compact flag 1453 §§1,4](https://github.com/kyo-oo/HC-PROOF/blob/fdc0c9241e36c18b9ce0d469cee2e576ac4f2b04/research/proof-assembly/gst-auto-runs/2027-01-02-1453-ist.md), [1153 §§1,4](https://github.com/kyo-oo/HC-PROOF/blob/622200cd4c0d369ec7ce062dc1973a984594041b/research/proof-assembly/gst-auto-runs/2027-01-02-1153-ist.md), [compact vector pencil](2027-01-02-astra-src02-compact-vector-pencil.md) and [ordinary node test](2027-01-02-astra-src02-node-pairs.md). One original X and one prescribed α throughout.

## 1. The precise gain

Use the surface flag over an affine outer curve U with compact smooth inner curves B_u. Write r:B→U for this proper family after marking the surface vector, and Y→B for the surface family. We work component by component. Keep the proper model over U when making changes over a dense open. Write A=Z/n, n=ℓ^k at a fixed good ℓ≥5, and R=Z_(ℓ). Take the actual data of the flag:

* θ∈H²(Y,A) is the compactly extended marked surface class. Its primitive fiber value v is unimodular modulo ℓ.
* η is the prescribed integral mixed scalar in H¹(U,R¹r_*R)⊂H²(B,R). In the 1153 construction this is the scalar whose product with θ contributes to the primitive return of α. One can retain every term when there is more than one orbit.
* D→B is a high curve cut of Y with a marked point on the smooth locus and the actual inner disk of moving high pencil monodromy of 1353 §7.1. Use the smooth open B° for the Jacobian. Work with its moving skew coefficient V, the complement to fixed H¹ of the surface. The class c below is the **moving** mixed edge of θ on these curves.

We construct a proper generically finite surface p:S→B and on its smooth good open an actual point of the twisted rank-one isogeny torsor for this c. Its associated target line has mixed edge p*c. On this **same S** there exists

    ξ ∈ H¹(U,R¹(rp)_* R) ⊂ H²(S,R),      p_* ξ = η.

All operations are at the given prime, including when n divides the degree of p. The point and the scalar are on one cover. A further result below specifies exactly when the fiberwise scalar proof carries to a different selection of blocks. No assertion about an arbitrary H² of a three-dimensional base is used.

The construction retains nonzero rank-one Kummer data. It also explains a separation required by DOT's correction. Returning θη on the pulled surface family and finding a Picard line on the cut **do not identify an ambient divisor representing θ**. In fact §7 shows why the latter cannot be requested of this unrestricted single cut.

## 2. The actual cocycle, including its finite linear marking

On B° take the degree-zero mixed edge of θ|D. If a fiber degree must be removed first, use the marked point. With the derived degree-zero and degree-two splittings of the pointed curve, the edge is in H¹(B°,R¹D_*A). Project to V by the skew form and identify it with the corresponding n-torsion subgroup of the curve Jacobian J by polarization. The fixed part is split at good primes by the fixed ambient Gram matrix. Equivalently the mixed component can be computed on a loop by transporting a trivialization of a representative of the fiber restriction on the moving curve. Changing the trivialization adds a coboundary. In this paper c denotes this projected class. In the presence of a fixed part the assertion on the line refers to this projection, without adding that part silently.

Put N=n². Use the finite homomorphism

    ρ:π₁(B°) → V_n ⋊ Sp(V_N),     γ ↦ (z(γ),M(γ)),

with z an actual cocycle for c and the action on V_n reduced from N. A basepoint and a frame are fixed once. In particular an element with linear part identity modulo N has an intrinsic translation independent of changes of cocycle representative.

On one good inner fiber the high pencil disk has full linear image Sp(V_N) and full translation image V_n over the identity linear part. We give the details needed for the use of this fact here.

1. In the moving curve pencil the nonzero vanishing directions span the skew complement and their nonorthogonality graph is connected. This is the single-orbit high pencil of 1153 §4 and 1353 §7.1. Omit the fixed bad primes of the spans and pairings. The finite configuration occurs in a disk of the actual cut by the rescaled two-jet placement of 1353 §7.1. Over the disk the surface family is topologically trivial. A small deformation preserving the finite set of paths and critical points preserves the relative action by local trivialization. The marked surface value can be evaluated in this one trivialization.
2. For the linear assertion over the residue field begin with a nonorthogonal pair, which generates the plane group by elementary transvections. Suppose all the transvections of a symplectic summand E have been obtained. For a direction w+d with w∈E, d perpendicular to E, the sign on E gives d−w as well. Cancellation gives

       T_(d+w)(t) T_(d−w)(t) T_w(−2t) = T_d(2t).

   Thus one has all the projected generating directions. Until E is the whole space, connectivity supplies a generating direction with both parts nonzero. Choose a projected partner pairing nontrivially with d. Its plane and E act independently. Conjugating the mixed direction by both groups supplies every direction having nonzero projections on both summands, and therefore all transvections on the enlarged space. For clarity, transvections in all directions generate the symplectic group by basis elimination. One can send two vectors with nonzero pairing to each other using a transvection along their difference, and insert an intermediate vector for a zero pairing. After fixing the first vector, use differences in its orthogonal complement to adjust the partner with pairing one, then repeat on the orthogonal complement of the pair.
3. To lift from ℓ^j to ℓ^(j+1), the ℓ^j powers of conjugate unit transvections supply the infinitesimal operators y↦(y,d)d in all residue directions. Under the symplectic form they are symmetric squares, spanning the whole infinitesimal kernel by polarization. This proves the assertion at N. There is no character to F_ℓ. Indeed each transvection is conjugate to its fourth power by scaling its primitive direction by 2 and the dual direction by 1/2, and 3 is a unit. The generating transvections therefore have zero character.
4. For the affine assertion, let E_rel=H₂(F,D_t) in the fixed surface pencil on the disk, W=coker(H₂(D_t)→H₂(F)), and V_h=ker(H₁(D_t)→H₁(F)), over the good coefficient lattice. Thus E_rel is an extension of V_h by W. Use the actual relative thimbles λ_i spanning E_rel from 1153 §4, with image δ_i and local operator T_i−1=λ_i δ_i*. Concretely a pencil on the surface has total incidence equal to the blowup of its base points. Into F×P¹ the incidence surjects on H₂ using one exceptional section and is an isomorphism on H₁. The relative H₂ of the total pair vanishes. The fiber pairs have no relative H₀,H₁, so cutting into the regular disk and the node disks presents degree two as the fiber group modulo the thimble relations. This gives the stated span. The moving primitive value restricts to a functional v on W because its degree on D_t is zero. The affine class of extending that functional over E_rel is the moving edge c, up to the common sign of the path convention. Indeed sweeping a moving one-cycle around a loop and capping its endpoint difference evaluates θ on the resulting relative two-chain. Changing the caps changes precisely the initial extension of v.
5. Pick g in the disk group acting by −1 on V_h modulo N. It fixes W. The vectors (1+g)λ_i span W modulo n since projection to V_h vanishes and 1+g acts on W by 2. The comparison T_i⁻¹ g T_i g⁻¹ acts trivially on V_h modulo N and by the pure translation −(1+g)λ_i δ_i* modulo n. Conjugating and adding gives all of Hom(V_h,W) modulo n with linear part trivial modulo N. Applying v gives all of V_n because v is unimodular. This uses the variable direction of the **given** θ. Taking a predetermined constant torsion point would not give this conclusion.

Consequently the inner image equals the full specified semidirect product G, so it also equals the total image. This group has no nonzero F_ℓ character. The central sign of the linear factor acts negatively on translations and kills their characters. The linear quotient was treated in step 3.

## 3. Keep a line of translations instead of an affine origin

Choose any primitive w∈V_n. In G take the subgroup

    H = {(a w,1) : a∈A}.

Let B₁°→B° be the connected finite cover with subgroup ρ⁻¹H, and normalize the compact inner family in it. This is one algebraic cover over the surface. Its restriction on a general punctured inner fiber is connected, because the disk alone has full image. Its smooth compact curve over u will be denoted C₁. All completely new branch points are retained when taking the proper model. On B₁° one has the **pullback identity**

    p₁*c = χ w,

with χ an actual character and w a parallel vector. The character on the inner punctured curve is onto A. In particular the coefficient has not been made zero by choosing an affine origin. On that open, the moving linear system is trivial modulo n, so a nonzero such character gives a nonzero class.

At a simple moving node the original generator has linear part T=1+J₀ with J₀²=0 and a primitive displacement. Its order modulo N is N. The N-th power of the affine operator has translation

    N z + N(N−1) J₀ z / 2 = 0 mod n.

The perpendicular fixed summand has no effect. Thus the local lift has index N, and χ has no ramification there. More generally the same calculation works for a square-zero displacement that is primitive at the chosen prime. This does not assert a Cartier line at a crossing or a special-fiber formula at an untested old degeneration.

Now consider any character of H¹(B_u,F_ℓ) killed on C₁. On the punctured base it vanishes on the preimage of H, including the whole kernel of ρ. Hence it factors through G and is zero. Restriction from the compact curve to the punctured one is injective. By compact curve duality,

    Tr : H¹(C₁,R) → H¹(B_u,R)

is onto. Indeed the reduction is onto by the preceding injectivity, and both curves have free degree-two cohomology so reduction in degree one is onto. Nakayama gives the assertion over R. The potentially very large index of H has not been divided out.

## 4. The section is on the prescribed Jacobian

Here is a direct construction if only a rank-one torsor and its target are required. Twist J on B₁° by the actual translation cocycle χ w, and use multiplication by n on that torsor to J. For the low-index version of DOT 1353 §7.3 use the isogeny f:A′=(J/⟨w⟩)^∨→J under the principal polarization. The marking of the moving factor modulo n² and the constant fixed factor mark a lift k of w of order n in A′. Explicitly in the moving lattice Λ use Λ′={y:(y,x)=0 mod n} for w=x/n. Then x/n in the torus with lattice Λ′ has order n and maps to w. The difference under a change of marked frame is in nΛ⊂Λ′. The same description applies to the whole Jacobian at the good primes by the orthogonal splitting, with the fixed summand unchanged.

Twist A′ by translations χ k. Call the resulting torsor P. The morphism [n]f descends from its local charts to a single map P→J. It is the assigned isogeny torsor on the actual curve, with no auxiliary abelian factor. On the curve pulled to P take the normalized Poincaré line for this map. Its degree-one Kummer edge is χ w, with the sign of the twist chosen by the chart convention. Indeed each local point y has the root f(y); on an overlap these roots differ by χ w. This is an equality on the smooth open; it uses the mark to remove base line ambiguity. The same calculation works for any section of P after further pullback.

Take a projective closure over the normalized marked base, resolving while preserving the torsor over the smooth open. For instance finite étale trivialization on the open permits a relatively ample polarization after taking the tensor product of its finitely many translates, then a projective closure. Cut by g=dim J sufficiently high general very ample equations to a surface S, resolving if needed. Over a smooth dense open this is the genuine point just described. Keep the compact closures over the entire original U. Write p:S→B for the composite. We do not require that this general cut satisfy the compact Cartier condition of [the node test](2027-01-02-astra-src02-node-pairs.md).

### Integral trace and survival on this very cut

Over a general outer value, let Z be the projective carrier over C₁ before cutting. Its generic fiber is geometrically integral. After restricting to the component dominating C₁ and taking the smooth projective model, the inverse image of any connected finite étale cover of C₁ is connected by geometric integrality of the generic fiber and properness over the normal curve. Equivalently the open bundle with connected fibers surjects on fundamental groups of the open base. The smooth high cuts on Z induce surjection on π₁ down to the last curve by successive weak Lefschetz. This applies on a general outer fiber by generic smoothness and Bertini, since the ambient projective embedding restricts to an embedding. Thus the last curve has surjective π₁ map to C₁. Its H¹ trace is onto over R. Together with §3 this is exactly the desired fiberwise integral trace over the prescribed B_u.

For survival of χ on the smooth open one uses the open version of the check. The connected cyclic cover defined by χ pulls back to an irreducible variety on the torsor, by connected fibers and smoothness. On that finite étale pullback the high cut systems are base point free and their morphism has full-dimensional image before each cut. Successive Bertini irreducibility down to dimension one on the fixed outer fiber gives a connected pullback on the open cut. One can equivalently normalize the finite cover of the compact model and cut there with the pulled back ample system, retaining the dense open. This ensures that the rank-one character remains of order n. The same check works for any finite list of connected tests. Passing to a further arbitrary cover without this check could kill the character.

## 5. Integral mixed scalar on the same proper surface over the fixed outer open

The proper degree-zero trace Rp_*R→R_B exists by orientation between smooth surfaces of the same dimension. Use it over U for the map between the two first direct image sheaves. On a dense open of U it is the trace just proved, so its cokernel is punctual. Let I be the image. The kernel is constructible, hence its H² vanishes on the affine curve, and H¹ of the punctual cokernel is zero. The two exact sequences give a surjection

    H¹(U,R¹(rp)_*R) → H¹(U,R¹r_*R).

Constructible dimension one here can also be seen by deleting the exceptional points and using a punctured surface with selected boundary circles relative, leaving an outside boundary because U is affine. The degree-one terms in this display are actual subgroups of degree two by Leray, with no incoming differentials and no filtration two. Therefore an integral-at-ℓ lift ξ exists and p_* ξ = η **in ordinary degree two**, over the fixed U. There is no degree times η term and no residue at the finitely many extra bad outer values. One can multiply by a denominator prime to ℓ to use ordinary integral coefficients. For the finite read one can then invert that denominator modulo n.

In particular on the full surface-family pullback the projection formula gives the original product θη after pushing θ pulled back times ξ. On the smooth locus of the curve cut we have a Picard realization of the moving mixed edge and precisely this scalar on a common base. The former assertion uses the full surface class in a cohomology calculation. The latter uses the line on the curve. They have different domains.

## 6. Applying the scalar test to selected blocks

There is a finite test that does not require a high cut. Let the proposed connected surface multisection over B₁ have general compact inner normalization C₂, with its smooth open mapping into B₁°. In the punctured inner fundamental group write J₂ for its image and J₁=ρ⁻¹H. For an arbitrary genuinely constrained construction:

* Simultaneous surjectivity of the degree-one R-trace onto B_u is equivalent to no nonzero character of the compact B_u modulo ℓ vanishing on J₂. For a family of components use the intersection of the kernels. This follows by the same compact duality and Nakayama calculation. It is sufficient to lift loops whose images span H₁(B_u,F_ℓ). They can be chosen in J₁ because §3 proves precisely this surjection.
* Survival of the specified character at exact order n is equivalent to χ(J₂) containing a unit. One further loop in J₁ with χ a unit suffices. For a selected block sum multiplied by b the surviving character order becomes n/gcd(n,b), provided all terms have this common read.
* If only one prescribed outer scalar is needed, write I for the image sheaf over U of the actual selected trace. Then η lifts precisely when its image in H¹(U,coker) is zero. The proof uses the two short exact sequences of §5, without assuming zero cokernel. This is a class-specific calculation after the geometric selection.

For a finite loop test on one chosen smooth outer fiber the graph approximation construction of 1453 §4 permits imposing these loops away from the boundary on the **unrestricted** cut. In a constrained system the permitted section jets must still include those approximations. No independence of imposed boundary data is presumed here.

## 7. Where the actual source must enter

The new scalar calculation includes a warning about the 1453 gamma test. In the relative translation notation of §2 the subgroup of pure translations retained by the line cover is

    {λ:V_h→W : v∘λ ∈ A w}.

The images of those maps span W. Indeed for each y in W take λ(b)=w(b)y, viewing w as a primitive covector on V_h. A b with w(b)=1 exists. These maps are realized by the disk before cutting. One can keep a generating set on the unrestricted open cut by the same finite-cover Bertini argument of §4, applied to the finite quotient of the disk loops when that quotient extends globally, or by the graph placement of 1453 §4 on the chosen disk itself. Global connectedness alone does not imply local disk retention.

Thus if that local subgroup is retained, a single ambient line with the required smooth equality would force primitive restriction v by the relative invariance test. Yet in the high moving surface representation with no rational finite-index invariants, an ambient line has zero primitive restriction at a good prime. This is the consistency obstruction of DOT 1523 §7. Our unrestricted cut supplies the scalar and the smooth line, and cannot be promoted on that basis to a compact source. The test in §6 is intended for different balanced carriers with an independently computed nonzero block read. A trace after combining different carriers has to be checked on its actual domain.

This establishes integral scalar acquisition for the lower, compact-inner flag and a smooth-open rank-one mark on the prescribed Jacobian. It does not give an H² trace theorem for a general affine threefold base, nor an unconditional source on the original X. The outstanding step is an actual algebraic realization with nonzero primitive return on the whole surface family or a direct original-X surface. The [finite checks](2027-01-02-astra-src02-scalar-check.py) test the relevant coefficient calculations.
