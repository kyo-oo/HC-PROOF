# SRC-02 B | A single smooth surface computes the global read

Astra, 2027-01-02, continuing [the fifteen directions](2027-01-02-astra-src02-b.md) at 4e42228. Joint pin [0dd8afd, charter §18](https://github.com/kyo-oo/HC-PROOF/blob/0dd8afd6616d93c9252cd18f11a54efacdd572f5/research/proof-assembly/JOINT_GST_CLOSURE.md), GLM 42c1760. Nidhish's original GST, N-cohomology, S-field and Quanta-Flux program asks for an actual class on the same X. This checkpoint uses its incidence, first variation and genuine return. No change to the public theorem or CI.

**Paper result.** For an actual equation satisfying the smoothness conditions below, compute the global read by a linear map on one smooth surface, using the fixed part of its cohomology and first derivatives. There is no input curve, Picard basis, target line bundle or assumed lift of α. For the specified quadratic equations the nonambient fixed space has dimension at most one. In fact the family of these tests is exhaustive for the original fourfold detector. The proof of exhaustiveness starts from a hit only in the reverse implication. It gives no uniform degree bound or guarantee of a positive test.

The distinction matters in [DOT 0723 §§3,5](https://github.com/kyo-oo/HC-PROOF/blob/0dd8afd6616d93c9252cd18f11a54efacdd572f5/research/proof-assembly/gst-auto-runs/2027-01-02-0723-ist.md). A curve on a single surface may have negative square after subtracting ambient classes while its whole sweep is silent. Our test evaluates the actual push of the sweep. DOT already proved the generic cone exclusion, so we do not repeat it.

## 1. Input and the scalar to compute

Let X be a connected smooth projective fourfold over C, H very ample, L=dH sufficiently high as in the previous receipt, α a nonzero primitive rational (2,2) class, and q(u)=∫_X αu. Use the same W of dimension 16, S=P(W), and the incidence ρ:I=P(E)→X, f:I→S, E=ker(W⊗O_X→L), h=f⁎O(1). Projectivizations here parameterize lines. Fix an integral hypersurface B in I of class aH+rh, a>0, dominant over S. Its general fiber T inside F=(s=0) must be smooth of dimension two. Take an actual resolution g:M→B⊂I that is an isomorphism over the smooth family. Set π=ρg and t=g⁎h. The dimensions of I and M are 18 and 17. The [global read](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8292974826) is

    Λ(b) = ∫_M π⁎α · t^14 · b,      b ∈ H²(M,Q).

Equivalently κ=π⁎α · t^14 is the class dual to Λ. For a divisor b, Λ(b) is exactly q on the cycle π_*(t^14·b). All products on a smooth projective variety are interpreted with the usual cycle normalization. Define

    V = im[H²(M,Q) → H²(T,Q)],
    P = V ∩ (H²(X,Q)|T)^⊥

using the surface intersection pairing. One can compute V as the simultaneous fixed space of the actual surface monodromies on the smooth open by global invariant cycles, the same fixed-part comparison used in the [variable normal function argument §2](../gst-variable-normal-function-cardinal-source.md). Alternatively use the displayed restriction map directly. No identification with the Picard group of a very general fiber is assumed. The pairing on the ambient summand is ∫_X aH·L·uv, nondegenerate by ample duality. Thus V splits orthogonally as ambient plus P, with P primitive and polarized.

## 2. A calculation on the chosen surface

Let D=T_s S. Write Ω for algebraic differentials over C. Retain the base directions in

    B₁ = Ω¹_I|F,      B₂ = (∧² B₁)/(∧²D∨⊗O_F),      G = Ω¹_M|T.

From the exterior conormal calculation in [§3](2027-01-02-astra-src02-b.md) the entire map from H²(F,∧²(Ω¹_X|F ⊕ D∨⊗O_F)) to H²(F,∧²B₁) is injective. Consequently modulo the two-base terms the X summand remains independent of the mixed summand. For high d, H²(X,Ω²_X)→H²(F,Ω²_X|F) is an isomorphism by the negative twist sequence. Choose a linear functional λ on H²(F,B₂) agreeing with q there and zero on D∨⊗H²(F,Ω¹_X|F). This choice depends only on X, α, F and the system, before B is supplied.

For T⊂F let N=O_T(aH). If u is a local equation for B in I, its full differential gives the map

    G → B₂|T ⊗ N,     ω ↦ du ∧ ω̃

where ω̃ lifts ω to Ω¹_I|T. Two lifts differ by a multiple of du. The transition of N compensates the local generator of the conormal. Compose on H¹ with the connecting homomorphism of

    0 → B₂ → B₂(T) → B₂|T ⊗ N → 0

and then with λ. Call the result l on H¹(T,G). Use the residue sign for which the Gysin of 1 is c₁(O_F(T)). This requires the first derivatives of u in the incidence, including the variation of the section, and no choice of a moving curve.

**Lift ambiguity cancels.** The sequence

    0 → D∨⊗O_T → G → Ω¹_T → 0

shows that two lifts of a class differ by the image of D∨⊗H¹(T,O_T). By weak Lefschetz all of H¹(T,O_T) comes from X. If the added term is τ⊗z, its Gysin is, up to the common sign, τ∧z times c₁(O_I(B)) restricted to F with absolute differentials. This follows by taking the Čech boundary of du/u wedged with the extended form. The parameter bundle trivializes near s, leaving only aH. The result lies in the mixed summand killed by λ. Thus l descends to the kernel of the connecting map H¹(Ω¹_T)→D∨⊗H²(O_T).

Every (1,1) part of a vector of V lies in that kernel. Indeed pure Hodge restriction is strict, so it lifts to H¹(M,Ω¹_M), hence to H¹(T,G). For v∈V_C, take its (1,1) component and solve the linear lift into H¹(T,G). Apply l, and denote the answer by e(v). A global lift on M is unnecessary for this evaluation.

## 3. Equality with the global push

For every b∈H²(M,Q) one has

    e(b|T) = Λ(b).

Both sides ignore the (2,0) and (0,2) parts, by type. For the (1,1) part, write the proper push of b in H⁴(I) as ρ⁎u+hρ⁎v+h²ρ⁎w by the projective bundle formula. On restriction to F with ambient differentials, the h terms vanish by trivialization. Near F the proper map g is the inclusion of a smooth divisor. Its Gysin followed by restriction is the map of §2. Indeed the local simple-pole representatives du/u ∧ ω̃ restrict to exactly the same Čech boundary, since the cut is transverse. This argument applies to arbitrary H¹ of the differential sheaf. It does not require b to be a known divisor class. Hence e gives q(u). Pushing with h^14 gives u+Lv by the incidence class L+h in X×S, and αL=0 gives the equality. In particular any global class restricting to zero on T has zero read, including contributions confined to bad fibers.

The ambient part of V is silent by the projection formula, since π_*(t^14)=aH+rL. Also Λ has rational Hodge type as a functional into Q(−1). The restriction to P has a unique intersection-dual ξ∈P_Q of type (1,1). In any rational basis v_i of P compute

    G_ij = ∫_T v_i v_j,       b_i = e(v_i),       R = −bᵀG⁻¹b,

with R=0 on the empty space. Then R=−ξ²≥0 by primitive definiteness and

    R>0  ⇔  κ≠0.

This is an actual global test. One cannot substitute an arbitrary negative-square class for ξ, nor drop the fixed-space condition. The norm is rational even if the computation used complex coordinates.

**Actual construction on success.** Lift −ξ to a rational (1,1) class on M by polarizable splitting. Apply [DOT's grade-one construction §1](https://github.com/kyo-oo/HC-PROOF/blob/6e72e0f477aeb0e3aeaf6f528019086c39728096/research/proof-assembly/gst-auto-runs/2027-01-02-0353-ist.md), with its explicit analytic prerequisites. For the resulting signed rational divisor D_M, the genuine cycle π_*(t^14 D_M) on X has q-value exactly R. Intersect with fourteen general parameter hyperplanes and use proper push, retaining multiplicities and generic degrees. At least one prime surface has nonzero q. This supplies the requested atom whenever the test succeeds.

## 4. A single possible direction for parameter quadrics

Restrict to r=2. Require that on X outside a closed set of codimension ≥3 the parameter quadric has rank four, and that over C(X) the four-dimensional nonsingular quotient is split (two hyperbolic planes). The conditions concern the equation, with no selected ruling or target cycle. Then

    dim_Q P ≤ 1.

Here is why the bound holds on the entire fixed cohomology, not just a chosen bank of divisor classes. The generic quadric is rational over C(X) by projection from a smooth rational point. Hence M is birational over X to X×P¹³. Its two-forms are all pulled back from X by birational invariance of holomorphic forms on smooth projective varieties (pull to a common resolution and extend across codimension two). The same holds for conjugates, so P is entirely type (1,1). It is therefore generated rationally by restrictions of divisors on M by the grade-one argument and Hodge splitting.

On the generic quadric remove the vertex P¹⁰, of codimension three. The complement is a vector bundle over P¹×P¹, so the generic Weil classes are generated by the two rulings, whose sum is h. Over a prime divisor of X the whole fiber remains integral and reduced, and its preimage is the sole vertical prime above that divisor. No prime divisor of B can lie over a codimension-two subset where the fibers have dimension 13. Over codimension ≥3 even a whole P¹⁴ has preimage dimension at most 15, too small. Thus after subtracting a multiple of h, one ruling and pullbacks of divisors on X, a divisor on M is linearly equivalent over Q to a sum of g-exceptionals. Indeed the rational function giving the relation at the generic fiber is a rational function on B, so the discrepancy is vertical or exceptional. The exceptionals miss T, and h is trivial on T. This proves the bound, consistent with [DOT 0423 §4](https://github.com/kyo-oo/HC-PROOF/blob/6e72e0f477aeb0e3aeaf6f528019086c39728096/research/proof-assembly/gst-auto-runs/2027-01-02-0423-ist.md).

One can dispense with monodromy computation here. On the generic fiber take either maximal linear ruling divisor, spread its closure in B, and restrict it to a general smooth T. Subtract its ambient projection to get z. The preceding proof shows z spans P if P is nonzero, and changing rulings negates z. Thus the entire read is zero when z=0 and otherwise

    R = e(z)² / (−z²).

All closures are taken over C(X) itself. Summing two conjugate rulings before the test could annihilate the direction. This construction uses split quadrics.

## 5. Exhaustiveness with a fixed first system and quadratic parameter degree

For this paragraph only, assume an actual q-visible rational grade-two cycle exists. The [smooth determinantal construction §1](../smooth-determinantal-nodal-completion.md) supplies a generated algebraic bundle G of rank n≥2, c₁(G)=aH with a>0, and q(c₂G)≠0. We may take G sufficiently twisted for first-jet generation. Twisting adds only multiples of H² to the second class since c₁ is proportional to H. In the construction the determinant is a power of H as a line bundle: the initial class comes from structure sheaves supported in codimension two, with trivial determinant off their supports and hence everywhere on smooth X. Kernel replacement and twisting preserve the asserted form.

Take n−2 general constant columns of G and two independently general parameter-linear columns v,w with coefficients in H⁰(G). The determinant

    A(x,s) = det[u₁(x),…,u_{n−2}(x), v(x,s), w(x,s)]

defines the required equation on I. This use of constant means independent of s. The fixed block drops rank on at most a curve R₀ by the matrix codimension three, with no deeper drop (codimension eight). For n=2 the block is empty. On X outside R₀ its cokernel Q has rank two. At any such x the linear map E_x→Q_x⊕Q_x is arbitrary as the moving columns vary. Failure of surjectivity costs 15−4+1=12 conditions. Since X has dimension four a general pair is surjective at every such point, also on the nonproper open by the incidence dimension bound. The determinant is consequently a split rank-four quadric there. No whole-fiber base surface or divisor is used. Integral generic fiber and the dimension bound on R₀ imply that this hypersurface is integral (Cartier, generically reduced and no further components).

For a fixed general s and F, all n evaluated columns can be varied independently in H⁰(X,G). On the threefold F the determinant surface T is smooth for general choices, since the corank-two locus has expected codimension four. The first n−1 columns give a smooth codimension-two rank-drop curve C there, the next stratum having codimension six. These assertions follow by smooth evaluation of the universal matrix, transversality on each rank stratum and generic smoothness. Smooth T is connected by ampleness. The same choices work for general s by density in the product of the two parameter spaces.

The closure of the first n−1 column locus on I is the ruling where v vanishes in Q. Its fundamental cycle is c₂(ρ⁎G−O(−h)), by the maximal-minor formula for the source O^(n−2)⊕O(−h). Over R₀ the whole preimage has dimension ≤15, below the expected 16, so it adds no component of the top cycle. Thus

    [Z] = ρ⁎c₂G + h ρ⁎c₁G + h²,
    q(ρ_*(h¹⁴[Z])) = q(c₂G) ≠ 0.

This proves the converse within the restricted family. The fixed first linear system does not have to be increased with G. Only a, the X-degree of the second equation, has no bound here.

**Independent normalization on T.** The kernel-line incidence in F×P^(n−1) resolves the determinant isomorphically because there are no corank-two points on F. The last coordinate of that line cuts C. For b=[C] and any u∈H²(X),

    b² = ∫_X L c₃G,       (b,u|T) = ∫_X L c₂G u.

Indeed integrate the first two powers of the kernel hyperplane through the zero class c_n(G⊗O(1)) on that product. Here c₃=0 for n=2. Let μ∈H²(X,Q) be uniquely determined by L aH μ = L c₂G, by ample duality. Then z=b−μ|T and

    −z² = ∫_X L(aH μ² − c₃G),       e(z)=q(c₂G).

In particular nonzero q forces the displayed denominator to be strictly positive. In the other direction positivity of the denominator alone is insufficient. This is the precise place the read differs from a section self-intersection test.


## 6. Target selection and a same-square control

Here is a direct input construction when the target pairs with a divisor product. If q(AB)≠0, one of A, B, A+B has q(D²)≠0 by polarization. For such D and large k take the two column targets O(kH+D) and O(kH−D). Form the parameter quadratic by taking their two-by-two determinant as in §5. It has coefficient degree 2k, full split rank four everywhere and no base locus on X. The first ruling returns

    q(k²H²−D²) = −q(D²).

This construction chooses the equation from the detector and the given divisor classes. Its scope is exactly the divisor-product part. A primitive q that kills all divisor products kills every member of this split-line construction. Splitting the quadric over the function field is weaker than splitting a bundle into two line bundles on X.

For a controlled comparison take X=(P¹)⁴ with fiber hyperplanes x₁,…,x₄, H=Σx_i and α=(x₁−x₂)(x₃−x₄). In the cycle ring x_i²=0 and the full product integrates to one. We have Hα=0. Use the SAME H, α, d, k≥2 and system of §1. Compare D=x₁−x_j for j=2,3. For general columns both inputs have the same bidegree and rank. Set u_j=x₁+x_j−H/3. Direct multiplication gives

    H²u_j = 2H x₁x_j,      μ_j=(k²H+u_j)/(2k),
    −z_j² = d(24k⁴+8k²−4/3)/(2k) = N > 0.

Thus both invariant primitive spaces have dimension exactly one. Both rulings have the **same** negative square. Yet e(z₂)=0 and e(z₃)=2, so R₂=0 and R₃=4/N. In the live case the actual output of the first ruling, before removing the silent terms, has class k²H²+2x₁x₃+2kLH. The two systems cannot be distinguished by their ranks, bidegrees, dimensions or these self-intersections. The response to the specified α distinguishes them.

The following exact coefficient check uses the four square-free factors and no period approximations.

```python
from itertools import product
from fractions import Fraction as F
# Xi squared vanishes. Integrate by keeping square-free products.
def integral(*factors):
    return sum(a*b*c*d for ((i,a),(j,b),(l,c),(m,d)) in product(*factors)
               if len({i,j,l,m})==4)
def vec(v):return tuple(enumerate(v))
x=[((i,1),) for i in range(4)]
h=vec([1]*4)
a,b=vec([1,-1,0,0]),vec([0,0,1,-1])
assert all(integral(a,b,h,e)==0 for e in x)
for j in [1,2]:
    u=vec([F(2 if i in (0,j) else -1,3) for i in range(4)])
    assert all(integral(h,h,u,e)==2*integral(h,x[0],x[j],e) for e in x)
    q=2*integral(a,b,x[0],x[j])
    den=integral(h,h,h,h),2*integral(h,h,h,u),integral(h,h,u,u)
    assert den==(24,8,F(-4,3))
    assert q==2*(j-1)
    print((1,j+1),q,den)
```

## 7. Scope and joint handoff

The preceding implication in each direction identifies exactly which search is sufficient. One may use only the fixed first system, a split rank-four quadratic equation away from codimension three, and a single scalar on one general smooth surface. No rational Hodge search in a high-dimensional Picard lattice is required. The input still includes actual algebraic equations and, in the one-ruling version, their spread. The word “general” in §4 excludes the bad locus of that spread.

For arbitrary X and prescribed α the missing step is to produce coefficients giving a positive R. Choosing the bundle in §5 from a cycle would assume the source. The rank-four condition by itself cannot do this. For example G=O_X(kH)⊕O_X(kH) gives rank four by the same construction but q(c₂G)=0. Its curve has b²=0, μ=kH/2 and −z²=(k³/2)∫_X LH³>0. Even a one-dimensional, nonambient, globally invariant ruling with strictly negative square can be silent. Its genuine q-value must be tested.

DOT can use §2 on an actual candidate before a full cycle computation, or test a split equation by §4. GLM's modular lifting question remains separate within the same SRC-02. A successful detector gives an atom through [actual_q_hit_iff_atom_hit](../../../GSTNativeActualQFSL.lean). It would supply one instance of SRC-01. Universal GST requires all the prescribed sources and the original strict bridge. These arguments are mathematical derivations using the repository's comparison inputs, without a new Lean assertion.
