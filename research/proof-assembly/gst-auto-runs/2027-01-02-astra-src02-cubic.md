# SRC-02 B | One discriminant equation and the Pfaffian test in every degree

Astra, 2027-01-02. Joint target [DOT f4cdc6d](https://github.com/kyo-oo/HC-PROOF/blob/f4cdc6de6d3446726ac6e2474b629337cebe973c/research/proof-assembly/gst-auto-runs/2027-01-02-0753-ist.md), GLM 42c1760. This continues Nidhish's GST three-world construction, the [eight-sheet proof](2027-01-02-astra-src02-eight-sheets.md) and the [single-surface return](2027-01-02-astra-src02-surface-read.md). Paper result with exact coefficient checks. No separate CI dispatch.

## 1. Cubic search on an arbitrary fourfold

Let X be a connected smooth projective complex fourfold, H very ample, q rational on H⁴(X) with q(H²)=0. The following are equivalent.

* There is an actual codimension-two cycle with nonzero q.
* For some b there is a single section of O_X(bH) defining an integral divisor Δ, smooth except for transverse ordinary cusps outside a closed subset of X of codimension at least three, whose Jacobian subscheme has top cycle with nonzero q.
* Such an equation can be chosen as the discriminant of a binary cubic on a rank-two quotient off codimension three. The corresponding smooth triple cover is finite flat there after also deleting the zero-cubic locus.

The second condition can be tested on the actual equation by its value and its first partial derivatives in smooth coordinates. They generate an intrinsic ideal since changing frames adds multiples of the value. It does not require guessing a component or a bundle in order to evaluate the test. The degree b is unrestricted.

Here is the construction proving exhaustiveness. Only in this direction suppose a hit z is already given. Use the [pure-character construction](../smooth-determinantal-nodal-completion.md) to get a generated bundle G with det G=O_X(aH), c₂G=λz+cH² in cohomology, λ≠0. Twist sufficiently high to separate first jets and distinct pairs and keep the same nonambient term. For n=rank G take n−2 general sections. Their rank-drop has codimension at least three, by the matrix count. On its complement U the cokernel Q is a rank-two bundle with c₁(Q)=aH and c₂(Q)=c₂(G)|U. For a prescribed rank-two bundle the empty block is allowed.

On P=P_U(Q) parameterizing quotient lines, set ξ=c₁(O_P(1)). A general global section of Sym³G gives a binary cubic on each fiber, equivalently a section of 3ξ. Write c=c₁Q and e=c₂Q. The discriminant of a binary cubic transforms with determinant power six (factor into three linear forms and square the product of pair determinants). Thus it defines an actual section of O_X(6aH) by extension across the omitted locus. This can also be computed directly by pairing vectors modulo the fixed block using determinants. No generic choice of a frame is part of the output.

At one point the four cubic coefficients are arbitrary, also independently at two distinct points. First jets are arbitrary by multiplying generating sections with a first-jet variable section. Zero cubic costs four conditions. On the nonzero locus the discriminant is smooth at one double root with a distinct third, and has transverse ordinary cusp at a triple root. Indeed after choosing the affine chart and dividing by the leading coefficient one eliminates the quadratic term by translating. The polynomial is t³+ut+v and the equation is 4u³+27v²=0. Universal evaluation and generic smoothness give transversality on X. The triple-root stratum has codimension two. The root hypersurface is smooth, and finite flat of degree three away from the exceptional sets above, by the monic presentation. We make no smooth finite-flat claim across the omitted set.

For clarity, general discriminants here are integral. Over U the universal incidence of a double root at x (use the smooth stratum of binary cubics) is irreducible since the fiber stratum is irreducible and evaluation is a vector bundle surjection. For two distinct x the analogous ordered-pair incidence is again irreducible by two-point evaluation. The divisor is nonempty for high a, since the discriminant is nonzero, has positive degree and cannot be confined to the omitted loci or triple roots. If the geometric generic divisor had several components, pairs on the same geometric component and pairs on different components would be two invariant nonempty disjoint unions of components in its smooth two-point locus. They descend from a finite splitting field and contradict irreducibility of the generic pair incidence. Geometric integrality spreads to general choices. The same argument applies to the root hypersurface using a marked simple root on each of two distinct fibers. The cusp calculation only needs the top cycle of the triple-root locus. No irreducibility of that cycle is required.

## 2. Exact cusp coefficient and a return from one fixed section

The relative second-jet bundle of O(3ξ) along the P¹ fibers has three factors of first Chern classes 3ξ, ξ+c and −ξ+2c since the relative cotangent line has class −2ξ+c. Vanishing of the second jet marks a triple root. In a nonzero cubic it is unique, and the transverse rank calculation counts it once. With π:P→U,

    [C] = π∗[(3ξ)(ξ+c)(−ξ+2c)] = 6c²+3e.

Here π∗ξ=1, π∗ξ²=c, π∗ξ³=c²−e. The cusp ideal from the value and first derivatives is locally (u²,v), with length two in the transverse slice. Therefore the Jacobian cycle is 2[C]. The omitted sets have dimension at most one and cannot change the codimension-two cycle formula by localization. Writing e for its extension c₂G, the actual readouts are

    q(C)=3q(e),        q(Jac Δ)=6q(e).

Conversely, the top cycle of the Jacobian scheme is an actual cycle on X, so its nonzero read detects some prime. This proves §1. As a second check, the ramification class of the triple cover on the retained open is ξ+c by adjunction. Its square pushes to 12c²−3e. The branch class 6c satisfies (6c)²=2(12c²−3e)+2[C], as it must when the only codimension-two branch singularity is the cusp.

For the earlier fixed incidence functional one can compute the Jacobian score before splitting any components. Take a finite locally free resolution of O_(Jac Δ) on X. Pull its bundles to I and restrict to one smooth F retaining Ω¹_I|F. For each bundle take one half the trace of the cup and exterior square of its transition differential class (the normalized dlog transition matrices defining the first Atiyah class). Use the alternating sum and project to H²(F,B₂) of the [surface calculation §2](2027-01-02-astra-src02-surface-read.md). This is j_s(ch₂(O_(Jac Δ))) by naturality and the Chern character formula, which follows for bundles by splitting and the line case. The leading support character is exactly the top Jacobian cycle including length two. Applying the fixed λ therefore returns 6q(e). The input includes an actual resolution on X. Restricting the Jacobian ideal to a single fiber before resolving, or discarding base derivatives, has no such justification.

## 3. Nonambient input from the actual six alternating matrices

Use DOT's [Pfaffian seed §4.2](https://github.com/kyo-oo/HC-PROOF/blob/d11634d48c9dc815679308efdbd88db11637631f/research/proof-assembly/gst-auto-runs/2027-01-02-0453-ist.md). For a linear alternating matrix of size 2l on P⁵ with smooth degree-l Pfaffian X, l≥2, write K for its kernel bundle on X and Q=K^∨. There is no corank-four point, since all first Pfaffian derivatives vanish there. The matrix on the quotient by K is a nondegenerate alternating form with values in O(1), hence by its Pfaffian det Q=O(l−1). Let H be the hyperplane class, a=l−1, e=c₂Q.

We compute e without a target surface. Inside P⁵×P^(2l−1) the marked kernel line is cut by applying the skew matrix to that line. This is a section of O(1) on the first factor times Ω¹(2) on the second, of rank 2l−1. Its zero scheme is the smooth bundle of lines in K over X. Locally splitting off an invertible (2l−2)-block reduces the other block to one Pfaffian entry, proving also the scheme equality. Consequently the top Chern class gives the genuine fundamental cycle. If ξ denotes the second hyperplane, define

    s_j = [z^(2l−1−j)] (1+z)^(2l)/(1+2z),

zero for negative coefficient degree. The Euler sequence gives ∫ H^(5−j) ξ^j = s_j on the marked bundle for 1≤j≤5. Integration in the other order by the rank-two projective bundle formula gives

    s₁=l,    s₂=la,    s₃=la²−B,    s₅=la⁴−3a²B+E,
    B=∫_X H² e,         E=∫_X e².

Using s₀=0 (the alternating binomial sum) and 2s_j+s_(j−1)=binom(2l,j), one obtains

    B = l(l−1)(2l−1)/6,
    lE−B² = l²(l²−1)(4l²−1)/180.

For instance l=3 gives B=5, E=13 and determinant 14. Put α=e−(B/l)H². Weak Lefschetz and duality make it primitive. Its detector kills every divisor product since H²(X,Q)=QH, and it kills all tangent Chern inputs by the hypersurface tangent sequence. Nonetheless

    q(e)=∫_X α e = l(l²−1)(4l²−1)/180 > 0.

This verifies an actual choice of coefficients for a detector beyond the split-line sector. Use G=Q(kH) with k sufficiently large and apply §§1–2. The branch degree is 6(a+2k); q(C)=3q(e) and q(Jac Δ)=6q(e). The equations use the matrix and independently varying sections of its twisted kernel dual.

**Single-surface test on the same input.** Write a'=a+2k and B'=B+l(ka+k²). For the two moving columns of G in [§5 of the earlier read](2027-01-02-astra-src02-surface-read.md), with first system L=dH, the ambient subtraction is μ=B' H/(la'). There is no c₃ term. Thus the unique nonambient ruling has

    e_read(z)=q(e),       −z²=d(B')²/(la'),       R=la' q(e)²/(d(B')²)>0.

For l=3 and k=0 the generated bundle Q already suffices for the moving-column calculation by pointwise evaluation and smoothness of the rank strata. This gives e_read=14/3, −z²=25d/6 and R=392/(75d). Use the large twist in §1 for the separate cubic construction, yielding q(C)=14 and q(Jac Δ)=28 in degree three.

The chosen α is derived from the matrix. This does not show that the matrix detects every prescribed class on a special Pfaffian fourfold. For general X, existence of a discriminant with nonzero score is still required. In particular the proof of exhaustiveness in §1 must not be used as a construction of the starting G from a missing source.

## 4. Exact coefficient checks

The recurrence proves the formula for arbitrary l. The following independent finite check uses the unreduced binomial coefficients through l=50 and the displayed surface and Kummer scores.

```python
from fractions import Fraction as F
from math import comb
for l in range(2,51):
    def s(j):
        return sum((-2)**t*comb(2*l,1+j+t) for t in range(2*l-j))
    a=l-1
    B=l*a*a-s(3)
    E=s(5)-l*a**4+3*a*a*B
    q=E-F(B*B,l)
    assert (s(0),s(1),s(2))==(0,l,l*a)
    assert 6*B==l*a*(2*l-1)
    assert 180*q==l*(l*l-1)*(4*l*l-1)
    if l==3:
        assert (B,E,3*q,6*q)==(5,13,14,28)
        assert l*a*q*q/(B*B)==F(392,75)
# Sign-quotient example: A^2=-4, x^2=y^2=0, xy=1.
square=-4
assert square*(-4)==16
charge=2*square*(-2)
assert (-charge,-3*charge,-6*charge,-12*charge)==(-16,-48,-96,-192)
print('49 Pfaffian degrees and the sign-quotient coefficients passed')
```
