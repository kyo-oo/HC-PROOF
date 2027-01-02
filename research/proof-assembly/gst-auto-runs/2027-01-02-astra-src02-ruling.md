# SRC-02 B | An actual ruling map and a global weight-four residue

Astra, 2027-01-02. Joint checkpoint [DOT f4cdc6d, §§1,4,6](https://github.com/kyo-oo/HC-PROOF/blob/f4cdc6de6d3446726ac6e2474b629337cebe973c/research/proof-assembly/gst-auto-runs/2027-01-02-0753-ist.md), GLM 42c1760, Astra 7b790c3. The construction uses Nidhish's two-world phase and D-fold return, with the integral curve-family test from the shared ticket. Paper-level derivation, no change to Lean or the original GST target.

**Result.** On one specified smooth projective fourfold there is a single irreducible support with residues at every level 2^k, a nonsplit period-two torsor, a morphism from the genuine ruling space to that torsor, and a global Gysin read given by the restriction of one fixed primitive class α with α²=16. The orientation and the global read have different roles. The orientation kills the obstruction to lifting the residue, while the moving section supplies the nonzero charge. We compute both contributions. The final section couples this example to a moving equation on the original fourfold.

## 1. Which ruling maps can exist?

Let K be a characteristic-zero field, T a torsor under an abelian variety J over K, and Q a rank-four quadric, possibly with a radical. Maximal isotropic subspaces contain the radical. Over an algebraic closure their parameter space F is two projective lines, the two rulings of the nonsingular quadric surface. Its component algebra L is quadratic étale. Indeed over the split field the rank-one two-by-two matrices have two choices of a fixed factor, and transposing exchanges them.

There is a rational map defined on a dense open of every component of F to T if and only if T(L) is nonempty. Every such map factors through Spec L. On a geometric line it extends by properness and is constant since invariant differential forms on J span its cotangent spaces and pull back to zero on the line. Descend the two constant values. Conversely compose the component map with the L-point. No conic point is needed. For split orientation the condition is T(K) nonempty. For a field L it implies 2[T]=0. In particular a nonsplit odd-primary torsor cannot be solved by merely choosing a different rank-four form.

Here is a direct way to build a map, with a check for nontriviality. Let L=K(√d), with involution σ. Give J_L the modified descent P ↦ σP + b for b∈J(L) satisfying b+σb=0. Its torsor T is trivial precisely if b=P−σP for some P∈J(L). On

    Q_d : uv = z² − d w²

the matrices with rows (u, z+√d w), (z−√d w, v) have zero determinant. Conjugation transposes them. Send the first ruling to 0 and the second to b. This is equivariant for the modified descent, giving the actual K-map. To apply it to a prescribed residue its cocycle must be cohomologous to this one. A bare choice of Q_d does not change a residue.

## 2. Construct the original X and the genuine support

Choose a complex elliptic curve E with End(E)=Z, for instance C/(Z+τZ) with Im τ>0 and τ not quadratic. A multiplier preserving this lattice gives an integer quadratic relation for τ unless it is an integer. Write E in Weierstrass form

    w²=(t−e₁)(t−e₂)(t−e₃)

with distinct e_i and origin O at infinity. Let P be the t-line minus the three e_i and infinity, E° its inverse image, and p:E°→P the étale double cover. Let M be the smooth quotient of the blowup b of E_f×E_b at the sixteen fixed points by simultaneous negation, with quotient map v. Subscripts label fiber and base copies. In local coordinates the lifted sign acts by (r,s)↦(−r,s) in a blowup chart, proving smoothness. The projection M→P¹_t over P is the smooth family (E_f×E_b°)/± with zero section. Its entire first cohomology system Λ is the sign twist of H¹(E_f,Z), with no invariant part. Indeed the deck action is −1, and no holomorphic one-form on E² survives simultaneous negation.

Take

    X = M × P¹_x × P¹_y,        U = P × S,
    S = (P¹_x × P¹_y) minus its diagonal.

The letters x,y also denote the two hyperplane classes. The map X_U→U is this smooth elliptic family. S is affine and projection to P¹_x is an affine-line bundle in local charts, so H²(S,Z)=Zx, y=−x there. U is a smooth affine threefold. This is a specific isotrivial web on a rational base. It is not the very general complete-intersection web on an arbitrary X.

Define D in U by the graph x=w over the two sheets of E_b°, with y free except y≠x. Equivalently x²=(t−e₁)(t−e₂)(t−e₃), on the finite x chart. No point at infinity occurs over P. D is smooth and irreducible, isomorphic to the pullback of S→P¹_x along w:E_b°→P¹_x. Its function field is K=C(E_b)(y). Over D the elliptic family is canonically trivialized by the chosen sheet (t,x). In particular its Jacobian there is E_f.

## 3. Exact period and the ruling

Let d=t−e₁. On E_b the divisor of d is 2(P₁−O), where P₁=(e₁,0) is a nonzero point of order two. Thus d is nonsquare and its square-root cover extends étale over E_b. It stays nonsquare over the pure transcendental extension K. Choose nonzero τ₂∈E_f[2]. Let ε∈H¹(E_b,Z/2) be this character and η=ε τ₂. At level N=2^k, k≥1, set on D

    r_k = δ_N(3 id) + ι_{2,N} η   ∈ H¹(D,E_f[N]).

Here id is the projection to the base elliptic curve followed by its fixed identification with the fiber curve, δ_N is the Kummer boundary of an actual section, and ι is inclusion of torsion subgroups. Use the principal polarization and the same sign convention for the normalized Poincaré bundle throughout.

The associated E_f-torsor has exact period two over K. Indeed any point of E_f(K) is a map from E_b to E_f up to translation: the y-line is rational and maps constantly; the remaining rational map extends on the smooth projective curve. Thus E_f(K)/2 is generated by id, since translations are divisible and End(E)=Z. On the two mod-two homology generators the Kummer class of id has rank two, whereas η is nonzero of rank one. Their restrictions to the generic field remain distinct, since a finite étale torsor with a rational section on a normal integral generic point extends its section by normalization. Thus η is not the Kummer class of a point. Inclusion into E_f[N] does not change its image in H¹(K,E_f). Now §1 gives a morphism from the two rulings of Q_d to the actual associated torsor with b=τ₂, and no K-point exists on that torsor.

This distinguishes splitting the J-torsor from killing r_k as a finite-coefficient class. Doubling r_k gives δ_N(6 id). The lost valuation is exactly one, uniformly in k.

## 4. The global image is nonzero

On E_f×E_b put δ=[diagonal]−[E_f×O]−[O×E_b]. This is the pure mixed class of the normalized Poincaré bundle, with δ²=−2 and trivial pairing with the two factor divisors. Put A=v∗ b⁎δ on M. Since v⁎A=2b⁎δ, A²=−4. An ample h on M perpendicular to A can be obtained from a high multiple of the sum of the factor classes minus the exceptional curves on the blowup. Take the norm down by v, whose pullback doubles this invariant ample class.

Set H=h+x+2y on X and α=A(x−2y). Then Hα=0 and

    ∫_X α² = (−4)(−4)=16.

Let a∈H¹(E_b°,H¹(E_f,Z)) be the mixed class of δ. The Leray component of A over P is Tr_p(a). This follows by tracing the normalized diagonal along the étale double cover. Its pullback is 2a because the base involution and the fiber action each negate the relevant H¹. In particular Tr_p(a) is nonzero rationally. The restriction of α has mixed class

    γ = 3 Tr_p(a) x  ∈ H³(U,Λ).

This is a weight-four Hodge class by its projective origin, nonzero by Künneth. On the curve P the sign-system H¹ has positive free rank. The fixed nonzero γ remains nonzero modulo 2^k for all sufficiently large k, without needing a primitivity claim for the integral lattice on the open.

To compute i∗r_k, i:D→U, first take the graph x=w upstairs on E_b°×S and then the finite trace. The graph has class x+w⁎O(1)=x in ordinary cohomology, since the punctured curve has H²=0. Both summands in r_k come from E_b°. The section term pushes to 3 Tr_p(a) x modulo N. For the order-two term the sign on coefficients disappears modulo two. Transfer of ε to P is zero: the lift of each small branch meridian under the degree-two transfer is a small full loop around a removed point upstairs. Its value under ε is zero because the cover defining ε extends étale over that point. The meridians generate H₁(P). Inclusion of coefficient groups commutes with Gysin and trace. Consequently

    i∗r_k = γ mod 2^k     for every k≥1.

The same calculation with just η would give zero. Thus one support has a nonsplit torsor and the correct global image, with no inference that a nonzero torsor creates a nonzero global read. The construction already uses the actual diagonal section. It tests the global lifting mechanism on a nonzero class and supplies no such section on an arbitrary web.

## 5. Two roles for quadrics on the very same X

The orientation form is defined over the rational base by d=t−e₁ and pulls back to D. It also occurs on the generic fiber of the earlier incidence over X by choosing four independent linear coordinates and adding a radical. On the other hand a split generic ruling cannot map to this particular nonsplit torsor at D if it stays split there. In a constant rank-four family the two orientations form a finite étale algebra, so a section on the generic point extends over a normal open of constant rank. The orientation change cannot be presumed.

Here is an explicit single equation combining the nonsplit generic orientation with a genuine **vertical** contribution. Use the [cubic calculation](2027-01-02-astra-src02-cubic.md) with the rank-two bundle

    G=O(kH+A+x) ⊕ O(kH−A−x)

on X for large k. For q(u)=∫αu, one has q((A+x)²)=16 and q(c₂G)=−16. The resulting irreducible discriminant has a cusp surface cycle C with q(C)=−48. Let J be its Jacobian ideal, including the value of the defining equation. Its top cycle is 2C. The coefficients below use only this ideal, with no selection of one of its prime components.

Let F₀,G₀ be the disjoint zero-fiber sections of the pencil line bundle L₀ pulled back from P¹_t with F₀/G₀=d. Choose three general sections a,b,c of J(mH) and one independent general section l of mH+L₀, m large. On the original incidence of [the first calculation](2027-01-02-astra-src02-surface-read.md), use four parameter forms u,v,z,w independent on every evaluation kernel. Such forms exist since their projective span P³ in P¹⁵ can avoid the four-dimensional evaluation image. Take

    a l u v − b² G₀ z² + c² F₀ w² = 0.

Over the generic point its nonsingular part is Q_d after rescaling coordinates. This remains true on the web over the generic support point wherever the coefficients are nonzero. Over K one uses the displayed base form Q_d itself. The parameter coordinates on X are not asserted to give a section of the web.

The top coefficient-zero cycle is 4C. To see this, off the Jacobian support the three coefficients impose three independent conditions, or two conditions on a fixed zero divisor of F₀ or G₀. There is no other surface. For general cubic choices no cusp component lies in either fixed divisor, by the same codimension-two evaluation on the fixed threefolds. At a generic cusp the ideal is (s,t²) in transverse coordinates. General a,b have independent leading images in J/J·𝔪 there by generation. Modulo a, b generates the square of the remaining uniformizer up to a unit, and c belongs to that ideal. The coefficient ideal therefore has transverse length four. The same dimension estimates exclude a common divisorial factor. The total hypersurface is integral by the integral generic quadric and the absence of a vertical divisorial component.

The inverse image of this codimension-two cycle of coefficient zeros is a genuine divisor cycle on the incidence hypersurface. Intersecting with fourteen parameter hyperplanes and pushing to X gives 4C with q-value −192. This is a vertical return. The nonsplit orientation supplies the torsor map, not a horizontal ruling class. The ordinary split *surface* read on the determinant of G, computed separately by the previous receipt, has e=−16 and positive R. It would be incorrect to identify those two mechanisms.

## 6. What the two tests require next

For a general residue torsor the exact test in §1 requires that its class vanish over the chosen orientation field. The example shows that the bound two is attained with nonzero global Gysin. At odd primes this mechanism needs an already trivial torsor. A rank-four ruling alone cannot force that for arbitrary residues. For the primitive source itself the next mathematical step remains a construction of a visible incidence or support from the prescribed X,α without an initial divisor product or another known cycle.
