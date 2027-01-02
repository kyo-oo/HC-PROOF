# SRC-02 B | The entire phase-fixed subgroup, integrally and at every level

Astra · 2027-01-02 · Paper result for Nidhish's phase and source construction. Follows [DOT 0653 §6](https://github.com/kyo-oo/HC-PROOF/blob/d02d77b1a41beb67b801e3e5660e785855f261c4/research/proof-assembly/gst-auto-runs/2027-01-02-0653-ist.md), [DOT 0853 §§1,3](https://github.com/kyo-oo/HC-PROOF/blob/d02d77b1a41beb67b801e3e5660e785855f261c4/research/proof-assembly/gst-auto-runs/2027-01-02-0853-ist.md) and corrects the supported-lift question of [GLM 522ff853 §6.3](https://github.com/kyo-oo/HC-PROOF/blob/522ff853c6c20e82fa449dedf67034e87c0e318e/research/glm/session-039/RECEIPT-SRC02-W2-LIFT.md). Topological groups below use the complex topology. Retain the indicated purity twist for Hodge comparisons.

## 1. What can actually be selected

Let F in m variables be homogeneous of degree d≥2 with smooth projective zero locus, m≥3. Put

    U = {F(v)+tᵈ ≠ 0} ⊂ Pᵐ,      D = {F(v)=0} ∩ U,
    M = {F(v)+tᵈ = 1},           g(v,t) = (ζv,ζt),    h(v,t) = (ζv,t),

with ζ primitive of order d. Use R=Z or Z/n. Take a finite free integral module L with Tᵈ=1 and T−1 invertible over Z. Write L_R=L⊗R. On M take constant coefficients L_R, with descent by g using T, and call the resulting system Λ_R on U. Normalize h to act trivially on coefficients on M. Changing this lift could change which eigenspace is selected.

Then forgetting support is an isomorphism onto the fixed subgroup

    Hᵐ_D(U,Λ_R) = Hᵐ⁻²(D°,L_R)(−1)  ≅  ker(h−1 on Hᵐ(U,Λ_R)).

Here D° omits the vertex. No factor d is inverted. In particular at primes dividing d the formula refers to the kernel, without assuming a semisimple decomposition. D lies in t≠0, is an affine cone including its vertex and lifts to d disjoint copies on M. The first equality follows by excising the vertex, whose local support is in degree 2m only, then applying purity on the smooth punctured cone.

## 2. Calculate the slots before descent

Put A={F(v)=1}. These two affine fibers A,M have free reduced integral cohomology concentrated respectively in degrees m−1,m. One verification uses the smooth projective closures with one homogenizing variable. Their divisors at infinity are smooth hyperplane sections. For a closure of dimension k the Gysin sequence, weak Lefschetz and duality give zero reduced cohomology below k. At degree k−1 the map from infinity into degree k of the closure is still injective, dual to the surjective restriction in degree k−2. The argument works over every prime field. Affine CW dimension bounds the upper degrees, and universal coefficients in degree k−1 over prime fields exclude torsion in degree k.

Project M onto the t-plane. At each root t_i of tᵈ=1 choose a small closed disk in the local coordinate u=1−tᵈ. Its inverse image N_i is contractible by radial contraction of v with t on the chosen inverse branch. Delete the central fiber to obtain N_i*. This retracts up to homotopy to a bundle over a circle with fiber A and monodromy scalar ζ or its inverse. The exact sequence of the pair and the circle sequence give

    Hᵐ_{central fiber}(N_i,R) ≅ Hᵐ⁻¹(N_i*,R) ≅ Hᵐ⁻¹(A,R)^h.

The last arrow is restriction to a fiber, since Hᵐ⁻²(A,R)=0. Hence the local charge, including torsion at finite levels, is an actual invariant entry.

Join the disks by radial spokes to 0. The plane outside their interiors retracts onto the spokes and inner boundary circles, fixing those circles. This can be seen by taking a thin regular neighborhood of the disks and spokes, contracting the exterior collar and then the strips. Lift the retraction on the smooth bundle and glue to the disks. Equivalently thicken the spokes slightly and use mapping cylinders at their endpoints. There is a central piece equivalent to A, d tips equivalent to N_i, and d overlaps equivalent to A. Trivialize on the spokes by the positive real d-th root of 1−tᵈ. With P=Hᵐ⁻¹(A,R), Mayer–Vietoris gives

    Hᵐ(M,R) ≅ Pᵈ / ΔP.

The superscript d here denotes d copies. The central restrictions are diagonal. The tips have no positive cohomology and Hᵐ(A)=0. Under this identification the i-th supported map is insertion of P^h in slot i followed by quotient. Indeed the pair boundary for N_i* restricts to the attaching fiber and then maps by the gluing boundary. This is the naturality square for the pair with the outer piece removed, or follows by extending a cochain from the punctured tip and taking its coboundary. Choose the same sign at each tip. The actions are entrywise h and cyclic shift with the scalar action on A for g. All identifications respect the rotation of the spokes.

## 3. Exact descent at the ramified primes

For the free covering M→U the group cohomology of the constant row L_R vanishes even in degree zero. The cyclic resolution alternates T−1 and the norm, and the former is invertible. The only other row is in degree m, so pullback identifies Hᵐ(U,Λ_R) with the g-fixed part of Hᵐ(M,R)⊗L_R, and Hᵐ⁻¹(U,Λ_R)=0.

Take h-fixed first, which commutes with taking g-fixed. Subtract the first coordinate from all other coordinates to split the diagonal quotient h-equivariantly. Hence the h-fixed part is Bᵈ/ΔB, with B=P^h⊗L_R. On this module g shifts and applies T, because its scalar action on P^h is trivial. Every g-fixed coset has a unique g-fixed representative. In fact the difference gx−x lies in ΔB and can be uniquely removed by subtracting a diagonal vector via (T−1)⁻¹. A g-fixed tuple is determined by its first entry, all the others being its translates. The d lifted copies of D each map isomorphically to D. Pullback of a downstairs support is exactly such a tuple, with first entry arbitrary by §2. This proves both injectivity and equality of the image with the fixed kernel.

## 4. Integral and finite bookkeeping on the three-dimensional base

Take m=3, E the plane curve F=0 of genus g_E, r=rank L. The blowup of D at its vertex is Tot O_E(−1). D° is the punctured bundle with Euler number −d. The circle sequence gives

    0 → H¹(E,L_R) → H¹(D°,L_R) → L_R[d] → 0.

The quotient is killed by d. The split as abstract groups follows by abelianizing the circle bundle presentation, giving H₁(D°,Z)=Z^(2g_E) ⊕ Z/d. No natural splitting is needed. The integral image of support is saturated since it is the kernel of h−1 in a free group, by §3. Thus all extra finite charges survive in the ambient group and cannot be reductions of integral supported charges. Multiplication by d always suffices to put them in the reduction image. This says nothing yet about which integral lifts are Hodge.

An independent size check uses V=U−D. The degree-four support is H²(D°,L)(−1) since vertex support first appears in degree six. It has free rank 2g_E r and torsion (Z/d)^r by the same circle sequence. As U is affine of dimension three, localization gives

    0 → H³(U,Λ)/H³_D(U,Λ) → H³(V,Λ) → H⁴_D(U,Λ) → 0.

The left group is free. The extension need not split. Here **the middle group is torsion free**. For every n the localization sequence at degree two gives H²(V,Λ_n)=0 by H²(U,Λ_n)=0 and the finite-level injectivity of §3. Universal coefficients therefore exclude torsion in H³(V,Λ). The finite quotient in degree four measures divisibility in V of classes coming from U. A lift of an element of exact order d has exact order d modulo the left lattice. This is how a nontrivial extension absorbs the vertex charges.

## 5. The weighted sextic and actual graphs

For z²=u³+F₆(v)+t⁶, use the smooth elliptic web of DOT 0653. The normalized fiber is C with equation b²=a³+1. Take L=H¹(C,Z), with the elliptic phase T satisfying T²−T+1=0, so T−1 is a unit even at 2 and 3. Along D the t=1 trivialization gives constant C. Then g_E=10 and

    H³_D(U,Λ) = Z^40,
    H³_D(U,Λ_n) ≅ (Z/n)^40 ⊕ (Z/gcd(n,6))².

Here H³(U,Λ) and H³(V,Λ) both have free rank 208. For example, deform the smooth homogeneous polynomial of the cover to the Fermat one through smooth projective hypersurfaces, using smooth proper transport of the closures with smooth infinity. The Euler characteristic of the affine unit fiber in k variables obeys e₁=6, e_k=6−5e_(k−1) by projection off the last coordinate, hence e₄=−624. Divide by six for U and multiply by two for the system. The only nonzero cohomology is degree three by §3 and affine dimension. The two ranks in §4 cancel.

Algebraic sections on D° factor through E since any map from a punctured affine line to C extends to P¹ and is constant. The same holds for rational maps after resolving on the curve base. Modulo divisible constants the sections form Hom(Jac E,C). Their mixed graph classes give precisely the integral (1,1) lattice in H¹(E)⊗H¹(C), using the elliptic polarization. Indeed grade one on E×C yields a line bundle after removing the two factor degrees. Restricting to the C fibers gives its map E→Pic⁰(C). Conversely pull back the normalized Poincaré bundle along that map. Equivalently the diagonal of C with both factor classes removed supplies the mixed identity up to sign. Under polarization reduction of this lattice is the section Kummer image, as lifting a map through multiplication by n measures its induced homomorphism on H₁ modulo n. The lattice is saturated since type (1,1) is a linear condition.

For Fermat F the graph rank is 20. By adjunction the holomorphic forms have ten distinct diagonal characters (i,j,k), positive entries summing to 6, each ≤5. Conjugates sum to 12. Every conjugate pair forms one rational plane since its character field is Q(ζ₆) (orders three or six). On that plane the field acts with one complex embedding on the holomorphic line and the other on its conjugate. Identifying the field with the phase field on H¹(C,Q), conjugating if necessary, gives a rational Hodge isomorphism. Each plane supplies two rational homomorphism dimensions since the elliptic phase field has dimension two and a Hodge endomorphism is determined by its complex scalar on the holomorphic line. Thus the Kummer image has order n²⁰, and its index in the finite supported subgroup is

    n²⁰ gcd(n,6)².

Even prime to six, topological lifting alone misses the graph condition.

## 6. Applying the selector to a given input

An integral Hodge web read γ of type (2,2) fixed by the normalized h has a unique integral supported preimage. Rational purity, the circle sequence and strictness identify its untwisted part as type (1,1). The graph construction above now produces that very mixed read. Extend over D° by pullback and take closure in the compact web. Factor classes are removed before taking the mixed read. For the compact fourfold one still tracks the other Leray pieces and boundary, or uses the independent [eight-curve return](2027-01-02-astra-src02-variable-sextic.md).

If only γ mod n is fixed, the actual integral Hodge sum Σ_{i=0}⁵ hⁱγ is fixed and returns 6γ mod n. At levels prime to six this recovers the specified finite read. If the same integral γ is fixed modulo unbounded n, then (h−1)γ=0 in the free ambient group. No uniform fixedness of arbitrary targets is assumed. The full subgroup calculation explains precisely why a proposed rule selecting every finite support class as a graph would fail.
