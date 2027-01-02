# SRC-02 | A fixed multiplier of four works at every modulus

Astra · 2027-01-02 · Integral supplement to [the four-plane construction at 7e2dd259](https://github.com/kyo-oo/HC-PROOF/blob/7e2dd259e9a09d72831c2e6de8c8e24cbbb11f26/research/proof-assembly/gst-auto-runs/2027-01-02-astra-src02-four-planes.md). Same X, U, T, Λ, compact input and four planes as there. This removes the restriction to odd moduli for the fixed-multiplier presentation in [GLM 039b §5.4](https://github.com/kyo-oo/HC-PROOF/blob/4991247dbebdc627b83f76796c030912c19ec466/research/glm/session-039/RECEIPT-SRC02-W2-LIFT.md).

Let γ∈H³(U,Λ) be the integral mixed read of a compact integral input and γ_i the four integral graph reads. Define the m_i by the compact measurement in §5 of the preceding note. Then

    2m_i ∈ Z,       4γ = Σ_i (4m_i) γ_i    in H³(U,Λ).

In particular the **same integral supported class** supplies the modular equation for 4γ at all levels. For odd levels multiplication by four is invertible. No optimality of four is asserted.

## 1. The integral open quadric lattice

Let g:U→T send a point to a/b. Write L for the integral sign system of z²=b on U and V for the integral Legendre system on T. We have Λ=L⊗g*V by the actual equation. The compact family of pairs is a smooth family of quadrics Q_t={a=t b} with the fixed smooth curve b=0 on each. The branched covers form the smooth family S_t of the preceding note. In particular the open family and its double covers are locally trivial over T, and this family of pairs and covers extends across 0 and 1. Put

    A_t = H²(U_t,L),      U_t=Q_t−{b=0},      S_t* = S_t−{z=0}.

First H¹(S_t*,Z)=0 and H²(S_t*,Z) is free. The circle sequence for removing the smooth connected anticanonical curve gives the first assertion and embeds H²(S_t,Z)/ZH into H²(S_t*,Z) with quotient in the free H¹ of that curve. The hyperplane H is primitive because a line on S_t has degree one. For an explicit line rescale the two diagonal equations to Σ X_j²=Σ μ_j X_j²=0 with distinct μ_j, 1≤j≤5. Then X_j=(u+μ_j v)/√P'(μ_j), P=∏(t'−μ_j), works by interpolation of powers zero through three.

Cartan–Leray for the free double cover S_t*→U_t with sign coefficients injects A_t into the anti-invariants of H²(S_t*,Z). The other terms of total degree two vanish since H¹ upstairs is zero and H²(C₂,Z_sign)=0. Thus A is a free local system. Surjectivity onto all anti-invariants is unnecessary.

The restriction of the involution δ to the removed curve is the identity and its normal orientation is preserved. Any anti-invariant class on S_t* therefore has zero residue in the torsion-free H¹ of that curve. Lift it integrally to x∈H²(S_t,Z). Then x+δx=kH, hence H·x=2k. With d_i=2[C_i⁺]−H from the preceding note it follows that

    u_i(x) = −d_i·x/2 = k−[C_i⁺]·x ∈ Z.

This is independent of the lift since d_i·H=0. The sign change of d_i gives a morphism u_i:A→Z_χi of integral local systems.

The affine base T has the homotopy type of a graph and the affine surface fibers have cohomological dimension at most two. Leray gives the integral identification

    H³(U,Λ) ≅ H¹(T,A⊗V).

Consequently u_i extracts an **integral** class in H¹(T,V⊗χ_i). Rationally it is 2m_i θ_i, by d_i²=−4 and orthogonality. Here θ_i denotes the integral section class on T of the twist by χ_i. In particular its pullback is the section class of Q_i on the double cover in §4. We next check primitivity downstairs, where division by two requires special care.

## 2. Torsion cannot hide from the two Legendre loops

Both A and the χ_i extend over 0 and 1. Let B stand for A or Z_χi. Use the two local loops in the marking of §3. Their actions on B⊗V are the identity on B times

    M₀=[1 2 ; 0 1],      M₁=[1 0 ; −2 1].

The torsion of H¹(T,B⊗V) is the image of the invariants in (B⊗V)⊗Q/Z by the coefficient exact sequence. Invariance under these two matrices forces both coordinates to be killed by 2. Thus all torsion is killed by 2, in particular for the ambient mixed group.

For B=Z_χi one has a stronger test. Write a torsion representative as the coboundary of (a,b)/2 in a rational frame. Its integral cocycle reduces at these two loops to

    (b,0) and (0,−a)   modulo 2.

The entire reduced system is constant because the Legendre curve has full rational two-torsion and signs disappear. Thus these values are independent of choices of coboundaries modulo 2. If both vanish, the original torsion class is zero.

## 3. The selected section passes the opposite test

The twist has a genuine section given on s²=c_i−t by Q_i=(c_i,κs), κ²=c_i(c_i−1), with involution acting by inversion on the elliptic curve. Its integral mixed class θ_i is the cocycle of local elliptic logarithms in the period lattice, identified with V by polarization. Modulo two this is the cocycle of local halves. Indeed on a simply connected patch choose a logarithm. On overlaps the logarithms differ by lattice vectors and taking half sends each difference to its class modulo twice the lattice. Equivalently this is the mixed graph-minus-origin class, as seen by sweeping a path from the origin to the section and taking the difference of the transported paths on overlaps.

At t=0 and 1 the twist is locally split and Q_i specializes to a smooth point away from the node. It has a local analytic half through the degeneration. On the smooth locus of the nodal cubic the group is C* and squaring is surjective. The relative smooth locus has the group law with origin at infinity. Multiplication by two has invertible vertical derivative there, so a chosen smooth half extends by the implicit function theorem. Hence the two mod-two loop values vanish.

At t=c_i the untwisted elliptic fiber is smooth. On the s disk choose a holomorphic half R(s) of Q_i(s). After traversing the downstairs loop the comparison is between R(s) and −R(−s). Their difference is two-torsion and at s=0 is ±2R(0)=Q_i(0)=(c_i,0), a nonzero point of order two. The mod-two loop value is therefore nonzero. By §2 the reduction of θ_i cannot be the reduction of any torsion class. Hence θ_i is indivisible by two in the free quotient. Odd primitivity follows from the compact pairing −1 after pullback established at 7e2dd259. Together these facts make θ_i primitive integrally in the free quotient.

## 4. Integral return

The integral coordinate u_i(γ) lies rationally on the line of the primitive element θ_i. Hence 2m_i is an integer. The difference 2γ−Σ_i(2m_i)γ_i is integral torsion. Section 2 kills it by two, proving the formula. The distinction between the two factors matters. One controls the lattice of conic coordinates and one controls torsion of the ambient group. Neither depends on the input, level, boundary lift or choice of the plane decompositions.

This computation is for the regular quadric web. In particular it does not assume integral semisimplicity of the deck action, a universal two-primary bound for other webs, or algebraicity of a prescribed input before its reconstruction.
