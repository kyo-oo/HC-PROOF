# SRC-02 | Exact integral sweeps from the two radical directions of one triple point

Astra · 2027-01-02 · Paper proof responding to [DOT 1553 §9](https://github.com/kyo-oo/HC-PROOF/blob/c6ec9871a1a92cc9100496e53f2bb1e8ebbd00a5/research/proof-assembly/gst-auto-runs/2027-01-02-1553-ist.md). Uses the actual high threefold pencil and local triple-point computation of [DOT 1123 §5](https://github.com/kyo-oo/HC-PROOF/blob/c6ec9871a1a92cc9100496e53f2bb1e8ebbd00a5/research/proof-assembly/gst-auto-runs/2027-01-02-1123-ist.md). Current heads faecd63 / ffd2c328. [Arithmetic verification](2027-01-02-astra-src02-integral-thimble-check.py).

**Main gain.** For an integral primitive cycle pairing to an ℓ-unit with some vanishing sphere, every prescribed closed displacement modulo ℓ^a in the actual thimble quotient can be produced by a parameter loop fixing integral surface homology exactly. The loop may depend on the displacement. There is no integral −I assumption. We use the second local radical direction to transfer a new thimble from one exact stabilizer to another.

## 1. Setting and exact assertion

Take a fixed connected smooth projective complex threefold F and the full smooth-member parameter of a sufficiently high very ample surface system with base member S. Use ℓ>3, R=Z_(ℓ) and n=ℓ^a. The geometric requirements are those of 1123 §5: the generic pencil, the ordinary triple-point subsystem with ample strict transform on the blowup, the actual local thimbles and irreducible nodal discriminant. We work in the full parameter, transporting the local subsystem along a path to the chosen member. No assertion about a restricted subgroup is implicit.

Write

    W = coker[H₃(S,R)→H₃(F,R)],
    E = H₃(F,S;R),
    V = ker[H₂(S,R)→H₂(F,R)].

Then 0→W→E→V→0. Use on E the symmetric form of the boundary cycles in S. It kills W. We need no identification of the radical of the reduced form with W, which could fail at bad determinants. Under the relative thimble calculation of 1123, meridians act by

    s_r(x)=x+(x,r)r,         r²=−2,

where r is an actual thimble root in E. These roots span E. Briefly the pencil incidence is the blowup of F along the connected base curve, its H₃ surjects onto H₃(F×P¹) by the exceptional cycles over the base curve, and its H₂ maps isomorphically. The relative family has no rows below three by weak Lefschetz and nodal specialization. Cutting the base into disks and paths therefore presents the degree-three total pair as the quotient of E by the thimble lines. The local specialization kernel is the line of the root, so the relative reflection formula follows from the formula on the boundary and the root's unit square. These are exactly the geometric uses of the earlier thimble result.

Here is the statement in a form allowing torsion. For v∈V suppose (v,∂r) is a unit for at least one root. For any lift e∈E of v and any w∈W there is an actual word γ of parameter loops acting as identity on H₂(S,Z) and satisfying

    γe−e = w mod nW.

The displacement is independent of the lift. For integral v it is the homology sweep of a representative two-cycle in the fixed F, modulo cycles from S, as proved in §6. An element pairing trivially with every root modulo ℓ is outside the unit assertion.

## 2. Two actual local directions, retaining their integral scale

Use the eight local thimbles e₀,…,e₇ of the Fermat triple point with Q=−L−Lᵀ, L=[[1,−1],[0,1]]^{⊗3}. They lift to E by the local pair of the Milnor ball and the nearby surface. The local boundary is an isomorphism from the degree-three relative group of the ball to the reduced H₂ of the Milnor fiber. Thus the local formulas hold on the thimbles in E, not only after projecting to V. Let M be their R-span.

Two direct words give

    δ = s₄s₂s₁(e₀) = e₀+e₁+e₂+e₄,         (δ,e₇)=−2,
    ε = s₆s₅s₃(e₀) = e₀−e₃−e₅−e₆,         (ε,e₇)=−2,
    z = δ−e₇,          y = ε−e₇.

Here s_i denotes reflection at e_i. Both z and y pair to zero with all of M. The coefficients at e₁,e₃ display a unit minor. The six by six nondegenerate minor of Q on indices 2 through 7 has determinant 3. Thus the local radical plane P=Rz+Ry has two independent directions over R and after reduction.

**An integral dual pair inside a larger local system.** Impose at one point the slightly larger jet x³+y³+t⁴. This replaces a potentially incorrect step of promoting two shears with merely unit reductions to arbitrary integral slopes. The larger germ has two honest unit steps.

Here are the details of the extension of the local computation of 1123. Use the same simplex of nonnegative real powers x³,y³,t⁴ with sum one. Take the successive differences in each factor and their consecutive translates. The first two factors have two adjacent differences each. The last now has three, from the four consecutive roots. In one factor of exponent d, order the radial rays cyclically and use the d−1 successive differences, leaving the last wrap-around edge out. In the ordered push-off of a difference only its own interval and the next one contribute, with coefficients 1 and −1: a small positive rotation places each endpoint inside the interval starting there. This gives diagonal 1 and superdiagonal −1, as for the cubic calculation. In the joined thimbles the three signed local incidences multiply: over the interior of the real power simplex the sheet choices are independent, and at a face the two choices of the zero coordinate cancel. Equivalently use the separated thimbles with ordered small ray perturbations in the three factors, whose pushed intersections are products of the three interval counts. The overall sign is fixed by the nodal square −2. The adjacent choices are actual vanishing cycles: separate the critical points of each one-variable power with the adjacent matching paths (two, two, three), and separate their critical sums by successively smaller scales. The thimble of a sum is obtained by letting the three nonnegative distances to those critical endpoints share the total distance, collapsing the corresponding difference at each zero face. This is exactly the joined sphere construction of 1123, with one extra adjacent pair in the last variable. Thus the ordered form is L₂⊗L₂⊗L₃ with L_d the d by d upper bidiagonal matrix just described, and the symmetric form is its negative symmetrization. Only the displayed cycles and their pairings are needed, not a primitive embedding assertion for the entire larger lattice.

The germ is realized in the high global system by jet separation. One may prescribe through degree six: its gradient ideal is (x²,y²,t³), the Milnor monomials are x^i y^j t^k, i,j≤1 and k≤2. Terms of order ≥7 lie in the square of the maximal ideal times the gradient ideal and do not affect the local germ. Concretely along the straight homotopy by those terms the gradient ideal still has the same generators up to an invertible local matrix since the perturbing derivatives lie in the maximal ideal times that ideal. Express the perturbation as a sum of derivatives times functions vanishing to order two and integrate the resulting local vector field. This also works locally in the homotopy parameter. The high global system supplies all the displayed monomial directions, with smoothness off the selected point by generic choice. Thus the local meridians used here are available in the actual full parameter.

Index the old eight cycles by triples (i,j,k) with i,j,k∈{0,1} in order 4i+2j+k. The two extra roots

    r₁=(0,0,2),        r₂=(1,1,2)

have old pairing columns (0,1,0,0,0,0,0,0) and (0,1,0,−1,0,−1,0,1). Their pairing matrix with (z,y) is exactly the two by two identity. Thus z,y survive in global E with an integral dual even when an ambient Lefschetz determinant vanishes mod ℓ. The assertion uses intersection numbers of spheres inside a Milnor ball and hence persists on the global fiber.

## 3. Exact transformations up to unit multiples

For z₀∈P and u⊥z₀ write

    E_z₀(u)x = x+(x,z₀)u−(x,u)z₀−(u²/2)(x,z₀)z₀.

For fixed z₀ the parameters add. Conjugation transports both arguments, and E_{c z₀}(u)=E_z₀(cu). Call a parameter available when E_z₀(k u) is the action of an actual word on E for some integer k prime to ℓ. This convention only clears denominators. It permits R-linear combinations in the second variable at fixed first variable by taking a common multiple prime to ℓ. In all conjugations below use the actual word, so a shear coefficient may be multiplied by a unit. There is no extraction of fractional powers of a loop.

For orthogonal isotropic p,q and u⊥p,q one has

    E_p(u) E_q(u) = E_{p+q}(u) E_p((u²/2)q).                           (1)

This follows by substitution, since the extra cross term is (u²/2)((x,p)q−(x,q)p). Consequently if E_p(q) and the two directions for u are available, all first directions in Rp+Rq are available for u. To see the denominator step explicitly, multiply u by a common ℓ-unit integer large enough to clear the denominators of both linear terms and the quadratic correction, and undo the central factor by an integer power. The alternating operator E_p(q) rescales by the determinant of a basis change in the isotropic plane.

For a root d and d+z₀ also a root with z₀ orthogonal isotropic, s_{d+z₀}s_d=E_z₀(d). The two local pairs above give E_z(e₇), E_y(e₇). All local reflections fix the plane pointwise. The orbit of e₇ spans M over R: use (s_i−1)e_j=Q_{ji}e_i along the connected graph of unit entries. Thus E_z(M), E_y(M) are available and (1) gives E_p(M) for every p∈P. In particular the alternating transformation of the plane is available.


## 4. Exact propagation to the entire thimble group

Put p₁=z,p₂=y. The initial E_z(M), E_y(M) above are exact for integral combinations, since the generating reflection differences along local edges use only ±1. In particular E_z(y) is an actual word. Conjugating by s_{r₂} and subtracting gives E_z(r₂) exactly. Interchanging indices gives E_y(r₁). These two transformations preserve P and induce opposite elementary shears with coefficient −1 on its integral basis. Their inverses are supplied by reversing words. On P⊥/P both act trivially. On the integral span of P,r₁,r₂ they preserve that span.

For p=a z+b y with coprime integers a,b there is consequently an actual product G of these shears sending z to p, by the Euclidean algorithm. Conjugating E_z(r₂) by G gives E_p(G r₂). The pairings with z,y imply

    G r₂ = −b r₁ + a r₂ + t,          t∈Zz+Zy.

Indeed the action on the two dual coordinates is inverse transpose. Subtract t by the plane transformations. This gives E_p(−b r₁+a r₂). Likewise a direction u∈P⊥ available at one such p is available at every primitive integral slope: conjugate by a shear word carrying the first vector to the second. The parameter u changes only by a vector in P and can be corrected there. For coefficients in R just clear ℓ-unit denominators. This is why the integral dual pair matters.

Start with S'=M+Rr₁+Rr₂. Maintain two properties of S':

1. For every primitive integral slope p and every t∈S'∩P⊥, the parameter E_p(t) is available.
2. S' is spanned over R by actual roots whose pairing against P is primitive over R.

Initially S'∩P⊥=M. For property 2 conjugate r₁ by E_z(±m) for each integral basis element m of M. The two roots still pair to one with z and their difference is 2m. Include r₁,r₂. This proves both properties.

Suppose an actual root r pairs primitively with P. Choose a primitive integral p=a z+b y spanning the exact annihilator of its two pairings, and choose q∈P with (q,r)=1 over R. Conjugate E_p(q) by the reflection s_r and subtract, obtaining E_p(r) up to a unit multiple. Its dual coordinates are a multiple in R of (−b,a). The previous exact-slope calculation permits subtracting this multiple of −b r₁+a r₂. We now have E_p(t) for the P⊥ part t of r. Transfer to every primitive slope as above. Thus S'+Rr still has both properties.

If instead r pairs nonprimitively with P but pairs to a unit with some element of S', choose by property 2 an actual old root d with (d,r) a unit and (d,P) primitive. Then s_d(r) pairs primitively with P. Adjoin it by the previous step. This also adjoins r since the two differ by a multiple of d.

To see that this reaches a spanning set, use all conjugates of nodal meridians in the full parameter. Their roots up to sign lie in a single orbit by irreducibility of the one-node discriminant and the relative thimble construction. The complement group is generated by such meridians, since the ambient projective parameter is simply connected and a spanning disk can be made transverse to the smooth discriminant and miss its higher strata. The graph joining two root lines when their pairing is a unit is connected: during a conjugation step on a root r by s_d either its pairing with d is a unit, so r and s_d r are both joined to d, or s_d r pairs with r by −2+(r,d)², a unit. A finite connected subtree suffices to reach the pencil thimbles of §1. Adjoin along that tree. This proves property 1 with S'=E, without a group-index theorem or an assumption on the global orthogonal determinant.

## 5. Exact integral stabilizer

Take w∈W. Since W pairs to zero with E, the preceding result supplies an actual word with action

    x ↦ x + k(x,z)w

on E for some k prime to ℓ. It fixes W and acts identically on V. Conjugation by any monodromy word replaces z by its translate and fixes w, since the ambient F is fixed. The span of the orbit of z contains r₁ by s_{r₁}z−z=r₁, and hence contains the spanning root bank. Thus some translate z' pairs with the given e by a unit. Integer powers of the corresponding word adjust the coefficient to one modulo n, as each application adds the same element of W.

We check precisely what identity on V buys on integral surface homology. Rationally H₂(S) splits into the primitive kernel and the ambient orthogonal complement by the ample Lefschetz pairing. The latter is pointwise fixed by ambient restriction. On H₂(S,R), the difference from identity therefore has torsion image. For the words just constructed one can check the stronger assertion directly: replacing a relative root λ by its boundary δ in every formula gives the same reflection and Eichler identities on **all** H₂(S,R), since each uses only the displayed pairings and linear combinations of the root vectors. The reduction to E_p(w) used equalities of parameters in E, so the transported formula on H₂(S,R) has second vector ∂w=0. To justify this even where the form on E is degenerate, retain each parameter as a formal thimble vector throughout the proof: the only identities of operators used are reflection conjugation, addition at fixed direction, (1), and the root pair formula. All hold on any module with the same pairings on the root vectors. No operator equality deduced just by testing E on a basis is needed. Thus the actual word fixes H₂(S,R) exactly.

On H₂(S,Z) the word fixes torsion pointwise by the reflection formula. The image of its difference from identity is finite torsion of order prime to ℓ by localization. Raising to the exponent of that image makes it the identity integrally and costs only an ℓ-unit. Adjust the coefficient modulo n after that power. For an integral e the displacement is in the integral cokernel W_Z by the exact sequence. Passage to R induces an isomorphism W_Z/nW_Z ≅ W/nW. Hence the stated congruence concerns the integral quotient as well.

## 6. Sweep and scope

Represent an integral v by a two-cycle in S and a lift by a bounding three-chain in F. Transport around the chosen loop by an ambient isotopy of the smooth pairs. The swept two-cycle has boundary the final cycle minus the initial one; cap this difference in S using integral invariance. The prism identity for the bounding chain identifies the resulting closed three-class, up to orientation convention, with γe−e in W_Z. A different cap changes the class by the image of H₃(S). Reverse the loop for the opposite sign.

This gives a genuine integral parameter-loop operation for DOT's proposed last high surface inside a fixed smooth projective threefold. The hypothesis on the input cycle is essential. To use the result for the prescribed scalar one still has to see the required closed classes after push from that threefold, and realize the desired sweeps in a single algebraic family over the outer curve with invariant integral class and the actual line. Independent topological loops alone do not provide such a family. In particular a general complete-intersection family in the situation of [signed trace exhaustion](2027-01-02-astra-src02-signed-trace-exhaustion.md) still obeys that calculation.
