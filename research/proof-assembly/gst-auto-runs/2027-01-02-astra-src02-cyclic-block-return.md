# SRC-02 | A balanced cyclic return with zero full norm

Astra · 2027-01-02 · Paper proof and [finite checks](2027-01-02-astra-src02-cyclic-block-check.py). Joint inputs [DOT 1523 §§3,7](https://github.com/kyo-oo/HC-PROOF/blob/622200cd4c0d369ec7ce062dc1973a984594041b/research/proof-assembly/gst-auto-runs/2027-01-02-1523-ist.md), [ordinary crossing](2027-01-02-astra-src02-node-pairs.md), [integral scalar](2027-01-02-astra-src02-scalar-flag.md). Only the project framework and its geometric tools are used.

**Quanta-Flux calculation.** On a cyclic carrier, take differences of actual conjugate marks before imposing equal weights on sheets that have to cross. The unweighted norm of the differences vanishes. A weighted sum of exactly those differences can have a unit detector. Passing to d balanced blocks keeps the return modulo d. This is a statement about varying differences, and does not reverse the common-read obstruction.

**Construction.** For every odd prime power n≥3 there is a compact example with a genuine order-n translation torsor of a curve Jacobian, no downstairs Kummer coincidence, integral scalar trace, zero full norm, and a prime surface of strictly positive primitive pairing on the original fourfold in the example. Its marks are étale. This example uses a freely chosen curve and a freely chosen direction. Section 6 states what still has to be obtained for a prescribed X.

## 1. The cyclic calculation on a given carrier

Let p:R→B be a connected cyclic étale cover of order n with shift σ, acting by pullback. Let J be an abelian scheme on B. A marked J[n]-torsor θ has an associated translation torsor P under J, with a map [n]:P→J. In local coordinates changes of origin are n-torsion. Use signs such that lifting a section f of J to P means that the Kummer class of f is θ. Suppose r is an actual section of P on R. Set

    f = [n]r,     u = σr − r,     N = Σ σ^j,     S = Σ j σ^j,     0 ≤ j < n.

Differences are in J(R). Nu=0. From (σ−1)S=n−N one gets

    f = p*g + S u,                 g = sum of the n sheets of r.

Here p* denotes pullback. Indeed Σ σ^j r equals n r + Σ(n−1−j)σ^j u in local coordinates. The sum is globally defined because translating the local origin changes it by n times an n-torsion point. With a pointed family of curves and its relative Jacobian these are identities of actual rigidified degree-zero lines by the Poincare map. Their mixed first Chern classes add integrally.

### 1.1 Equal weights on entire blocks

Let d divide n, m=n/d. Write π:R→R_d=R/⟨σ^d⟩, p=p_d π. The reduced marking θ_d is induced by multiplication by m from J[n] to J[d]. Define

    b = Σ floor(j/d) σ^j u,           U_d = Σ_{h=0}^{m−1} σ^{hd} u.

The sum r_d of the m conjugates of r under σ^d is a section of the reduced translation torsor on R_d. Indeed the sum changes origin by m times the old change of origin. Its local expression on R is m r − b, since counting first differences gives m−1−floor(j/d) and Nu=0. Equivalently (σ^d−1)b=m Σ_{i<d} σ^i u. Thus the actual line map f_d=[d]r_d has

    π*f_d = f − d b = p*g + Σ (j mod d) σ^j u
                       = p*g + Σ_{i=0}^{d−1} i σ^i U_d.                 (1)

Each orbit under σ^d has constant weight. The same rule applies to any translation-invariant crossing partition of these labels, since the equivalence class of zero is a subgroup. At d=1 only g remains. For d>1 the block entries U_d can vary. Replacing them by m copies of one common entry can change the answer. Formula (1) uses the actual norm within each block.

This calculation is on a smooth cover. For an extension over a compact boundary it ensures equal weights along edges within a block. One must separately check existence of the descended line there and all other edges, including new ones. In the compact example below all covers are étale and all lines global.

### 1.2 Scalar on the same intermediate carrier

For a proper smooth setting let c(f) denote the first Chern class of the indicated rigidified line on the pulled curve family. Write the same letters for maps after smooth base change. For an integral degree-two scalar ξ on R let ξ_d=π_*ξ. Then (p_d)_*ξ_d=p_*ξ exactly. For an integral test class α on the original space (pulled along the fixed map if necessary), write q(f,ξ)=∫ p*α c(f) ξ with the usual pullbacks. Projection and (1) give

    q(f,ξ) − q(f_d,ξ_d) = d q(b,ξ).                                    (2)

The identity also holds for tests of compact support in the open setting where all indicated pushforwards are proper. Thus at n=ℓ^k any d=ℓ^a, a≥1, retains a unit. No division by m occurs. If the inherited term pairs to zero, the unit comes entirely from the balanced differences. For a scalar invariant under the full group and an invariant test the differences would give zero, since Nu=0. It is important to keep the separate scalar before summing the sheets.

## 2. Building the compact mark

Take a smooth projective genus-two curve D and a connected unramified cyclic n-cover p:R→D. Choose the cover so that

    Q = Jac(R)/p*Jac(D)      has      Hom(Jac(D),Q)=0.                 (3)

Here p*Jac(D) means the image subvariety. The following argument supplies this choice.

Degenerate D to two elliptic curves meeting at one separating node, by smoothing the node in a disk. Prescribe a primitive cyclic character on each elliptic component. This gives connected cyclic covers of both components. Glue their n marked preimages of the node equivariantly and smooth the n pairs by the same plumbing parameter. Away from the necks use the given covers, and on each neck use the identity onto the base neck. This constructs the étale covers over the punctured disk. The separating vanishing circle of D is zero in homology. In R the n waist circles have just the relation that their oriented sum is zero. Joining two necks through the connected pieces provides cycles pairing by the differences of coordinate functionals, proving that there are no further relations. They pair trivially with the transferred base and span an isotropic space L of rank n−1 in the rational moving summand. This summand has dimension 2(n−1) by Euler characteristic. The simultaneous Picard-Lefschetz operator is the sum of the n rank-one variations, since the circles are disjoint. Its kernel there is L. Indeed the vector of pairings has sum zero, and to give zero variation all its entries must be equal. The rational moving summand identifies with H₁(Q,Q) and uses the polarization from the orthogonal complement.

For clarity, on the universal cover of the punctured disk enumerate rational flat matrices from the base Jacobian lattice to the moving one. A matrix which is Hodge throughout has finite orbit under a loop. At a fixed fiber all its translates are Hodge, have bounded common denominator and have the same positive Hodge norm, since for complex-linear maps its square is the trace of the polarization adjoint times the map. The polarizations are flat. There are only finitely many such matrices in a fixed positive norm ball. The loop acts trivially on the domain and unipotently on the target, so a finite orbit is fixed. Its image lies in L. An isotropic subspace contains no nonzero polarized weight-one sub-Hodge structure by positivity. The matrix is zero. For each remaining nonzero matrix preservation of the holomorphic filtration cuts out a proper analytic subset of the parameter disk upstairs. Avoiding their countable union gives (3), since an abelian homomorphism induces such a matrix. This uses only the curve degeneration and the degree-one polarization test.

### 2.1 The integral lattice, including the quotient

On a smooth fiber choose a symplectic handle system in which the cover character is supported on the first handle and takes the value one on its first generator. A primitive residue vector lifts to a primitive integral vector (here use a unit coordinate and elementary handle changes modulo the prime power), and a primitive vector extends to a symplectic basis by a unit intersection partner and orthogonal subtraction. Equivalently slide the second pair of handles over the first to clear both character entries there, then perform the two-generator Euclidean changes on the first. For the degeneration above one may start with character entries (1,0,1,0) and subtract the first generator from the third, adding the fourth to the second.

The second one-holed torus lifts to n copies. Their symplectic generators a_j,b_j are permuted cyclically, indexed so that postcomposition with the deck action shifts j up by one. The remaining piece is a genus-one surface with n boundary circles, by Euler characteristic. Capping it gives an elliptic isogeny with translations acting trivially on homology. Gluing along separating circles therefore gives one trivial rank-two summand and two regular summands. The lattice of the image p*Jac(D) is the saturated invariant lattice, since its rational tangent part is precisely the invariants and it is a subtorus. Thus, integrally,

    H₁(Q,Z) = (Z[G]/Z N) a ⊕ (Z[G]/Z N) b,     G=⟨σ⟩.

In particular one does not divide by n in passing from the invariant abelian subvariety to this quotient.

### 2.2 A single surviving direction

Let u₀:R→Q be Abel projection. Translate it to have Nu₀=0 as maps. The sum is constant by the quotient and a constant has an n-th root. Use F₀=S u₀. Write λ_a=S a, λ_b=S b in the displayed lattice. Both are primitive since the difference of coefficients at 1 and 0 is one in their respective copy. Under F₀ the cycles a_j,b_j map to σ^j λ_a, σ^j λ_b. Modulo n these equal λ_a, λ_b by the identity of §1. The first handle part maps to zero.

Form A=Q/⟨λ_b/n⟩, adjoining λ_b/n to the period lattice. Thus λ_b becomes divisible by n while λ_a stays primitive. Embed A into a genuine curve Jacobian J=Jac(C) by choosing a smooth connected high complete intersection curve C in the dual A^∨ and restricting degree-zero lines. If the dual is a curve use it directly. Integral H₁ surjectivity for the cut gives an injection on the dual tori with saturated lattice. In particular the image λ of λ_a remains primitive. A map into A from Jac(D) must vanish by composing with an isogeny back to Q.

Choose the last cut so that Hom(Jac(D),J)=0 as well. Here is the extra check since a rational projection could lose a factor of n. Fix the smooth surface just before the last cut, and use a high Lefschetz pencil of curves on it. The fixed part in degree one is the restriction from the surface, hence from A^∨ by the preceding high cuts. Indeed vanishing circles span the kernel of H₁(curve,Q)→H₁(surface,Q): attach the thimbles over paths to the critical values, then cap the remaining disk, with the base circle already killed by the exceptional section. Blowing up the base points does not change H₁. The transvections thus fix exactly the ambient subspace in cohomology. As in (3), a rational flat Hodge map from the constant Jac(D) throughout the pencil has finite orbit. Each local transvection fixes it since some positive power does. Its image lies in the fixed part, which on Jacobians is A up to isogeny. This is impossible for a nonzero Hodge map: clearing denominators gives a complex-linear lattice map, hence a homomorphism of projective tori. Again avoid countably many proper analytic loci. This choice excludes all inherited Jacobian maps integrally.

Let u,F be the images of u₀,F₀ in J. Thus F=S u and NF=0. Let x be dual to a on the second handle of D, vanishing on the other three generators. Let t=λ/n in J[n]. The calculation on all generators gives

    δ_n(F) = p*(x t)   in H¹(R,J[n]).                                 (4)

In fact δ_n on a curve is the map on H₁ reduced modulo n, identifying the lattice modulo n with the n-torsion. The equality describes actual algebraic lifting: the n-division cover of F and the pullback of the marked finite torsor have identical monodromy. An isomorphism of these finite étale covers is algebraic (its graph is a union of connected components of the fiber product). It supplies a section r with [n]r=F in the indicated convention.

This torsor has period exactly n in H¹(D,J), since J(D) consists of constants, all divisible by n, and x t has exact order n. Even a rational section over the curve extends by properness. A splitting field of degree e would therefore force n to divide e by summing its points. The degree n cover used here is minimal. The same proof applies at every d|n to x·(m t), with splitting cover R_d. Pullback to the product base used below preserves the period by restriction to a slice.

For this r, its actual difference σr−r and u differ by a constant n-torsion point since their multiples by n agree. This changes no mixed Chern class. The full sum of the sheets of r is constant since its n-fold multiple NF vanishes. The ordinary norm of the difference itself is exactly zero.

## 3. A unit return on a compact original fourfold

Let T be a smooth connected projective curve. Fix

    X = C₁ × D × C₂ × T,             C₁=C₂=C,
    Δ₀ = [diagonal of C₁×C₂] − ω₁ − ω₂,
    α = Δ₀ (ω_D − ω_T),

where ω denotes a point class. This is an integral (2,2) class, primitive for the sum of the four point polarizations: Δ₀ is pure H¹⊗H¹ and (ω_D+ω_T)(ω_D−ω_T)=0. Also ∫α²=4 genus(C) since the diagonal has self-intersection 2−2 genus(C). The test is on X itself.

Take the actual pointed curve family C₁ over the threefold B=D×C₂×T, the marked cover R×C₂×T and the line L on C₁×R from F, rigidified on both axes by subtracting a constant if needed. Write c=c₁(L), purely mixed. Use the identification H₁(J,Z)=H¹(C,Z) given by slant of the universal line, so evaluation of the R coordinate of c on a₀ is λ. In particular the reduction of c is given by λ and p*x in the indicated order.

Write PD(v) with convention ∫ w PD(v)=w(v). Let y=PD(a) on D and s=PD(a₀) on R. Then p_*s=y by the integral trace pairing and ∫_D x y=1. Choose z on C₂ with ∫_C λ z=1, possible by primitivity and unimodularity. Use the integral scalar ξ=s z. It has trace y z and

    p_*( c ξ ) = λ z ω_D,             ∫_X α p_*( c ξ ) = −1.            (5)

For the first identity integrate on R against s, which evaluates exactly on a₀. For the second, only the diagonal and −ω_T contribute. None of these identities uses a degree inverse. On the threefold base the scalar is a genuine integral class, with no assumption that it is a divisor.

For d>1 the same closed lift a₀ projects to the corresponding generator on R_d. The lattice value of (1) there is represented by Σ(j mod d)σ^j a, with the same testing functional given by the difference of coefficients at 1 and 0. This functional descends through the lattice enlargement and extends to J by saturation. One can choose z for precisely this functional. Thus in this example the balanced read in (5) is even −1 integrally at every d>1. At d=1 it is zero. For example at n=25 and d=5 all five blocks have size five. The individual difference reads before the overall minus sign are −1,+1,0,…,0. The unweighted sum is zero while their weighted sum is one.

## 4. Actual prime surface, with a separate algebraic detector

We can construct a prime surface with positive q without asserting that ξ is a divisor. The very same L suffices. On C×R twist L by high pullbacks of positive lines from the two curves so that the result M is very ample. Choose two independent general divisors Γ₁,Γ₂ of M. They are smooth connected curves finite onto R. The curve

    K = Γ₁ ×_R Γ₂     in C₁×R×C₂

is smooth and connected. Indeed on Γ₁×C₂ the second system is basepoint free and its line is ample, being pulled back along a finite map to R×C₂. Smoothness follows from general choice in characteristic zero and connectedness from the ample divisor theorem. Hence K is irreducible. In addition Γ₁ has no coincident nonidentity translate under the deck shifts on R. An equality of such curves would imply equality of their mixed Chern classes. The map on a₀ would then give σ^j λ_a=λ_a in the original rational quotient for some 0<j<n. A cyclic shift of the coefficient vector (0,1,…,n−1) differs from it by a nonconstant vector, impossible modulo Q N. Thus the intersections with these translates are finite. Outside their images a point of the projected K determines its sheet from the first C coordinate and the D coordinate. The finite image of K×T in X is a prime surface Z with generic degree one.

Pairing with α removes the point twists of both divisors. Indeed on C₁×R×C₂ both C coordinates need one extra degree each to pair with Δ₀. The term containing ω_D lacks a T degree and integrates to zero. Restriction to the diagonal for the remaining mixed factors gives

    q(Z) = −∫_{C×R} c² > 0.                                          (6)

The class c is a real integral (1,1) class primitive for the product polarization, nonzero by (5). The sign follows by the primitive surface pairing, equivalently the negative norm of a primitive real (1,1) form. The same construction works on R_d using (1) for d>1: the coefficient vector repeats with least period d, which gives the same separation of distinct sheets of R_d. The compact example therefore has an actual algebraic receipt on the same X at each retained level. Equation (6) is a positive integer. It need not be a unit modulo n. The unit in (5) uses the integral scalar.

## 5. How to test a proposed orbit without starting from a split point

The forward calculation has a useful converse. On a cyclic cover of a given base start with an actual section u of J_R with Nu=0. Take g in J(B), f=S u+p*g. The cover of n-th roots w of f on R has descent by sending w over a point to w+u over the next point, using σ as evaluation on the next sheet. This is compatible with f because σf−f=n u. After n steps the translation is Nu=0. It commutes with the action of the pulled J[n]. Thus it descends to a J[n]-torsor on B. Its class can be tested against the **prescribed** θ on B itself: lift each generating loop from one sheet, continue a division point along that lift, and subtract the sum of the u values for the final deck displacement to compare to the starting point. Compare cocycles up to a single coboundary with the actual linear transport. Equality just on R can miss a character of the deck quotient. If the classes coincide, identification of the two torsors yields r on R with f=[n]r. Conversely every r supplies such u,g by §1.

On the compact flag one can also test the scalar first. If an integral loop v on an inner curve has a closed lift to the cyclic cover, its dual class is an exact integral trace. This is how the second handle in (5) is used. For moving families the duals must assemble to a class on the total carrier. The [compact-inner argument](2027-01-02-astra-src02-scalar-flag.md) handles the stated surface-over-open-curve case. A product of a single closed lift and an unrelated outer class cannot just be assumed on an arbitrary affine threefold.

## 6. Scope for DOT and the original target

For a proposed cyclic system, first compute N, then u, the integral list of separate pairings, and the actual crossing partition. If all differences give a common read, the old multiplicity obstruction still applies. If the partition consists of d cyclic blocks use (1) and (2) on the same scalar. They apply even for noncoprime d and m. A full crossing with d=1 leaves only g. These formulas give no way to invent a missing section or bypass a missing compact line.

The compact construction obtains (3) by choosing the base curve, builds the target Jacobian with the lattice of §2, and uses the particular α of §3. In particular X has an available diagonal. These choices are unavailable on a general prescribed fourfold. To apply this mechanism there one still needs a genuine orbit of sections with the right descended class or a directly detecting algebraic support, with the scalar on that orbit and all boundary returns checked. The paper does not assert universal SRC-02 or SRC-01. The finite checks concern the coefficient identities only.
