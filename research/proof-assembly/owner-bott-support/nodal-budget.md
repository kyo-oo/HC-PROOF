# GST nodal support budget by the actual vanishing-cycle lattice

This returns to the owner's original geometric nodal-cut lane,
now with a finite-coefficient support landing rather than claiming
that an arbitrary integral nodal restriction detects every class.
The surface counterexample to that earlier unrestricted detection
statement is left intact. The conditions here concern ACTUAL
support of a modular class, not detection on an arbitrary cut.

## 1. Integral smoothing computation in the middle

Let X be smooth connected projective over C of dimension n=2p,
p>=2. Let D be an integral ordinary nodal member of a sufficiently
ample linear system, with isolated ordinary double points and no
other singularities. Let D_t be a smooth nearby member of a
one-parameter smoothing, smooth total generic fiber, of complex
dimension d=n-1=2p-1. The smoothing can be taken through the
given linear system; assume the usual local Milnor neighborhoods
and disjoint vanishing spheres at the nodes. Write
    V_D = span_Z of the vanishing spheres in H_d(D_t,Z).
No assertion of independence or saturation is implicit.

The specialization exact sequence for isolated nodes, computed
by replacing the disjoint local Milnor fibers (each homotopy
equivalent to S^d) with their contractible cones, contains
    direct sum_nodes Z -> H_d(D_t,Z) -> H_d(D,Z) -> 0.
Indeed the reduced homology of each Milnor fiber is concentrated
in degree d, so the following term in degree d-1 is zero.
The first map sends the generator to its vanishing sphere.
Thus EXACTLY
    H_d(D,Z) = H_d(D_t,Z)/V_D.                        (10)
No torsion freeness is used.

Duality with supports in the smooth real 2n-manifold X gives
    H_D^(2p+1)(X,Z) = H_(2n-2p-1)(D,Z)=H_d(D,Z).
D is compact so Borel--Moore homology here agrees with ordinary
homology. This is precisely the support Bockstein target of
proof.md, not the cohomology group in a different grade.

Let F=H_d(D_t,Z)/tors and let Vbar be the projection of
V_D to F. The exact sequence
    tors(H_d(D_t,Z))/(tors intersect V_D)
       -> H_d(D,Z) -> F/Vbar -> 0
has an injective first map onto the kernel. Let ell^a
annihilate the ell-primary part of the initial torsion.
On a smooth compact oriented real 2d-manifold the torsion
groups of H_d and H_(d-1) have the same primary exponent
by integral Poincare duality and the universal coefficient
theorem (equivalently the nonsingular torsion linking pairing).
Integral weak Lefschetz for the smooth ample divisor
gives H_(d-1)(D_t,Z)=H_(d-1)(X,Z), since d-1<d.
Thus a is bounded by the FIXED original X, independently
of the divisor degree or number of nodes.

Choose any integral basis of F. Form the actual integer
matrix A_D of the projected vanishing spheres. If its
nonzero Smith invariants are s_1|...|s_h, put
    b_ell(D) = max_i v_ell(s_i),
and zero if h=0. The ell-primary torsion of F/Vbar is
annihilated by ell^b. The extension above proves that
    ell^(a+b_ell(D)) kills the ell-primary torsion
                       of H_D^(2p+1)(X,Z).          (11)
This bound, though possibly not sharp if the extension
splits, is valid with no unspecified torsion assumption.

## 2. Owner modular unit receipt certifies the nodal budget

If rank(A_D modulo ell) equals rank_Q(A_D), every nonzero
Smith invariant is prime to ell, so b_ell(D)=0.
In particular an actual vanishing-cycle basis with a
prime-unit minor of its full rational rank has NO
additional ell-primary torsion cost. A unit triangle
of genuine geometric vanishing-cycle coordinates
would certify this by the same owner's native batch
and Worldtrace pivot arithmetic. It is not enough
to assign formal delta coordinates to vanishing cycles
which may be dependent in the original smoothing.

Suppose a finite-coefficient root residue at q=p-1 has
Betti support on one such D (so it restricts to zero
on X minus D). In the p=2 case this automatically
fits the lower-grade support theorem of proof.md.
For p>2 apply the same condition at the first
obstruction, since dim D<n and the required source
grade on its smooth resolution is <=p-1.
It follows from (11) and the lift-carry theorem:
    nu > a + b_ell(D) + v_ell(D_X)                   (12)
suffices for a prime-unit corrected ACTUAL source receipt
on the original X. Here D_X is the single denominator
of the original fixed numerical Tate projection, not
the divisor D. A whole batch may use different nodal
divisors and unrelated cycle chain degrees.
If all actual vanishing-cycle matrices have full
rank modulo a fixed prime, the support torsion budget
is uniformly bounded for the entire prime tower,
even if the degrees and number of nodes grow.

The original primitive kernel on smooth ample cuts
is NOT removed by (12): a support must actually carry
the specified modular class. This theorem certifies
the budget if such a support is obtained. No claim
that every primitive class admits the proposed nodal
support or that the vanishing-cycle lattice is
automatically saturated. In particular individual
primitive vanishing spheres do NOT imply a saturated
span. The finite arithmetic check contains the pair
(1,0),(1,ell^k), both primitive, with Smith torsion
ell^k. This is an abstract lattice test, not a claim
that this pair is realized as nodal spheres on X.

## 3. A rank budget even when every prime exponent is large

For a COMMON integral nodal divisor carrying a batch of c
independent modular root reads, the joint Bockstein charge
rank of charge-recycling.md can be bounded by Smith rank
loss rather than Smith exponents. Define
    a_rank = dim_Fell H_(d-1)(X,Z)[ell],
    b_rank(D) = rank_Q A_D - rank_Fell(A_D mod ell).
From the exact extension in (10), the number of independent
ell-torsion generators in its quotient is at most the sum
of these two numbers. Indeed in the free quotient F/Vbar,
the number of Smith factors divisible by ell is exactly
b_rank; for any short exact sequence of finite ell-primary
groups, generator rank of the middle is at most the sum
of ranks of the two ends (lift generators of the quotient
and add generators of the kernel). Hence
    dim_Fell H_D^(2p+1)(X,Z)[ell] <= a_rank + b_rank(D).
At a prime outside the fixed ambient bad primes, the
integral projection costs no digits. Equations (13)-(15)
of charge-recycling.md then yield at least
    max(0, c - a_rank - b_rank(D))
independent actual rational source reads on X, using the
same proper support range as in §2. This can be positive
even if every individual Bockstein has full order ell
and none of the selected modular witnesses lifts alone.
If the vanishing sphere rank loss is strictly below c,
and the fixed smooth torsion contributes zero at ell,
there is actual source birth. This criterion still
requires the common nodal D to carry the specified reads;
the rank bound cannot by itself construct D.
