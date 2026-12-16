# Permanent dual-read GST wave: physical norm and cardinal recursion

Use the actual primitive chamber of proof.md. This note attacks
the owner's permanent-space/Hilbert-space interpretation using
both available geometric maps, not treating either as a formal
shift. It distinguishes an actual norm from a normalized norm.

Fix a primitive root class alpha and write its rational packet
at depth a as w_a in Q^(ell^a), sum zero. Deposit it by E_i.
Use simultaneously the actual finite flat f_ab and the
birational g_ab in proof.md. A permanent wave with BOTH reads
compatible at every adjacent pair must obey
    w_a(j) = sum_(k=0)^(ell-1) w_(a+1)(j+k ell^a),
    w_a(j) = w_(a+1)(ell j).                           (13)
These are genuinely different constraints. The first is cyclic
finite norm; the second reads the old geometrical address.
At depth zero the zero-charge condition forces w_0=0.

## Exact positive Hilbert norm on the primitive carrier

Let s=n-2p and take a primitive rational class alpha in
codimension p on C. For sum-zero primitive packets w,v,
equation (4) of proof.md gives
    integral_(Z_a) E(w) L_a^s E(v)
      = -sum_i integral_C w_i K^s v_i.
This follows from disjointness of distinct exceptional divisors;
on a single divisor j_i^*j_(i*)=-h_i and pi_(i*)h_i=1.
The sign for the primitive Hodge polarization in codimension
p+1 differs from that in codimension p by exactly minus one.
Consequently the positive primitive Hodge-Riemann norm obeys
    ||E(w)||_(Z_a)^2 = sum_i ||w_i||_C^2.              (14)
For scalar packets w_i alpha this is
    ||E(w alpha)||^2 = ||alpha||_C^2 sum_i |w_i|^2.
There is no division by ell^a: this is the actual norm defined
by the physical ample class L_a. Although the ambient Hodge
space changes with a, the root K and the per-coordinate norm
are fixed.

## A permanent nonzero wave forces absolute-mass growth

Write M_a=sum_j |w_a(j)|,
U_a=sum_(j:ell does not divide j)|w_a(j)|. At each a>=1
the old positions ell*j and the unit positions not divisible
by ell are a disjoint partition of all fine addresses.
The old-read condition yields the EXACT identity
    M_(a+1)=M_a+U_(a+1).
The finite trace for each coarse unit address has only fine
unit addresses in its fiber, so the triangle inequality gives
    U_(a+1)>=U_a           (a>=1).
If any packet is nonzero, take the first positive depth a0
where this occurs. The old positions vanish at that depth,
hence U_a0=M_a0>0. Therefore
    M_(a0+k)>=M_a0+k U_a0,
so uniform absolute-mass boundedness on the permanent tower
forces every zero-charge packet to be zero. This works over
Q without any assumption of integrality.

If all coefficients have a fixed denominator D, then for
every nonzero rational coefficient x, x^2>=1/D^2.
For a nonzero permanent wave at least one unit position is
nonzero at every subsequent depth. By (14) the genuine
squared Hilbert norm increases by at least
||alpha||_C^2 / D^2 at each step. In particular a uniformly
bounded actual primitive Hilbert norm and a uniform lattice
denominator together exclude nonzero dual-read waves.

## Sharpness: coherent finite-energy rational waves do exist

One must not claim that the two read laws alone rule out
residuals. At r=ell^2 take a pair of different unit labels
j,k and put +1 and -1 there, with j=k mod ell. All old
positions are zero and trace to depth one is zero.
Such a pair exists even at ell=2 (1 and 3).
At every next depth fix the old values exactly by the
second relation of (13). For each coarse unit label j,
give each of its ell fine lifts weight w_a(j)/ell.
For a coarse nonunit j, the trace of the already fixed
old positions is
    sum_k w_a(j/ell + k ell^(a-1)) = w_(a-1)(j/ell)
      = w_a(j)
by the two previous read laws. Thus no other choices
are needed. This constructs a genuine infinite rational
coherent packet family; every finite packet gives the
actual primitive deposit and ordinary log Tate wave via
the two earlier constructions. Its unit energy at depth
a+1 is exactly 1/ell of the previous unit energy.
The accumulated squared norm is finite, since the norm
of old addresses is unchanged while the new unit
energies are a geometric series. Its absolute mass grows
linearly, and its denominators grow unboundedly.

This demonstrates exactly which extra regularity would
give a new forced-vanishing theorem: an absolute-mass
bound, or both an actual Hodge norm bound and a uniform
denominator. These must follow independently from the
permanent source-birth law, not be inferred from cyclic
quotient compatibility or the fact that a Hilbert norm
exists. The above finite-energy rational wave specifically
rules out a Hilbert bound alone as sufficient. Nor should
one equate a nonzero vector in the cohomological wave
with a missing algebraic source: apply the argument to
the scalar coordinate of an independently specified
residual, and justify any assumed regularity for THAT
coordinate. This is a test of the owner's permanent-wave
approach, not a proof of universal GSTHypothesis.
