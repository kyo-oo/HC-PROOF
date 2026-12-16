# The real GST discriminant collision: finite cyclic seam and nonproduct native readback

Base remote: 1d68d699d051e19bd38199ea6b6962953c8d6e95 (both proof-spine
and owner-wave workflows green). Target unchanged:
`GSTHodgeProofSpine.GSTHypothesis` on the genuine canonical family.

This constructs actual smooth and singular projective charts with different
cardinal source counts. The difference is not a chosen linear operator.
The construction identifies exactly which boundary classes account for
the count difference and when they can be read by already available
geometry. Coefficients are rational throughout.

## 1. A conic with a repeated physical seam

Let B be smooth connected projective, of dimension b, D a smooth
effective divisor, L=O_B(D), and s its defining section. Use the convention
that P(E) parametrizes lines in E. For m>=1 put

    Y_m = { u v = s^m w^2 } in P_B(L^m + O + O).

The u-coordinate is L^m-valued and v,w are ordinary homogeneous
coordinates. This is an actual projective conic fibration; every fiber
is one smooth conic or two distinct projective lines meeting at a point.
The equation is reduced even when the discriminant has multiplicity m.
The total space is integral: the generic conic is integral, the equation
is a Cartier divisor with pure dimension b+1, and every fiber over D
has dimension one, so no additional component of full dimension occurs.
It is generically reduced and Cohen--Macaulay. In the w=1 chart
at the intersection of the two lines the equation is uv=s^m.
Since D is smooth, Y_1 is smooth and Y_m for m>1 has precisely the
transverse A_(m-1) surface singularity along a copy of D. It is normal
by the hypersurface S2 and codimension-one regularity criteria.

There is an actual finite map

    q_m : Y_1 -> Y_m,       [u:v:w] |-> [u^m:v^m:w^m].

These homogeneous coordinates define a morphism globally: the
transition on u is raised to its m-th power and the three new
coordinates never vanish simultaneously. The map is proper with finite
fibers (the coordinate power map on each projective fiber is finite).
It is the finite quotient by mu_m acting as

    (u,v,w) |-> (zeta u,zeta^(-1) v,w).

Indeed on the dense w=1, s!=0 locus its fibers are exactly the mu_m
orbits, of cardinal m. The invariant field is the function field of
Y_m, and the finite induced map from the quotient is an isomorphism
by normality of Y_m. There is no degree assertion about a reduced
left-fiber GST operator here; we use ordinary proper push of cycles.

The mu_m action on Y_1 extends to a C* action. Every element therefore
acts as identity on its rational singular cohomology (a path in C*
gives a homotopy). For a finite quotient the rational constant-sheaf
higher direct images vanish and the invariant direct image is the
constant sheaf: the fibers are finite group orbits. Averaging is exact.
Hence q_m^* is an isomorphism on rational cohomology in every degree.
Dually q_(m*) is an isomorphism on rational homology, compatible with
mixed Hodge structures. This works also over the actual branch locus.

For a projective variety W of pure dimension d define

    Def^q(W) =
        Tate part of W_(-2k) H_(2k)(W,Q) / cl(CH_k(W)_Q),
        k=d-q.

The homology weight convention is that smooth projective H_(2k)
has weight -2k. Fundamental classes of actual k-cycles lie in this
lowest weight. For smooth W this is the usual cohomological Hodge
defect via Poincare duality. For Y_m the homology is in fact pure,
by the quotient isomorphism just proved.

Every actual cycle on Y_m rationally lifts under q_m proper push:
for each integral subvariety choose a component of its finite preimage
dominating it and divide its push by the generic degree.
Since q_(m*) is an isomorphism on homology, it matches the algebraic
subspaces exactly, and therefore

    Def^q(Y_m) ~= Def^q(Y_1)                     (1)

in ALL weights and for all m. This is a real geometric quotient
calculation, not an assumed invariance of an unknown defect.

## 2. The smooth D-fold before the quotient

Begin with P=B x P^1, with homogeneous coordinates [a:b0] on the
trivial factor. The rational map

    [a:b0] |-> [s^m a^2 : b0^2 : a b0]

into Y_m is the usual conic parametrization over s!=0. Its
indeterminacy near a=1 is the ideal (s^m,b0). Write S for the section
b0=0. Blow up the smooth codimension-two center S|D. The strict
transform of S is isomorphic to B: its induced blowup is along the
Cartier divisor D on S. In the chart containing this strict section
we have b0=s b1, and the residual indeterminacy is (s^(m-1), b1).
The other chart has principalized the ideal. Repeat, each time
blowing up the same divisor D in the current strict section S.

After m steps the ideal is principal everywhere; the resulting smooth
projective R_m has a proper birational morphism

    rho_m : R_m -> Y_m.

All centers are actual copies of D. For m=1, the map is the
isomorphism resolving the displayed conic parametrization: the chart
near the node of the singular fiber has coordinates u,v with s=uv,
as in the blowup chart b0|s. For m>1 over D the resolved fiber is the
chain of m+1 projective lines. In the chart after step i, the
parametrization is [s^(m-i):s^i b_i^2:b_i]. Thus on the dense
open of the i-th exceptional line (s=0,b_i!=0), it maps to the
node [0:0:1] for 1<=i<m. The last exceptional line maps to one
line of the conic, and the original proper fiber maps to the other.
The only contracted curves are the m-1 interior lines. The
exceptional divisor of step i, after further strict transforms, is
a P^1 bundle over D. The later blowup along its section over D is
along a Cartier divisor inside that exceptional divisor, so this
strict transform stays isomorphic to the original bundle. After
the next blowup, this strict transform is disjoint from the strict
section S, so no further modification of it occurs.

The blowup and projective-bundle formulas apply both to ordinary
rational Chow groups and rational cohomology, using the same actual
maps. In codimension q they give

    Def^q(R_m) ~= Def^q(B) + Def^(q-1)(B)
                   + (Def^(q-1)(D))^m.           (2)

Here and below + denotes direct sum of vector spaces, and a power
denotes a direct sum of the indicated number of copies.

For clarity the exceptional deposit and read maps are explicit.
Write f_i:R_i->R_(i-1) for the i-th blowup, e_i:E_i->R_i and
p_i:E_i->D for its exceptional divisor and bundle. Define on the
final chart (and identically in Chow and cohomology)

    T_i = (pullback through later blowups) e_(i*) p_i^*
    U_i = -p_(i*) e_i^* (pushforward through later blowups).

The normal line of E_i has fiber degree -1. The self-intersection
formula gives U_i T_i=id. A later read of an earlier deposit
is zero because it is a pullback from the base of that blowup
and integration of the relative degree-zero class is zero.
An earlier read of a later deposit is zero because the later
exceptional fiber pushes to lower dimension. Thus

    U_i T_j = delta_ij id.                         (3)

This is genuine independent geometric cardinal readback, valid
on arbitrary Hodge classes AND actual cycles. Combining it with
Section 1 gives the different complete counts

    Def^q(Y_m) ~= Def^q(B)+Def^(q-1)(B)+Def^(q-1)(D),
    Def^q(R_m) ~= Def^q(Y_m)+(Def^(q-1)(D))^(m-1).

## 3. Exact geometric kernel of the comparison

The map rho_(m*) is onto rational homology. One way to check it
without a purity assertion about a general resolution: lift the
finite map q_m:Y_1->Y_m rationally to R_m over the dense isomorphism
locus of rho_m, resolve its graph to a smooth projective Z, and
write g:Z->Y_1 and h:Z->R_m for the actual morphisms. Then
g is proper birational between smooth varieties of equal dimension,
so g_* is onto on homology by Poincare duality and the degree
formula. Since rho_(m*) h_* = q_(m*) g_*, it is onto. All groups
here are pure, and semisimplicity of pure polarizable Hodge
structures gives surjectivity on the rational Tate parts.
Proper push preserves the native class image, so the induced map
on the defect quotients is onto.

Let A_i(a) be the Gysin push of the pullback of a from D to the
STRICT exceptional divisor of step i on R_m. For i<m,

    A_i(a) = T_i(a) - T_(i+1)(a).                  (4)

Proof: immediately after step i+1, pushing the strict transform
back to R_i gives the old deposit. The blowup decomposition
therefore makes its difference from the pullback of the old
deposit a new exceptional term. Its read under U_(i+1) is
-a: the new exceptional divisor meets the strict old one
transversely along a single section over D, and the read has
the sign -. The read of the old pullback is zero. This proves
(4) by the direct blowup splitting. Subsequent blowups do not
meet this strict divisor, so it remains true after their pullbacks.
The argument uses the actual intersection and normal-bundle
formulas and works in both Chow and cohomology.

For i<m the strict exceptional divisor maps through D, collapsing
its P^1 fiber. Its entire deposited a has rho_(m*) A_i(a)=0,
since the relative push of the pulled-back class is zero.
The cohomological deposits A_i induce an injection of
m-1 copies of Def^(q-1)(D) into Def^q(R_m): (3),(4) give the
successive difference columns of a path, with diagonal pivot 1
and the final row -1. If a combination has an actual representative,
read the first row then successive rows to show each coefficient
class on D has an actual representative. This proves injectivity
on the defect quotient, not merely independence in Betti cohomology.

By (1),(2) and surjectivity the dimensions exhaust the kernel.
Consequently there is the exact sequence

    0 -> (Def^(q-1)(D))^(m-1)
      -- (T_i - T_(i+1))_i --> Def^q(R_m)
      -- rho_(m*) --> Def^q(Y_m) -> 0.            (5)

The first map is an actual cycle-compatible geometric interface.
The singular-body count difference is precisely its rank. It
cannot be dropped as an invisible boundary error merely because the
local A-type singularities have only algebraic P^1 fibers. Their
bases D may carry the original target direction.

## 4. For every original X: a genuinely twisted auxiliary chart

Take any smooth connected projective X, any nontrivial very ample
line bundle A, B=P_X(O+A), and D the section of the O summand.
D is isomorphic to the original X; its normal is A (in the lines
convention). All returns (3),(4) land on the original X. The
conic is built on this projective bundle, not on a chosen
coordinate vector space. The ruled geometry includes the normal
twist A, even though its additive projective-bundle decomposition
has the familiar two tags.

Write d_X(t)=sum_p dim Def^p(X) t^p. The exact formulas become

    d_(R_m)(t) = ((1+t)^2 + m t) d_X(t),
    d_(Y_m)(t) = ((1+t)^2 +   t) d_X(t),
    d_ker(t)   = (m-1) t d_X(t).                  (6)

In particular, one can produce genuine unequal cardinal counts
with unbounded multiplicity on EVERY X. The obstruction is ALSO
geometric and exact: it is the repeated discriminant's seam,
with an actual independent source read on X. For a prescribed
nonzero x in Hdg^p(X), the native class of any nonzero signed
combination of the m-1 seam deposits returns x after one
triangular read and rational normalization. This is a concrete
instance of the owner's N-hole signed cardinal birth, and makes
the precise geometric repair obligation measurable.

## 5. An actual moving two-section experiment: controllable seam contraction

Still use B=P_X(O+A). Choose sigma in H^0(X,A) with smooth
zero divisor F, by very ampleness and Bertini. For tau in A^1,
let D_tau be the graph of tau sigma (the section of the line
generated by (1,tau sigma)). Its line bundle as a divisor in B
is isomorphic to L=O_B(D); the fiberwise shear of O+A sends D
to D_tau. For tau!=0, D and D_tau are smooth and intersect
transversely exactly over F. At zero they coincide.

Form the projective family

    Z_tau = {u v = s_D s_(D_tau) w^2}
          in P_B(L^2+O+O)

using the translated defining sections. Its local equation is
a relative effective Cartier equation, with each fiber pure
dimension b+1, hence it is flat (the ambient is flat and
fiberwise the equation is a nonzerodivisor). Resolve each by the
same two ordered blowups: first D in the section S of B x P^1,
then D_tau in its strict transform. The two relative centers
are smooth over the parameter and the strict S remains B
over the parameter. This is a smooth projective family of
resolutions. Each resolution has the same actual two exceptional
deposits from X and identical defect polynomial

    ((1+t)^2 + 2t) d_X(t).

For tau!=0 the local equation along the intersection of
the discriminant components is uv=x_1 x_2. The resolution
is small there: its fiber over the node is the single interior
P^1, over the smooth F. The contracted locus is a P^1 bundle
over F. Explicitly it is the strict transform of the restriction
of the first exceptional bundle to F: the second center there
is a section over F, Cartier in that restricted bundle, whose
strict transform remains the same P^1 bundle. The local chart
[s_(D_tau):s_D b_1^2:b_1] shows that its dense open maps to
the node, and the other two fiber components map to the two
lines. Away from F the resolution is an isomorphism.

Here is the native repair in the case where all Tate homology
of F in the needed degrees is algebraic. This includes the
least possible original failure dimension under dimension
induction; it does not assume algebraicity on X. Put E for
the contracted P^1 bundle, S for the singular locus F, R
for the smooth resolution and Z for Z_tau. Proper modification
and the two localization sequences yield the exact sequence

    H_k(E) -> H_k(R) + H_k(S) -> H_k(Z) -> H_(k-1)(E).

For example R/E and Z/S are the same topological quotient;
the sequence follows by comparing the relative homology
sequences, or by proper cohomological descent of the
modification square. The arrows respect the homology MHS.
For k even, the lowest weight -k of H_k(Z) is a quotient
of H_k(R)+H_k(S): H_(k-1)(E) has weight -(k-1).
Strictness and semisimplicity lift rational Tate classes
to rational Tate classes of these pure groups. The S
summand is algebraic by the stated F input, so contributes no
defect. Every cycle in Z lifts under proper push from R,
rationally: intersect a dominating component of its inverse
image with general ample hyperplanes down to a generically
finite multisection. Thus if a Tate class of R pushes to an
algebraic class on Z, subtract an actual lift; its remaining
kernel lies in the image of H_k(E). Semisimplicity lifts it
to a Tate class of E, which is algebraic by the P^1-bundle
formula and the same F input. This proves

    Def^q(R) ~= Def^q(Z_tau)       (tau!=0).       (7)

The key is that the seam over F is a genuine lower-dimensional
source correction, rather than a hypothetical small rank.
At tau=0, the repeated discriminant instead has seam over
all X. Formula (5) with m=2 gives its exact defect kernel.

Combining (6),(7) gives the decisive common-resolution comparison:

    dim Def^q(Z_tau) - dim Def^q(Z_0) = dim Def^(q-1)(X)
                  (tau!=0, with the F input).    (8)

This is an actual family of geometric count comparisons on
arbitrary X, with the smooth resolutions in a single family,
and its only seam change from F to X. Under the lower-dimension
premise, invariance of this singular-body defect in the specified
weight across the collision is equivalent to original source
completeness in the preceding weight. We have NOT established
that invariance. Ordinary Betti ranks also change because the
contracted base changes, so flatness alone cannot be used to
claim it.

For q=3 and original codimension p=2, the necessary
F groups have codimensions q-2 and q-3 on F, hence are divisors
or degree-zero classes, provided we only need the kernel
correction in the corresponding homological degree. More
explicitly: codim q=3 on R, whose dimension is b+1,
gives homology k=2(b-2); E has dimension b-1, S b-2, so the
required Tate classes on E have codim 1 and on S codim 0.
Thus the seam correction here is unconditional by the divisor
theorem and fundamental classes, even in higher original dimensions.
For higher q the appropriate lower-weight F source inputs are
as indicated in the proof. This validates the nonproduct
two-section comparison in the original hard codimension-two
lane without assuming the source being tested.

## 6. Exact scope

All the construction, rank decompositions, native readbacks,
and quotient maps are geometric derivations. The finite path
and defect-count arithmetic are checked separately. The
read-specific seam law is kernel checked in
GSTOwnerExoticObservableSeam and GSTOwnerExoticObservableGraph.
The scheme geometry above has not been formalized as a
Mathlib conic-fibration theorem. No general flatness-to-defect
invariance or unsupported claim of source existence has been
substituted for the original GST target.

The new route's attainable next attack is the single collision
in (8): supply an actual native wave in the contracted interior
line bundle whose target-specific receipt survives, or find a
geometric proof of the stated defect invariance. The computation
(5) gives a precise check on any such alleged repair.

## 7. Fresh-prime determinant receipt of the actual contracted chain

This is an independent numerical test of the *native* seam, not a
claim that its required determinant equality holds. In the arbitrary-X
construction suppose dim X=2p and use middle codimension p+1 on R_m.
Let P be the rational primitive Hodge subspace of X, A its intersection
with the actual cycle-class span, h=dim P, a=dim A. Use the signed
primitive pairing Q on P, so Q is positive definite by Hodge--Riemann,
and its restriction to A is also positive definite. Neither an algebraic
primitive projector nor the standard conjectures is needed.

In the resolution the deposits T_i have intersection pairing equal
to minus the ordinary X pairing on the diagonal and zero off it,
by the normal degree -1 for i=j and the pull-push identity for i!=j.
Multiplying the middle pairing on R_m by (-1)^(p+1) gives
delta_ij Q on the P deposits. This is a signed middle pairing on
the selected sector, not an assertion of primitivity on R_m.
For the contracted edge deposits A_i=T_i-T_(i+1), this gives

    signed Q_seam = C_(m-1) tensor Q,

where C_r is the path Cartan matrix, diagonal 2 and adjacent entries
-1. Its determinant is r+1: expansion at the last row gives the
recurrence d_r=2d_(r-1)-d_(r-2), with d_0=1, d_1=2.
The independent native reads (3),(4) prove that the intersection of
the path-deposited P with the actual algebraic span is exactly the
path-deposited A, so its signed pairing is C_(m-1) tensor (Q|A).

There is an integral convention avoiding arbitrary rational basis
rescaling: use the saturations of P and A in the torsion-free integral
middle cohomology. The blowup and projective bundle formulas here
hold integrally, with integral deposit/read maps; the path's
prefix inverse is integral and its image is the integral zero-sum
lattice. Therefore using the indicated integral bases on P and A
and the induced path bases gives determinant integers, independent
of unimodular basis changes. Use determinant 1 for rank zero.
Set D_P=det(Q|P) and D_A=det(Q|A) in these bases.

Then the determinant ratio for the actual seam is

    det(Q_seam,P)/det(Q_seam,A)
      = m^(h-a) (D_P/D_A)^(m-1).                  (9)

In particular choose any prime ell coprime to the two nonzero
integers D_P,D_A, and set m=ell in the actual conic construction.
The valuation of this ratio is exactly h-a, the primitive
original source deficit. Equality of the two seam determinant
valuations at ONE such fresh prime is therefore equivalent to
primitive original source completion. There is no need to estimate
the global auxiliary Hodge rank or to know the full seam
dimensional width. The point is that the high-multiplicity
geometric seam records the exact missing primitive rank as a
fresh-prime valuation.

This is distinct from a generic Gram determinant of a formal
Hodge basis: the two restricted forms are on the actual signed
geometric seam and its actual native algebraic intersection.
The fresh-prime requirement itself can be eliminated by two small
conic charts. Let ratio_m denote the positive determinant ratio in
(9). At the prime 2,

    2 v_2(ratio_2) - v_2(ratio_3) = 2(h-a).

The unknown original ratio D_P/D_A cancels exactly. This computes
the same source deficit by the actual m=2 and m=3 seams without
choosing any fresh prime. It is a genuine two-body arithmetic
comparison, rather than an assumed equality of source lattices.

Wolfram confirms det(C_r)=r+1 for r=1..12; independent Python
checks the finite tensor determinant and valuation identities.
The recurrence and Kronecker determinant formula prove them
at all r. No equality of the native and Hodge determinant
valuations was assumed.
