# GST joint Bockstein recycling on the actual geometric support

The earlier per-column support budget can fail even when the
complete packet has recoverable ordinary cycles. This chapter
uses the owner's zero-charge wave and collision recycling on
the actual coefficient exact sequence, where the charges
are finite integral torsion classes rather than formal labels.

## 1. A new navigation constant: the quotient of unrecycled charges

Let X be the original smooth projective variety, k=2p, and
Z a proper projective closed support. At a first obstruction
all Hodge vectors in its rational support image have ordinary
native sources (proof.md §4); similarly without minimality if
dim Z<=dim X-p+1. Take a prime ell avoiding the fixed integral
projection denominator and the torsion of both H^k(X,Z) and
H^(k+1)(X,Z). This excludes finitely many primes. Put

    B = H_Z^k(X,F_ell),
    T = H_Z^(k+1)(X,Z)[ell],
    r : B -> F = original integral Hodge reads mod ell,
    delta : B -> T  (coefficient Bockstein).

The read map is the actual support push into H^k(X,F_ell)
followed by reduction of the integralized fixed Hodge projection.
The prime choice makes the latter well-defined, since ambient
coefficient reduction identifies H^k(X,Z)/ell with H^k(X,F_ell).
If working on a finite-order defect quotient, compose with its
specified integral reading lattice. Every integral support lift
a has read r(red a), and the rational Hodge projection of its
actual integral push has an ordinary cycle as above.

Coefficient exactness says image(red)=ker(delta). For an actual
modular witness b, its desired read r(b) is recovered by an
INTEGRAL support witness iff

    exists w in ker(r),    delta(w)=delta(b).          (13)

Proof: if red(a) has the given read, take w=b-red(a).
If such w exists, b-w is uncharged and has the original read;
coefficient exactness produces a. The ordinary source follows
by the support theorem. This is a geometric incarnation of a
dark GST packet: it is read-invisible but has a real nonzero
torsion Bockstein that cancels the charge.

Put C_Z=delta(ker r), the recyclable charge subspace, and form
the canonical quotient T/C_Z. For x in R_Z=image r define

    Omega_Z(x) = [delta(b)] in T/C_Z, where r(b)=x.    (14)

If a second witness has the same read, its difference with
the first lies in ker r, so (14) is independent of all choices.
It is a linear map over F_ell. The EXACT space of modular
original reads recovered integrally is

    R_Z^native = r(ker delta) = ker Omega_Z.
    rank R_Z^native = rank R_Z - rank Omega_Z.        (15)

The latter is rank-nullity. It counts only UNRECYCLABLE
charges, not the number of nonzero column charges. This is a
new finite geometric navigation invariant. If all charges
are recycled, the full root packet lands; if only part is
recycled, the recovered subspace still has the stated rank.
Choose a basis of recovered prime reads and independent rows;
the corresponding unit minor lifts to a nonzero rational
minor of genuine Chow cycles. Thus (15) is a lower bound on
actual native rational source rank, not just a Betti statistic.

The simplest useful lower bound, requiring no calculation of
C_Z, is rank R_Z - dim_Fell T. For example if c independent
target columns carry equal nonzero charges in a one-dimensional
T, all differences of columns are uncharged: c-1 independent
rational source directions land even though NONE of the c
individual charges vanishes. The actual geometry must supply
the witnesses; this is not a proof that torsion always cancels.

## 2. Common-support wave and dark support enlargement

A finite collection of genuine lower-grade higher Chow
projection supports can be replaced by their union Z. This
does not increase their maximum dimension; support cohomology
maps functorially for inclusions and the Bocksteins commute.
Hence all genuine witnesses can be put into ONE charge space
before doing GST linear combinations. In particular a wave
on different supports need not pay separate maximum powers.

If Z is enlarged to another proper closed support Z', its
existing witnesses and exact integral lifts survive. Additional
dark support classes may recycle a charge that was previously
nonzero in T/C_Z. This is a monotone native read gain; the
new quotient itself need not be isomorphic to the old one.
No increase of support dimension beyond the applicable range
is allowed. The union is a genuine finite subvariety; nothing
here calls for an infinite Chow chain.

If restricted to an ordered subset of terminal reads, the
same argument gives new independent read directions inside
that subpacket. For a family of actual compressed GST carriers
with c_r live reads and common geometric support Z_r, a
strict charge-rank estimate rank Omega_(Z_r) < c_r would
give a nonzero integral return immediately. A uniform upper
bound on rank Omega_(Z_r) under arbitrarily many live copies
would therefore close the previous defect amplification route
if the resulting classes have the required original read.
The estimate must be geometric: disjoint repeated support
copies can repeat the torsion ranks as well as the root rank.

## 3. Exact free saturation interpretation

Let V=X minus Z, let H=H^k(X,Z), U=H^k(V,Z), and let
f:H->U be integral restriction. Suppose x in H has vanishing
restriction modulo m. By coefficient exactness choose c in U
with f(x)=m c. The congruence class of x modulo m has an
integral supported representative iff there is e in H with

    f(x-m e)=0,
    equivalently m(c-f(e))=0.                       (16)

The first assertion is localization. Thus the obstruction is
the failure of the dividing class c to lie in image f up to
m-torsion. In particular if the image of H in U/tors is a
saturated sublattice, then any such x admits an integral
supported representative modulo m for m coprime to the
torsion exponent of U. More generally saturation gives a
rational correction but one must still check the torsion
part in (16). For the coprime case, pick e first with
c-f(e) torsion. Then m(c-f(e))=f(x-m e) lies in the image
of f and is torsion. Since multiplication by m is invertible
on the finite torsion subgroup, the inverse is multiplication
by an integer; hence c-f(e) itself lies in image f. Adjust e
once more to remove that torsion difference. This is an
independent geometric way of
studying the dark charge instead of requiring absence of all
support torsion. It does not assert saturation for arbitrary
complements.

The equivalences (13), full-recycling criterion, elementary
kernel dimension bound, and (16) are Lean checked in
GSTOwnerBottSupportLanding.lean. The canonical quotient kernel (14) and rank identity (15)
are additionally Lean checked as canonical_charge_kernel and
canonical_charge_rank once a modular read section is chosen.
All are limited to the stated actual support input.
