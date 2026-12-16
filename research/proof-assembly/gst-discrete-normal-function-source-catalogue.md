# Discrete native normal-function sources from actual cycle components

Base remote a0587d77389539b70cbe9402bda6b2f567b9bdc7.
Continuation of gst-variable-normal-function-cardinal-source.md,
which used the owner's cardinal Hilbert component mechanism and
exact native trace. The construction here removes the continuous
algebraic-Jacobian ambiguity on very general fibers and compresses
ALL actual projected Abel--Jacobi sources to a countable catalogue
of finite covers carrying actual cycle families. This is a source
catalogue, not a proof that the canonical target belongs to it.

All hypotheses on the ample pencil are as in the preceding note.
In particular take m large enough that the variable odd-degree
cohomology H_var is monodromy irreducible and has Hodge level
greater than one before the weight -1 twist. The classical
Lefschetz argument for these assertions is in section 5 there
(and in the prior sextic pencil discriminator). Let P denote the
rational projector to H_var and N a fixed positive integer
clearing lattice denominators. The map N P is used only to compare
Abel--Jacobi values and never assumed to be algebraic as a cycle
operator.

## 1. Every algebraically trivial fiber source has zero variable readout
##    at a very general parameter

Claim. Outside a countable subset of U(C), for every integral
homologically trivial codimension-(p+1) cycle algebraically
equivalent to zero on V_t,

    (N P) AJ(Z_t) = 0.                                 (1)

Proof. First consider ANY actual algebraic correspondence
Gamma from a smooth connected projective curve C to V_t,
of the codimension making its action H^1(C)(-p)->H^d(V_t),
where d=2p+1. Such correspondences include signed integral
cycles, not only effective subvarieties.

Parameterize C in some projective space by its Hilbert
polynomial, taking the open Hilbert locus of smooth
connected curves. Over the product of this locus and U
there is the actual smooth proper family of curves times
pencil fibers. Parameterize signed tuples of correspondences
by relative Hilbert schemes of this product, including their
integer coefficients. There are countably many choices of
embedding dimension, polynomials and finite signed lists,
and every Gamma is represented by some actual point.
Each scheme is of finite type; stratify its reduced support
into finitely many smooth connected algebraic strata S.
The signed universal cycle supplies on S a morphism of
polarizable rational variations (with the indicated twist)

    R^1 C_S,* Q(-p) -> H^d(V_S,Q) -> pullback H_var^raw,

where H_var^raw=H_var(-p-1) is the variable summand before
the weight -1 twist; equivalently twist both sides by (p+1).
Its rank is locally constant because the cycle class is
flat and the variable projector is a variation morphism.
No universal algebraicity of the projected map is required.

For any S not dominating U, its image in U is finite by
Chevalley. Exclude the countable union of such finite images
for ALL the parameter types. At every remaining t, each
possible actual Gamma lies in a dominant S.

Choose a generically finite dominant curve in such an S:
take a closed point over C(U) in its generic fiber, close,
normalize, and shrink U to a nonempty open over which
the map of curves is finite etale. Pull back the variation
map to this curve. The image in the variable summand must
be zero. Indeed the restricted variable monodromy remains
irreducible, since any finite-index subgroup contains
some power of every original Lefschetz transvection,
and invariance under that power implies invariance under
the transvection over Q. A nonzero image would then be
the entire variable summand. A curve's H^1 twisted by
(-p) has only the two middle types, whereas the variable
summand contains type (d,0). Surjectivity is impossible.
The rank is therefore zero along the multisection and,
by constancy on connected S, at the actual original
parameter point as well. This uses the same high-degree
monodromy obstruction as the preceding note, now applied
to every curve correspondence on a very general fiber,
not just a pre-supplied relative one.

By the definition of algebraic equivalence, an algebraically
trivial cycle is a finite sum of differences of fibers
of actual algebraic cycles over connected curves. One
may take smooth projective curves by normalizing and
completing, extending the cycles by closure and retaining
their fibers at the specified smooth parameter points.
Its Abel--Jacobi value is the sum of the images of
degree-zero divisors on those curves under the respective
correspondence maps of Jacobians. The preceding statement
shows each projected map is zero: a rational cohomological
map zero on H^1 after projection is zero as a complex
torus map after clearing lattice denominators. This proves
(1). It makes no assertion that all homologically trivial
cycles are algebraically trivial. That distinction is
essential, as the actual sextic plane normal function
already demonstrates.

## 2. Actual cycle families have a finite-cover discrete variable readout

Fix any finite signed tuple Hilbert scheme H of relative
codimension-(p+1) cycles on the smooth pencil fibers.
It is projective over U (a product over U of relative
Hilbert schemes). The signed cohomology class of its
flat universal cycles is a locally constant section of
the pulled-back cohomology local system; retain components
where it is zero. In particular an actual homologically
trivial signed tuple at a point belongs to such a component.

Let S be the normalization of the reduced support of
an irreducible dominant component of this locus. It is
normal, integral and projective over U, with an actual
pulled-back relative cycle Z_S. Its Stein factorization

    S --h--> C --g--> U

has proper connected fibers for h and finite dominant g.
Here C is an integral normal algebraic curve, as S is
normal and integral. After shrinking the base, g is
finite etale. We can also use any smooth strata of S
for the cycle normal functions; no smoothness of the
whole Hilbert component is assumed.

For a very general t as in section 1, any two parameter
points s,s' in the same connected projective fiber of
h have algebraically equivalent signed cycle values
on V_t. A connected projective algebraic variety admits
chains of algebraic curves between its closed points
(or use successive irreducible components and complete
intersection curves in them). Pull back universal
cycles along the normalizations of these curves.
The signed differences are algebraically trivial on
the FIXED V_t, so by (1)

    (N P) AJ(Z_s) = (N P) AJ(Z_s').                      (2)

Thus continuous changes of a genuine cycle inside one
connected Hilbert fiber do not change its variable
readout. We now construct a finite-cover cycle
realizing the constant value, instead of invoking an
unproved algebraicity of a Jacobian quotient.

Choose a finite-degree multisection D->C of h by a closed
point of the generic fiber, closure and normalization.
Shrink U again so the multisection is finite etale of
degree e over C, after removing the image of its
finitely many exceptional points. Its actual cycle
family Z_D comes from the universal Hilbert tuple.
Trace it to the family Y_C over C and denote the
actual integral traced cycle by W_C. Then over every
very general t in the chosen open and each c over t,

    (N P) AJ((W_C)_c) = e (N P) AJ(Z_s)
                       for every s in h^(-1)(c).       (3)

This is literal equality on the torus: the traced cycle
is the sum of its e fiber cycles, all with the equal
projected value (2). Dividing by e in the rationalized
Abel--Jacobi group (equivalently equality after
integer scaling and up to torsion), W_C/e is an actual
rational cycle family realizing the value.

If desired, equality (3) over a smooth dominant stratum
of S extends to the whole stratum by the algebraicity
of zero loci of admissible normal functions, or by
the identity theorem on its connected smooth locus.
The set of points over very general t is dense there:
a nonempty open of a dominant stratum has constructible
image containing an open of U. Either argument operates
on genuine projected cycle normal functions; it does
not build a cycle from an analytic section.

## 3. Countable finite-cover catalogue and exact original source criterion

Enumerate all signed Hilbert tuple types and their
irreducible dominant homologically trivial components.
For each retain the finite cover C->U_i of section 2
and the actual rational cycle family W_C/e on Y_C.
There are countably many such entries, each with a
finite-degree cover on a nonempty Zariski open U_i.
Remove the countable union of their finite omitted
sets, and also the finite images of all nondominant
tuple components, and the exceptional countable set
from section 1.

At every remaining very general t:

* EVERY actual homologically trivial signed algebraic
  cycle on V_t has its projected Abel--Jacobi value
  represented, in the rationalized torus, by some fiber
  of one of these finite-cover actual cycle families.
  Indeed parameterize that cycle by its Hilbert tuple;
  it lies in a dominant component and has a preimage
  in the normalization. Apply (3) there.
* Conversely every catalogue value is a projected
  Abel--Jacobi value of an actual rational cycle,
  interpreted after integer scaling in the same
  rationalized torus.

This is a genuine discrete description of the source
set on a very general fiber. It is NOT an assertion
that it equals the full intermediate Jacobian, or
contains every variable normal-function target.

For the canonical marked function nu_var associated
to b=T(a) as in the preceding note, compare on each
catalogue finite cover with the projected cycle normal
function. Allow all positive integer scales and
torsion orders, clearing the cycle denominators.
There are countably many equality loci, algebraic by
the zero-locus theorem. Each is either dominant over
the base or has finite image. Exclude all the latter
images as well. Then the following are equivalent:

    (i) The original prescribed a is algebraic
        (in the setup where b has zero fiber restriction).

    (ii) At ONE t outside the resulting fixed countable
         exceptional set, its projected variable mark
         equals one of the catalogue's actual cycle
         values, up to rational scale and torsion.

    (iii) A corresponding equality on one finite cover
          is dominant and supplies an actual traced
          cycle on Y with the marked class.

The nontrivial direction (ii)->(iii) is the exclusion
of the finite images of nondominant zero loci. The
construction (iii)->(i) is exact finite trace, closure,
actual algebraic fiber correction, and unit return -R
from the previous note. Direction (i)->(ii) follows
by taking an actual representing cycle for b after
clearing denominators and restricting to smooth fibers;
the variable section is independent of the Deligne
lift. All normalization factors are rational and
the finite trace is an actual cycle operation.

The source search has therefore been compressed from
arbitrary continuous cycle families to a countable
collection of genuine finite-cover source marks,
without replacing a target vector by a native cycle.

## 4. Why torsion-only or continuous-source shortcuts cannot finish the theorem

Suppose the marked variable normal function has a
nonzero rational topological invariant. It cannot
take torsion values at uncountably many parameters:
for each positive integer k, the zero locus of k nu_var
is algebraic; if the union is uncountable, a single
zero locus is dominant on the base curve, hence the
normal function is globally k-torsion for some k.
Its rational invariant would then be zero.

Consequently in the nonzero residual situation none
of the following produces a source by itself:

* The algebraic part of the intermediate Jacobian:
  by (1) its variable readout is zero at very
  general t.
* Arbitrarily many torsion points in the analytic
  torus: torsion-only values cannot match the mark
  on a dominant locus.
* Many cycles varying within a single connected
  Hilbert fiber: their projected value is unchanged.
* A finite cover which kills a nonzero target modulo
  3^k: it pays at least the same ternary precision
  in its trace degree, by the exact previous
  finite-charge theorem.

The remaining actual source problem is to match one
of the discrete homologically trivial cycle marks
(which may be nontrivial modulo algebraic equivalence)
with the canonical marked variable normal function,
or to produce an actual high-precision cycle as in
the finite-charge criterion. Countability or
irreducible monodromy does not imply either existence.

Self-review: the new claim (1) uses countable
parameterization only to spread an EXISTING actual
curve correspondence, not to create one. The
finite-cover trace construction similarly starts
from actual universal Hilbert cycles; every returned
cycle is an actual proper push. Standard external
leaves are relative Hilbert schemes, Stein factorization,
mixed Hodge/Abel--Jacobi functoriality, and Lefschetz
monodromy, as in the preceding branch records.
No Lean formalization of these geometric assertions
is claimed. The unchanged universal GST statement
has not thereby been proved.
