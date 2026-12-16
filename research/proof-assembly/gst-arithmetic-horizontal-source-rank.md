# Exact horizontal source rank for finitely many arithmetic cycle families

Base a7a77e72b78c7cd061e8f2da5cf95d7bfebece46.
This isolates the fixed-complexity portion of the proposed
return from reductions and checks the separate flat-marking premise.

Let f:X->S be smooth projective over an open S of the
integers of a number field, omitting the primes over ell.
Fix a relative embedding and a finite list of Hilbert
polynomials of dimension n-p. Let V be the lisse sheaf
R^(2p) f_* Q_ell(p), with its cup-product pairing where
needed. Use geometric fibers. Write A_eta for the span
of the cycle classes in the characteristic-zero geometric
generic fiber, and A_P,eta for the span of the fundamental
cycles from the chosen Hilbert schemes alone.

## 1. A fixed list never creates new classes at large primes

For each polynomial take the projective relative Hilbert
scheme. Its irreducible components are finite in number.
Those that do not dominate S have images supported at
finitely many primes. Remove these primes simultaneously.
After a finite extension and shrink, we may also arrange
that all geometric generic irreducible components of the
chosen Hilbert schemes are defined over the generic field;
take their closures separately. Any remaining point of a
Hilbert scheme lies on one of these horizontal closures.

The top-dimensional cycle of the universal flat subscheme
has a specialization-compatible ell-adic class. Along
specialization in a given horizontal component, it is
the specialization of its generic universal cycle class.
If its generic point involves an extension of the
generic field, spread its cycle over a finite-type
parameter variety over the algebraic closure of that
field. In the constant smooth proper family its
cycle class is constant and can be specialized at a
geometric closed point. Thus it lies in A_P,eta.

Conversely, the generic source rank of the finite list
is attained by finitely many actual classes over a
finite extension of the generic field. After that
extension their parameter points in the projective
Hilbert schemes extend by properness at every good
prime of the normalization of S. Their classes
remain independent by smooth proper base change.
Thus the rank of the span from the fixed list on
every geometric fiber of the resulting open equals
its characteristic-zero rank. In fact its span is
the transported generic span, after choosing the
finite marking field.

This statement requires either a fixed finite list,
or an independent boundedness theorem to place the
desired effective integral cycles in such a list.
For the elliptic-square divisor example this is
elementary: an integral effective divisor C has
0<=C^2<=(H.C)^2/H^2 by nefness and the Hodge index.
Abelian adjunction gives p_a(C)=1+C^2/2, so a bound
on H.C gives a finite list of Hilbert polynomials.
The arithmetic degree counterexample does not rely
on hiding an unbounded Hilbert polynomial at bounded
degree.

## 2. A fixed flat mark and a sharp lift criterion

Suppose alpha is a flat section in the complementary
degree, so a cycle has a nonzero ell-adic period by
pairing against alpha. The period of the universal
cycle is locally constant on each connected Hilbert
component by specialization compatibility and flatness
of alpha. The union of images of nonzero-period
components of the chosen finite list is a closed
subset of S by projectivity. For an integral
one-dimensional S such a subset either equals S
or is supported on finitely many closed points.
Consequently the following conditions are equivalent:

* There is a generic detector with one of the prescribed
  polynomials.
* There are such detectors at infinitely many good primes.
* There is such a detector at a good prime outside the
  images of all vertical Hilbert components of the list.

The third criterion concerns a prime whose exclusion test
has been made on the actual finite Hilbert list. A single
arbitrary special solution is insufficient. When a
characteristic-zero mark is the canonical rational Hodge
class, an ell-adic comparison of the period of an actual
cycle is the rational Betti period inside Q_ell. Hence
the generic detector returns to the original X.

## 3. Flat marking requires an independent arithmetic input

For a class on the geometric generic fiber, to extend
as a flat marking after a finite number-field extension
its ell-adic Galois orbit must be finite. Here is a
small useful sufficient criterion. Suppose the orbit
of its ell-adic realization consists of elements of
a fixed finite-dimensional Q-Betti subspace in V.
The orbit is then countable. It is also a compact
homogeneous Hausdorff space: a continuous orbit of
the profinite Galois group, modulo the closed
stabilizer. If it were countably infinite without
isolated points it would contradict the Baire
theorem. One isolated point makes every orbit
point isolated by homogeneity, so compactness
forces the orbit to be finite. Its stabilizer is
open, giving the finite extension.

The condition applies when the class is absolute
Hodge in the sense that all Galois transports
remain rational Hodge classes under the fixed
comparison embedding, as for Hodge classes on
abelian varieties by Deligne. Nothing about mere
Hodge type on one complex fiber proves that
condition on arbitrary smooth projective X.

Even for abelian varieties, where the marking
condition is available and the external CM
theorem supplies the Tate theorem at reductions,
a list of polynomials capturing actual detectors
at infinitely many primes is an independent
input. The fixed-model calculation in
gst-arithmetic-extra-cycle-degree.md shows
why unlimited individual-prime Tate sources
cannot simply be substituted for it.
