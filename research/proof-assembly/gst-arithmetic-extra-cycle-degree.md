# Extra Tate directions can force unbounded effective degrees on reductions of a fixed variety

Base a7a77e72b78c7cd061e8f2da5cf95d7bfebece46.
This tests a possible source law suggested by the arithmetic
return in the saved December 8 proof-round. The target of
that return was a single fixed flat primitive marking. The
example below concerns extra reduction directions and therefore
does not refute a bounded-degree law specifically for that
fixed-marking problem. It refutes an unrestricted bounded-
degree generation assertion deduced from Tate surjectivity
alone, even with one fixed characteristic-zero model.

## 1. A fixed abelian surface and a visible extra divisor at every good prime

Take E/Q non-CM, for example y^2=x^3-x+1, with
j=-6912/23 (not integral, so not CM). Set A=E x E and
use the product principal polarization, with ample class
H=[point x E]+[E x point]. For a good rational prime p
let E_p be its smooth reduction over the algebraic closure
of F_p and set R_p=End(E_p). The canonical Rosati
involution is denoted by *. For a nonzero endomorphism a,
a*a=[deg a]; its norm is the positive integer deg a.

Via the polarization, the Neron--Severi group of the
square embeds as the symmetric endomorphisms. An
integral divisor class has matrix

    [[d1,a], [a*,d2]],  d1,d2 in Z, a in R_p.           (1)

The two diagonal classes and the Poincare class realize
the diagonal and scalar off-diagonal entries. More
generally every indicated off-diagonal a is realized
integrally by pulling the Poincare bundle along
(id,a) in the two factors, with the chosen convention.
Over Qbar the endomorphism ring of E is Z, so the
specialized characteristic-zero Neron--Severi subspace
is precisely the matrices with scalar a. A graph of
Frobenius is an actual effective divisor with nonscalar
off-diagonal entry. Frobenius has norm p, which is not
a rational square, so it cannot be a rational scalar.
In particular an extra algebraic divisor exists at
every good prime.

## 2. Exact least effective degree from the minimal non-scalar endomorphism

Define
    delta_p = min{deg a : a in R_p not in Z}.
The off-diagonal entry is integral, and the rational
scalar elements of R_p are exactly Z.
Let B_p be the least H-degree of an effective integral
curve whose algebraic class is outside the specialized
characteristic-zero span. Then

    B_p = ceil(2 sqrt(delta_p)).                       (2)

For the lower bound, any effective divisor on an abelian
variety is nef: translate it generically so as not to
contain the tested curve and use positivity of intersections;
translations preserve the Neron--Severi class. Thus the
Rosati matrix (1) is positive semidefinite.
Concretely one can diagonalize by a rational triangular
isogeny when d1>0 and use the Schur complement
d2-deg(a)/d1. The case d1=0 forces a=0 by testing
the corresponding Hermitian form. In every case
H-degree is d1+d2, and if a is nonscalar then
d1 d2 >= deg(a) >= delta_p. This proves the lower bound.

For the upper bound, choose a of minimal norm delta_p and
b=ceil(2 sqrt(delta_p)). Set d1=floor(b/2), d2=ceil(b/2).
Then d1 d2=floor(b^2/4)>=delta_p since delta_p is an
integer. The matrix (1) is positive semidefinite and
is realized by an integral nef line bundle L using
the indicated Poincare and diagonal construction.
If the determinant is positive, L is ample and
has a section by abelian Riemann--Roch and ample
cohomology vanishing (use a prime-to-characteristic
multiplication cover and Serre vanishing).

If the determinant is zero, let E_0 be the connected
abelian part of the kernel of phi_L, an elliptic
subvariety of E_p^2. Twist L by a Picard-zero line
to make its restriction to E_0 trivial. This is
possible by the surjection of dual abelian varieties.
The restriction of the twist to every translate of
E_0 is then trivial: the difference induced by
translating x is the restriction of phi_L(x), and
that restriction is zero because phi_L is symmetric
and phi_L|E_0=0. Thus L after the twist descends to
the elliptic quotient E_p^2/E_0. Explicitly its
pushforward along the quotient is a line bundle
by cohomology and base change (fiberwise H^0=1),
and evaluation of its pullback is fiberwise an
isomorphism. The descended line has positive degree,
since L has positive H-degree. It has a section,
whose pullback makes the nef class effective.

The resulting divisor in either case has H-degree
b and lies outside the scalar span. One of its
integral components lies outside that span. By the
already proved lower bound this component itself
costs degree at least b, so it exhausts the divisor
with multiplicity one. The minimum is achieved by
an integral actual curve, including in the equality
case of the Hermitian determinant.

## 3. Divergence across the good primes

For every fixed integer M, only finitely many good
primes have delta_p<=M. It is enough to consider p>M
and to omit the finitely many primes where j reduces
to 0 or 1728. A non-scalar endomorphism a of norm
<=M is then separable. Its kernel has elementary
divisors d1|d2, so one may factor out multiplication
by d1 and obtain a cyclic self-isogeny of degree
m=d2/d1<=M. The resulting endomorphism remains
non-scalar. Degree one is impossible at the
non-exceptional j values, where the only
automorphisms are signs. Hence 2<=m<=M.

For a cyclic self-isogeny its j value satisfies
Phi_m(j,j)=0 in the residue field, for the integral
modular polynomial Phi_m. At the fixed rational
j(E), the number Phi_m(j(E),j(E)) is nonzero:
over C a non-CM elliptic curve has no cyclic
self-isogeny of degree >1, since the kernel
of any nontrivial integer multiplication is
not cyclic. Each of these finitely many fixed
nonzero rational numbers has a numerator with
only finitely many prime factors. This proves
the divergence of delta_p and then of B_p.

This yields a fully specified counterexample
to inferring uniform effective degree from
pointwise Tate generation, even on reductions
of a fixed abelian surface, with fixed
polarization and Hilbert polynomial.
The missing bounded-degree arithmetic lifting
theorem must exploit the fixed generic
marking, not just the existence of algebraic
cycles on the reductions.

## 4. Exact computation on nine ordinary examples

For an ordinary E_p the endomorphism ring is an imaginary
quadratic order. If a_p^2-4p is a fundamental discriminant,
the Frobenius order already has maximal discriminant,
so it equals the geometric endomorphism ring. In an order
of discriminant Delta<0 the minimum norm of an element
outside Z is ceil(|Delta|/4): write the quadratic order
in an integral basis with imaginary part coefficient
sqrt(|Delta|)/2, and minimize the real part for
coefficient +/-1. Coefficients of larger magnitude
cannot improve the minimum.

The companion Python code counts E(F_p) exactly by
quadratic residues and only selects primes with
fundamental a_p^2-4p. It uses no probabilistic
Frobenius samples and never estimates the actual
endomorphism ring for a nonfundamental discriminant.
Representative exact outputs are:

| prime | trace | discriminant | delta_p | exact least H-degree |
|---:|---:|---:|---:|---:|
| 107 | 2 | -424 | 106 | 21 |
| 1013 | 59 | -571 | 143 | 24 |
| 10007 | -39 | -38507 | 9627 | 197 |
| 50021 | 212 | -155140 | 38785 | 394 |
| 500009 | 159 | -1974755 | 493689 | 1406 |
| 1000003 | 7 | -3999963 | 999991 | 2000 |

The uniform divergence comes from the modular-polynomial
argument, not monotonicity of the finite sample.
