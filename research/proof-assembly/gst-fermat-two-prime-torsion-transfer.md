# H08: the integral torsion source is inherited at every two-prime level

This supplements the exact general distribution lattice and surface-source
assembly without changing the GST target.

Let d=p^a q^b, for distinct primes p,q and positive a,b.
Put m=p^a,n=q^b. The reduced odd presentation in Section 4 of
gst-fermat-distribution-source.md holds word for word with 2
replaced by p and 3 by q. Its pure generators A(x),B(y) and
mixed generators C(x,y) have x,y of orders m,n. The relations
are

    R_A(x) = A(q^b x)−A(q^(b−1)x)−Σ_y C(x,y),
    R_B(y) = B(p^a y)−B(p^(a−1)y)−Σ_x C(x,y).

These follow by precisely the same terminating expansions
in the two-prime components, including the zero-coordinate
relation, or by applying the general unsigned presentation
and then imposing negation plus self-opposite vanishing.

If either m=2 or n=2, the corresponding pure odd module is
zero and the other pure relation has unit mixed coefficients.
Thus ker F_d/R_d is zero.

Otherwise the inverse involutions on both unit sets are free.
Choose one representative x_i,y_j in each pair. The mixed
coordinates of Σ_i s_i R_A(x_i)+Σ_j t_j R_B(y_j) are
−s_i−t_j and −s_i+t_j for every (i,j). They prove rational
independence, and integrality forces either all integer
coefficients or all half-integer coefficients with fractional
part 1/2. The half-sum itself is integral because the pure
coefficient differences are differences of signed permutations
of all ones and the mixed coefficients are even. Consequently

    ker F_d/R_d ≅ Z/2

and its generator is represented by that half-sum.

Now take m0=p if p is odd and m0=4 if p=2; define n0 similarly.
These divide m,n when both m,n>2. Write m/m0=p^i,
n/n0=q^j, and d0=m0 n0. Let x0,y0 be full-order fractions for
m0,n0. Embed them in the larger fraction groups without change.
The expansions calculated in Section 4.2 of the companion
note give, at the general prime values,

    R_A^(d0)(x0) ↦ Σ_(ord(x)=m, p^i q^j x=x0) R_A^(d)(x),
    R_B^(d0)(y0) ↦ Σ_(ord(y)=n, q^j p^i y=y0) R_B^(d)(y).

For clarity, in the first equation the pure coefficients
expand by p^i-preimages; the mixed coefficients additionally
expand by the q^j-preimages in the other component, which
scale the first component by q^(−j). The first and second
terms of the lower pure difference therefore become exactly
A(q^b x) and A(q^(b−1)x) in the sum. The mixed term covers
every full-order y for each x in the specified fiber.
The second equation exchanges the roles and has the same
proof.

The fibers above, taken over all inverse-pair representatives
of the lower unit groups, include exactly one sign
representative of every upper pair, since the reduction
maps are surjective and neither lower unit group has a
self-opposite element. Thus the lower half-sum has
half-integer coefficient modulo Z at EVERY upper generator.
By independence it cannot be integral in the upper relation
lattice. Its class generates the upper Z/2.

**Two-prime torsion source transfer theorem.** The nonzero
integral correction in any degree p^a q^b (both prime powers
>2) is the image of the correction in the single minimal
degree d0. Therefore an algebraic Hodge tuple representing
that lower correction, via the actual finite coordinate-power
F_d→F_d0, supplies the correction in every higher degree.
Only distribution-orbit sources remain to be produced at
higher exponents; there is no new independent torsion source.

This is useful already for {p,q} equal to {2,3}, {2,5},
{2,7}, {3,5} or {3,7}. Their minimal two-prime degrees
12,20,28,15,21 have full surface-source constructions
in the branch (28 by the exact surface-catalog certificate,
the others also by earlier proofs). The general lift does
not assert that prime-five or prime-seven distribution
orbits at higher exponents are algebraic; these are
specified higher-dimensional initial sources. As before,
there is no assertion of an arbitrary-X Fermat transfer.

## Exact surface representatives and finite independent checks

The following actual surface tuples represent the unique nonzero
torsion classes at the five minimal degrees. Their centered sums
vanish for every unit, and appending their imbalance to the
distribution generator matrix changes its sole nonunit Smith
invariant 2 to 1. The same happens after the listed scalings.

| Base degree | Surface tuple | Checked upper degrees |
|---:|---|---|
| 12 | (2,3,11,8) | 24,36,72 |
| 20 | (2,3,19,16) | 40,80,100,200 |
| 28 | (3,7,27,19) | 56,112,196 |
| 15 | (2,5,14,9) | 45,75,225 |
| 21 | (2,3,20,17) | 63,147,189 |

These are independent exact checks of the transfer theorem, not
a substitute for the proof at arbitrary exponents above.
