# Reduce the remaining universal GST source theorem to primitive middle degree
Base: c3f4f41a8d207b2ddeadb82f5b7a591f4a89c72d.
This specifies a source reduction, not a construction of middle sources.

Let X/C be smooth connected projective of dimension n and h the class
of an ample divisor. Let α be a primitive rational (p,p) class with
2p≤n, so h^(r+1)α=0 for r=n−2p. The nonprimitive rational Hodge
directions are obtained from primitive ones at or below the middle
degree by the rational Lefschetz decomposition and algebraic
multiplication by h. It is enough to build these primitive sources.

Set Y=X×P^r, v the hyperplane class on P^r, and polarize by h+v
(using pullbacks). Define

    β = Σ_(i=0)^r (−1)^i (h^i α) v^(r−i).

This is a rational Hodge class of codimension p+r=n−p,
equal to half of dim Y=2(n−p). Moreover β is primitive in the
MIDDLE degree of Y. Multiplication by h+v cancels consecutive
terms and leaves only α v^(r+1)+(−1)^r h^(r+1)α, both zero.
For the projection π:Y→X, canonical cohomological proper push
selects exactly the i=0 term because ∫_(P^r) v^r=1 and all
other terms have smaller P-degree. Thus π_*β=α.

Consequently β has a finite rational algebraic representative
if and only if α does. The forward implication properly pushes
an actual native cycle from Y back onto the ORIGINAL X. The
reverse implication simply multiplies a given representative
by algebraic hyperplane powers and takes the finite signed sum.
Neither direction uses an algebraic inverse to hard Lefschetz.
The original strict GST correspondence construction is then run
on X itself, not on a substitute carrier.

Combined with the arbitrary-X strict converse, the universal
GST problem for canonical data is equivalent to this source
statement: every rational primitive middle Hodge class on
every smooth projective even-dimensional complex variety has
a rational native algebraic representative. The converse
comes from applying the original GST⇒Hodge implication to
those even-dimensional varieties. This narrows the target
degree without narrowing the allowed varieties.

Lean: GSTMiddlePrimitiveTelescoping checks the abstract
cancellation. The Lefschetz, product and pushforward geometry
above is not Formal Mathlib infrastructure in this note.
