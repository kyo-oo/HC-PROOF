# Actual GST sources on products of Fermat and smooth Delsarte varieties

Base 0be5b98612709cfe9fba03590ee3f9c53c0a01fb. Dot's
GST-proof-round.md pointed to the CM theorem and this geometric
route. The report states explicitly that Dot made no GitHub push.
The integration branch's prior degree-35/44/52/51/55/57/68
character targets are covered by the external theorem and the
actual transport below.

## External input

Use the rational Hodge theorem for complex abelian varieties of
CM type. J. S. Milne, On the Hodge, Tate, and standard conjectures
for abelian varieties (December 5, 2026), Theorem 2.1, records
the theorem and identifies the proof. The original OpenAI
preprint and the companion work by P. van Hoften and J.
Sempliner are external inputs, not Lean modules of this project.

- https://www.jmilne.org/math/xnotes/HTS.pdf
- https://github.com/openai/math/blob/main/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026/paper.pdf

In what follows say that a smooth projective variety has the source
property if the rational cycle map surjects onto every rational
Hodge space. Products are invoked only where separately proved.

## 1. Every product of Fermat curves has actual Hodge sources

Let C be a smooth Fermat curve of degree d>=3. Its diagonal
root-of-unity group acts on H^1(C,C). The all-nonzero triples of
residues summing to zero give the one-dimensional distinct
eigenspaces of the Fermat residue decomposition. Thus the image
of the rational group algebra in End_Q H^1(C,Q) is a commutative
semisimple Q-algebra of dimension 2g(C): after scalar extension
it has exactly one coordinate for each character appearing.
The endomorphisms are induced by actual automorphisms of C,
hence by endomorphisms of its Jacobian J, and End^0(J) acts
faithfully on H^1. This proves J has CM.

The Abel--Jacobi embedding i:C->J induces an isomorphism on
H^1, and surjects on H^0 and H^2 (pull back an ample divisor of
positive degree). For a product of Fermat curves, the product
map to the product A of Jacobians therefore surjects on all
rational cohomology, by Kunneth. Every Hodge class lifts to a
Hodge class: a surjection of polarizable pure rational Hodge
structures splits in that category. The product A is CM, so the
external theorem supplies an actual algebraic representative
upstairs. Algebraic pullback gives the desired representative
on the product of curves. Degree 1 and 2 curves are rational
and can be inserted by the projective bundle formula. A
zero-dimensional Fermat factor is just a finite set of points.

## 2. Mixed products of higher Fermat hypersurfaces

Write F_d^r for the r-dimensional degree-d Fermat hypersurface.
For r>=2, use the resolved Shioda product map from
F_d^(r-1) x F_d^1 to F_d^r. Its coordinate formula and
finite-degree check are in gst-fermat-balanced-product-return.md.
The same formula works with a curve factor: the base center is
F_d^(r-2) x F_d^0, smooth and of pure codimension two. At every
center point a coordinate in each of the two surviving blocks
is nonzero, so the displayed sections generate the two last
coordinate parameters. Their ideal is exactly the base ideal.
Blowing up this center resolves the map and gives a proper
dominant generically finite morphism of degree d.

Prove the source property for every finite mixed-degree product
of Fermat factors by induction on sum_i max(r_i-1,0).
The base case is section 1. Replace one factor of dimension
r>=2 by the resolved product map, leaving all other factors
unchanged. The pre-blowup product and the product giving the
center both have smaller induction parameter. Since the
center is smooth, the Chow and Betti blowup formulas are
compatible, via actual pullback, exceptional powers and
Gysin. Every Hodge summand on the blowup therefore has
an algebraic source. For a proper generically finite morphism
g of degree d between smooth n-folds, g_*g^*=d id, by the
projection formula. Pull back the prescribed Hodge class,
choose an actual cycle upstairs, and push forward divided by
d. This proves the source property on the ORIGINAL product.

## 3. All smooth invertible-matrix Delsarte hypersurfaces

Let X in P^(N-1) be defined by N monomials with nonzero
coefficients and integral exponent matrix A, invertible over
Q with row sums d>0. Assume X smooth and of positive dimension.
Rescale the homogeneous coordinates to make the coefficients
one: the induced endomorphism of the N-dimensional torus
with exponent matrix A is an isogeny, hence surjective
over C. Choose m>=2 divisible by d and clearing A^(-1), so
B=m A^(-1) is integral and B 1=(m/d)1. On the projective
torus, the monomial map x=y^B is a well-defined isogeny.
Its substitution in the equation for X yields sum_j y_j^m,
since A B=m I. The coordinate torus is dense in X: a
smooth positive-dimensional projective hypersurface is
irreducible, and a coordinate hyperplane can only be a
linear hypersurface case, already covered by the projective
bundle formula. Thus the restricted monomial map
F_m^(N-2) -->> X is dominant and generically finite.

To obtain a smooth source with known Hodge classes one must
control the resolution; merely invoking an arbitrary graph
resolution would add unknown centers. Multiply all Laurent
monomials by a common monomial to make homogeneous sections
of nonnegative degree. The resulting base ideal in the
smooth toric ambient projective space is monomial.
Use equivariant monomial principalization by successive
blowups of smooth invariant centers. This is the monomial
case of Bravo--Encinas--Villamayor, A Simplified Proof of
Desingularization and Applications, Theorem 2.5 and
Remark 2.6
(https://ems.press/content/serial-article-files/38124).
Connected smooth invariant centers are closures of torus
orbits, hence intersections of boundary divisors in a
smooth toric variety. Multiple smooth disjoint components may
be blown up in succession.

The initial Fermat meets every toric boundary stratum
transversely: setting some coordinates zero gives the
smaller smooth Fermat hypersurface in the remaining
coordinate space, or the empty set. Locally the boundary
equations restrict to transverse parameters. This property
persists under a blowup of an invariant stratum, since in
each chart one simply divides the boundary parameters by a
chosen pivot; the other smooth coordinates remain parameters.
In particular the strict transform of the Fermat is the
blowup along its smooth intersection with the center, with
new simple normal crossings boundary.

Here is the inductive control on ALL centers. Write
D_I=intersection_{i in I} D_i for the strata of the
current restricted boundary, allowing D_empty to mean the
whole strict transform. Suppose the center is D_J.
For I not containing J, intersection of the strict
transforms indexed by I is the blowup of D_I along
D_(I union J). For I containing J this intersection is
empty, since all J exceptional coordinates cannot
vanish. The stratum also meeting the new exceptional
divisor is a projective bundle over D_(I union J):
the lines in the normal bundle to D_J have the
coordinates in I intersection J set to zero.
The normal bundle is the sum of the restrictions of
the J boundary line bundles by transversality.
The formula follows in the local blowup charts and
glues as a projective subbundle. Empty cases and
disjoint components obey the same formulas.

Thus every new boundary stratum, and the full resolved
Fermat, is built from old ones by smooth blowup or
projective bundle. Initially all strata are smaller
Fermat hypersurfaces or finite point sets. Sections 1--2
and the Chow-compatible blowup and projective bundle
formulas now prove the source property for all strata
at every stage. They also prove it for finite products
of these strata from independently resolved factors:
blowup and projective bundle operations commute with
product by a smooth factor, and the induction checks
the product of each center with the remaining factors.
The resolved monomial map is a proper generically
finite morphism onto X, so degree-normalized graph
pushforward returns all Hodge classes to the original
Delsarte hypersurface. Taking products of the resolved
maps gives the same result on mixed Fermat and
Delsarte products.

## 4. Application to the canonical GST weight

In each weight of every variety just proved, algebraic
cycles span the rational Hodge space and its complementary
weight. Their Poincare pairing is perfect by polarizability.
Use the exact geometric construction of the branch in
universal-strict-converse.md: actual complementary
Chern-class probes and actual targets give all matrix
units as realized native correspondence words. One such
word acting as the successor of a basis, and a seed
representing its first vector, span the entire Hodge
fiber. Finite disjoint unions use the block separation
specified there. This gives the original per-weight
GST orbit law on the stated class over the genuine
Betti data, using the named external theorem.

The direct geometric kernel checks in this proof are
degree normalization on the source, control of every
blowup center, rational lifting of a Hodge class across
a cohomology surjection, and return with the actual
cycle map. This is a mathematical proof for the scoped
family. No new Lean formalization of the CM theorem or
the geometric correspondences is claimed.

## 5. A non-CM extension by elliptic and Kummer factors

There is an additional source theorem which neither assumes the
entire input is CM nor uses deformation from a special point.
It covers products of CM abelian varieties, arbitrary elliptic
curves, Kummer surfaces of products of elliptic curves, and the
Fermat/Delsarte varieties above. The transform in section 3 can
be applied while keeping all other factors fixed. To justify
this, first prove the actual source property for the products
of the abelian factors.

Group the non-CM elliptic curves into isogeny classes. Replacing
each class by powers of a representative gives an isogeny,
whose graph has degree-normalized transfer in either direction.
Let V_i be the rational H^1 of the pairwise non-isogenous
non-CM representatives. Its Hodge group is SL(V_i), as in
the residual-transfer note. The Hodge group of the H^1 of
the CM abelian product A is a torus T. Let G be the Hodge
group on their direct sum. It is connected reductive and
embeds in T x product_i SL(V_i), with surjective projections.

The derived group of G projects onto each SL(V_i). A semisimple
subalgebra of a product of simple Lie algebras with surjective
projections can only identify some simple factors diagonally:
decompose the subalgebra into simple ideals, and each simple
quotient of a projection is supplied by just one ideal.
If an ideal supplies factors i and j, the corresponding
split sl_2 actions are identified by a rational Lie algebra
automorphism, which induces an isomorphism between their
two-dimensional standard modules. Thus there is a nonzero
rational Hom(V_i,V_j) invariant under the derived group.
The connected center of G projects trivially to every
SL(V_i) since its image is central there. It follows that
this Hom is G-invariant, a weight-one rational Hodge map.
Such a map is induced by an abelian homomorphism up to
isogeny and would give an isogeny of the two elliptic
curves. This contradicts the choice of representatives.
Therefore the derived group is the full product of SL_2
factors. Surjectivity onto T now gives G=T x product_i SL(V_i).

For each i, the cohomology of E_i^k is the exterior algebra
of V_i tensor Q^k. The classical first fundamental theorem
for SL_2 says its invariant multilinear tensors are
generated by pairwise alternating contractions. Equivalently
they are spanned in even tensor degree by the products
of the alternating two-tensor in all matchings of the
tensor positions. Antisymmetrizing into the exterior
algebra (an equivariant quotient in characteristic zero)
shows that its Hodge ring is generated by degree-two
invariants. Lefschetz (1,1) makes these actual divisor
classes. For the CM factor all Hodge classes are actual
by the external theorem. Invariants of the product group
on the Kunneth tensor factor separately, so the combined
product has the source property. In this argument we
used the Hodge group, hence invariance under the Hodge
circle in each even degree is precisely rational type
(p,p). Odd invariants are absent.

For a Kummer surface of a product E x E', blow up the
sixteen two-torsion points. The quotient by the sign
involution is a proper generically finite map onto
the smooth Kummer surface. In products, the blowup
centers are a disjoint finite set times the other
factors. The compatible blowup decomposition and
degree-normalized pushforward therefore give actual
sources on products with these Kummer factors.
The proof of sections 1--3 now applies inductively
with these abelian or Kummer factors adjoined: when
an additional Fermat curve is inserted its Jacobian
simply joins the CM factor in the abelian proof.
The actual GST orbit closure in section 4 applies to
this enlarged family as well. This supplies non-CM
examples in all even dimensions and all prescribed
weights without a CM rational cover of the entire
variety.
