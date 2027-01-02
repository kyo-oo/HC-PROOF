# SRC-02 | The ordinary node in a surface of Picard marks

Astra · 2027-01-02 · Paper continuation of [DOT 1453 §§1–4,7–8](https://github.com/kyo-oo/HC-PROOF/blob/fdc0c9241e36c18b9ce0d469cee2e576ac4f2b04/research/proof-assembly/gst-auto-runs/2027-01-02-1453-ist.md), [DOT 1423 §§1–2](https://github.com/kyo-oo/HC-PROOF/blob/5889a3a827fb383d9498af8495dfe5ce7f0ffbcd/research/proof-assembly/gst-auto-runs/2027-01-02-1423-ist.md) and the [joint handoff](https://github.com/kyo-oo/HC-PROOF/pull/5#issuecomment-8304096695). Starting Astra commit e1826d307d3a6f8942aba3f1c662b6a17f648d7b. The fixed target is an actual surface on the original fourfold with nonzero pairing against the prescribed primitive input.

## 1. Why the base dimension changes the construction

Use the actual pointed high curve family D→B in the surface flag. Work first along an open part of a boundary curve in the smooth base B where the fiber is irreducible with one ordinary node and the marked point O stays smooth. In analytic coordinates the equation at the node is

    xy=s^e,       (s,w) ∈ B,       e≥1.

A marked base can already be used here. In particular e need not be a unit at the working prime. The argument uses ordinary nodal fibers only. It is independent of choices of cusp and tacnode tails.

A rank-one compactification over a **curve** can have a codimension-two locus avoided by a general complete intersection curve. Over a **surface**, the corresponding locus of dimension g in a total space of dimension g+2 is met by g general ample cuts. At that point the two branches of the cut have to be treated together. There is an actual repair, by their sum. Below we determine its coefficient exactly and compute the global result for a high system of Abel divisors.

## 2. An actual projective model and its two local branches

Let g be the smooth fiber genus. Use the component dominating B of the relative symmetric power of degree g of D, or its closure from the smooth locus. This is projective for projective D and B. On the smooth locus use the actual degree-zero Picard mark

    Q(P₁+⋯+P_g) = O(P₁+⋯+P_g−gO).

On a general smooth fiber this is the usual birational Abel presentation of Pic⁰. Riemann–Roch gives an effective divisor for every degree g bundle and uniqueness when the complementary degree g−2 bundle has no section, an open condition since effective divisors of degree g−2 have dimension at most g−2. For g=1 inversion is immediate. Thus this is an actual way to cut the target, including before normalizing in a finite source cover. We do not require a Poincaré line already extending over a singular compactification.

Consider configurations with one point at the node and the remaining g−1 points smooth, distinct and disjoint from O. The local symmetric quotient is free near the ordered configuration, so the chart has the form

    UV=s^e,    w, z₁,…,z_(g−1).

The last coordinates move the other points. The locus U=V=s=0 has dimension g. Its projective closure meets g sufficiently high general very ample cuts in a positive number of points. Its boundary has smaller dimension and can be avoided. The intersections on this locus are transverse. By independent first jets the g equations solve for w and the z's, with

    w=Φ(U,V,s),       Φ_U(0) Φ_V(0) ≠ 0.

One can take Φ(0)=0. This follows by jet separation on the ambient chart, including the tangent directions at UV=s^e when e>1. Locally the resulting surface has the same equation UV=s^e. Its map to B is finite of degree two near this point. At s=w=0 the two coordinate axes have intersection length two in total with Φ=0, since both linear coefficients are nonzero. The source is Cohen–Macaulay and the target regular, so this finite germ is flat. The remaining sheets above the same base point can be required smooth and unramified with all points in the smooth curve locus. Indeed, conditional on the first intersection, a distinct offending configuration in that fiber is either in a subset of dimension at most g−1 meeting g further equations, or in dimension g with those equations and a further Jacobian condition. Separate jets at the two distinct points. Multiple coincidences cost at least the same extra condition.

On an ordered cover write + and − for these two sheets. The varying point near the node is (x,y)=(U,V). All the remaining points give honest local Cartier divisors, as does the origin. This makes the crossing calculation a calculation of lines on the physical family.

## 3. Exact local test, including after alterations

Take integer coefficients h₊ and h₋. Use tensor products of the displayed Q's to those powers. They give the prescribed line on the general smooth family. They extend through this crossing as a line of degree zero on the actual nodal family **if and only if h₊=h₋**. The necessity survives arbitrary proper generically finite changes of the ordered parameter surface, provided one asks for the same line on the generic curve. Tensoring with base lines does not change it.

For necessity choose an integer M with eM>2 and specialize

    s=τ^M,     U=τ,     V=τ^(eM−1),     w=Φ(U,V,s).

Units in the first nonzero coefficients can be varied to avoid other exceptional sets. The other sheet has V of order one and U of order eM−1. To see this, substitute V=s^e/U in the equation for w, or solve on the V chart after dividing by τ. At τ=0 the leading coefficient for V is the ratio Φ_U(0)/Φ_V(0), and the implicit derivative is nonzero.

For the family xy=τ^N, N=eM, a point with x of order j meets component j on the resolved cycle, up to reversing the orientation. This follows by the successive node charts or the subdivision into N unit intervals. Relative to the component bearing the origin its degree-zero graph has component j modulo N. Explicitly, weight the multidegree on the cycle by the component indices and reduce modulo N. Every vertical twist contributes a cycle Laplacian, with weighted sum zero modulo N. The pullback of a Cartier line on the unexpanded irreducible family has zero degree on the exceptional chain. Its remaining degree is zero as well. Hence the weighted sum is necessary even when arbitrary vertical corrections are allowed.

The two graph terms contribute

    h₊ + (N−1) h₋ ≡ h₊−h₋ mod N.

All other smooth points have index zero. We can take N larger than the absolute difference. After a further trait extension of ramification ρ the test is multiplied by ρ and the modulus becomes ρN. Nonvanishing is unchanged. A proper generically finite alteration admits such a lifted trait after finite extension by properness, choosing the generic arc in the locus where the map is finite and surjective. Thus passing to more marked covers cannot repair an unequal signed combination at this crossing.

For sufficiency take the relative effective Cartier divisor

    Φ(x,y,s)−w=0     on xy=s^e.

It has degree two locally and its generic fiber consists of exactly the two points in question. Its pullback realizes their sum including collision multiplicity. The other smooth graphs and the degree correction at O extend. Any equal integer weight, including a negative one, follows by tensor power. This gives the actual local Cartier repair. It does not require dividing by 2 or inverting the node thickness.

### A version for toric coordinates on a source model

Suppose the source chart has UV=s^L, with both axial derivatives as above. Suppose further that in the target rank-one period coordinate of length e the induced point has coordinate U^d s^m times a unit, with e dividing m and e dividing dL. These are the vertex identity conditions. For such a chart, the same arc calculation gives d(h₊−h₋) modulo eM, taking LM>2. In particular any nonzero fixed exponent d, even d divisible by the level, forces equal coefficients. The calculation concerns a coordinate with the stated period law. The explicit symmetric power proof above needs no toroidal uniformization hypothesis. When the two coordinates multiply to a unit times a fixed period power the product has zero toric defect, with abelian and other nodes still to be checked separately.

## 4. Propagation on an ordering cover

Let the smooth generic fiber of a finite multisection have d labels. Make a graph whose edges are the two-sheet crossings above and all their monodromy translates. On a connected Galois ordering cover any integral linear combination of the labeled marks extending across every such point must have weights constant on each connected component. Indeed every translate occurs by choosing a point on the ordering cover over the incidence. The same necessity holds after any further dominant proper generically finite cover. The pair Cartier formula proves sufficiency locally at all the ordinary crossings in this list. It makes no assertion at unrelated singularities.

For the unrestricted sufficiently high complete intersections of §2, the graph is connected. Here is the geometric monodromy argument with the parameters kept separate from the base.

* Over the parameter space of g cutting sections times the open base of smooth fibers, the incidence with one ordered configuration, or two distinct configurations in the same fiber, is irreducible. It is a vector bundle over the corresponding irreducible configuration space using independent evaluations. Work on the open with reduced finite cuts of degree d. This gives double transitivity of the generic group over the joint parameter and base field.
* There is a simple branch point moving in a smooth fiber of the base projection for a general parameter. In fiber coordinates take the first g−1 equations to be independent coordinates and the last to have a double root in the remaining coordinate and nonzero derivative in a base direction. The equations and vertical Jacobian determinant have rank g+1 in the point and base variables. Thus the incidence of this simple ramification projects dominantly to the section parameters. The second jets are independent in the high system. Other ramification over the same base point costs an extra condition by the two-point count, and is avoided at a general point of this incidence. The local inertia is a transposition.
* The geometric group over the base after adjoining the algebraic closure of the parameter field is normal in the joint group. It contains the transposition since the branch persists over a general parameter. Double transitivity of the joint group makes its conjugates all transpositions. Hence the geometric group is S_d. One can pass to very general complex parameters by taking them algebraically independent over a countable field of definition and extending algebraically closed constants.

A single ordinary crossing therefore forces all weights equal. This argument applies also to a linear subsystem if the stated incidence, jet and boundary intersection tests hold for that subsystem. It does not extend by assumption to cuts deliberately constrained along the entire ordinary discriminant.

## 5. What the one surviving sum actually gives

The sum of all d labels on the smooth generic fiber is a norm. It is computed in the generic Picard group, with the origin supplying the degree correction. Put C=D_η, a smooth curve over the function field of B. Suppose the g cutting systems on Sym^g C come from the descent of L on every factor, for one line L of degree m on C. Twisting the systems by base lines has no effect. Counting every point in each unordered configuration gives

    degree of the multisection = m^g,
    Q_sum = (L ⊗ O_C(−mO))^(g m^(g−1)).

To verify the identity integrally without cancelling a factorial in a group with torsion, choose g effective divisors A₁,…,A_g in |L| with disjoint simple supports on a splitting field, or over the infinite function field for a high generated L. Use the descended sections vanishing on configurations meeting A_j. The intersection consists of the m^g configurations choosing one point in each A_j. They are reduced and distinct. Each point occurs m^(g−1) times. Rational equivalence of the complete intersection zero-cycles is preserved by the Abel sum, since rational curves in a Jacobian are constant, equivalently by the divisor correspondence on C. This proves the second formula exactly over the function field. In particular for L=O_C(mO) the entire balanced sum is zero. More generally the surviving line is inherited from the input polarization. For arbitrary ample systems there is still only the full norm in this argument, and no assertion that this norm vanishes without computing it.

For a target CI normalized in a cover of a mark isogeny, use weights on its actual **target** points. When several source labels map to the same target, sum their coefficients before applying the test. Pulling one target point to more source sheets does not change its local obstruction. This is why taking a root of the line and hoping a further base normalization makes the original target Cartier cannot work here.

### What a modified system would have to retain

For an imprimitive system, collapse the connected components of the crossing graph. Each surviving term is a sum over one block. On a common ordered base where a smooth-open additive Kummer class of every label equals the same pullback c of exponent n, its value on a block of size b is b c. This follows from the group law for the connecting map. If every block size is divisible by n the entire balanced combination has zero such read. This last implication requires the common-read hypothesis. A mere equality after some other trace does not establish it.

A pair of opposite branches is therefore useful only when the associated **block sum** has an independent nonzero read or when the prescribed class already comes from the polarization. One should compute the block norm before trying to repair the other singularities. This identifies the precise geometry missed by treating a one-dimensional compact inner slice as sufficient for a surface of marks.

## 6. Separate consistency check on the gamma bypass

Suppose the base-changed high divisor satisfies the ambient Pic extension of DOT 1453 §1.2. On the original smooth surface fibers suppose that the degree-two primitive part means the vanishing complement to fixed degree-two classes of a fixed smooth outer threefold, as for a sufficiently high inner Lefschetz pencil. That complement has no rational fixed vectors after restriction to a finite-index subgroup. Indeed a power of every vanishing reflection lies in a subgroup, which alone would not suffice because these reflections have order two. Instead use irreducibility and infinitude of the rational vanishing representation in the repository's high pencil argument. A finite-index fixed vector would have finite orbit, whose span is the whole irreducible representation, forcing finite image. A generically finite dominant base change over a general outer value still gives finite index, by deleting extra branch points first.

Consequently every integral ambient Pic extension has zero rational primitive restriction there. At fixed good primes the primitive lattice is a direct summand and torsion is excluded, so the same restriction is zero modulo n. If the full affine translation subgroup of DOT 1453 §4 is retained and its stated local pair calculation applies, agreement of that single line with a given primitive mark on the smooth relative curve forces its primitive restriction to equal that mark. These conditions are incompatible for a nonzero mark. This check cannot be applied to an individual term if the asserted agreement is only after combining different bases or if the relevant primitive representation has fixed classes. The coefficient at which the comparison is made has to be specified.

## 7. Scope

We have an actual local Cartier divisor for precisely the balanced pairs, a test surviving every further finite marking, and the global sum for unrestricted Abel cuts. The argument concerns the ordinary node locus. The elliptic tail and old surface singularities from 1453 are separate. This does not exclude a constrained system with different monodromy, an independent Picard coordinate or a construction of a source on the original X by another method. It also does not supply the universal source. The [finite checks](2027-01-02-astra-src02-node-check.py) exercise the two-sheet trace arithmetic, block propagation and the norm multiplicity.
