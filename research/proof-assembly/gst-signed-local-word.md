# GST signed single-word localization on actual nodal fibers

Base: 4c959332d01cb275868796afe77e7d8d417f90d0.
Target remains GSTHodgeProofSpine.GSTHypothesis for canonical data.
This note derives a new exact single-word detector on a genuine local
nodal group and distinguishes it from the single-parameter smoothing
monodromy. It is not a proof of existence of a detecting fiber.

## 1. Exact signed word compression

Use the relative homology of the compact pair from the previous
universal affine thimble theorem. Let X have dimension n=2p>=4,
D0 be an ordinary nodal integral member of a sufficiently high
very ample system, D a nearby smooth member, and
0 -> P -> E -> V -> 0 the primitive relative extension over Q.
Write t_i for its actual local thimbles and v_i for their projections
in V, i=1,...,s. All v_i are nonzero at sufficiently high degree,
by the full-system conjugacy and spanning argument in
universal-affine-thimble-control.md. The local vanishing spheres
are disjoint, hence <v_i,v_j>=0 for all i,j. Put

    N_i(x)=<pr(x),v_i> t_i,  g_i=I+epsilon N_i.

The sign epsilon=+/-1 depends on dimension and convention; it is the
same for positive meridians. Distinct node smoothing branches really
do occur in the entire linear system: in a Milnor ball an ordinary
node has a unique analytically varying critical point and smoothing
parameter given by its critical value. Its first derivative is
evaluation of the varying section at that point. For two different
nodes these evaluation functionals are not proportional, since the
line bundle is very ample and the original equation vanishes at both.
Thus their smooth discriminant germs are distinct. A small meridian
of each branch away from all the others is available independently
as a loop, even if all s critical values cannot be prescribed
independently as analytic coordinates.

All products N_i N_j, including N_i squared, vanish. Therefore
for any integer vector k,

    g(k)=prod_i g_i^k_i = I+epsilon sum_i k_i N_i.

This is one actual local monodromy word, even when some powers
are negative, not merely a rational linear combination of words.

Let T:Q^s->E send e_i to t_i, and B=pr T:Q^s->V.
The local relation space is R=T(ker B) in P. By the trace
exact sequence and local rank theorem in gst-nodal-localization-rank.md,

    R=im(H_n(D0,Q)->P).

**Theorem.** Every r in R is a nonzero rational multiple of
a vector in P intersect im(g-I) for some SINGLE actual local
monodromy word g; equivalently

    R = union_{k in Z^s} (P intersect im(g(k)-I)).

Proof. Take c in ker B with T(c)=r. Choose w in V outside
the finite union of hyperplanes <w,v_i>=0; this is possible
over Q since each v_i is nonzero and the symplectic form is
nondegenerate. Choose a lift x in E of w. Define rational
coefficients a_i=c_i/<w,v_i>. Clear denominators by a positive
integer L, setting k_i=L a_i. The exact word formula gives

    (g(k)-I)x=epsilon L sum_i c_i t_i=epsilon L r.

Its projection is zero. Since image is a rational vector
space, r itself belongs to P intersect im(g(k)-I).
Conversely every vector in that intersection is T(c) for
some c with Bc=0 by the word formula. This proves equality,
not only equality after taking the span. No assumption about
independence of the local thimbles is needed.

Consequently for any primitive functional alpha on P,

    i_0^*alpha != 0
      iff exists a SINGLE local word g for which NO linear
          functional on E extending alpha is g-invariant.

For the forward implication select a relation with alpha(r)!=0
and the constructed word: every extension evaluates (g-I)x
to epsilon L alpha(r), which is nonzero. For the converse,
a lift can be invariant precisely when alpha kills
P intersect im(g-I), by taking the quotient of E by im(g-I)
and extending a linear functional. Its annihilator includes
all alpha vanishing on R. In particular no common-fixed-point
condition on an entire group is needed once the actual
nodal divisor is available. The construction is target-wise;
it does not assert one word tests every nonzero alpha at once.

The same union theorem holds over F_q for any good prime q>s:
the union of s proper hyperplanes has at most s*q^(dim V-1)
vectors, so a suitable w exists. Take k_i integral representatives
of c_i/<w,v_i> mod q. This gives a genuine finite word in the
local meridians whose reduction has the required obstruction.
It is not a construction of the nodal divisor itself.

## 2. One positive simultaneous smoothing is ALWAYS locally split

In sharp contrast, assume every k_i is nonnegative. Let J be
the indices with k_i>0. We prove over Q

    P intersect im(g(k)-I)=0.

If y=(g(k)-I)x lies in P, put w=pr(x). Its projection is
epsilon sum_i k_i <w,v_i> v_i=0. Pair with w to obtain

    sum_i k_i <w,v_i>^2=0.

All summands are nonnegative rational numbers; hence
<w,v_i>=0 for i in J, giving y=0. The same argument works
when all nonzero exponents have the opposite sign.

Thus every primitive functional has a lift invariant under
the monodromy of any ONE holomorphic smoothing arc through D0
that is smooth off its central parameter. Indeed the vanishing
orders of the local critical values on the arc are positive
integers, and its punctured-disk loop is the positive product
of the node meridians in the relative monodromy. This holds
even if D0 has a nonzero primitive restriction! A single local
holomorphic arc cannot measure the required fixed-point failure
over Q by its one monodromy operator. Using signed loops in
the full local complement is mathematically essential for
this test. It does not prohibit detecting via the actual
nearby-cycle exact sequence of that arc.

Over F_q the sum-of-squares proof is invalid. For a FIXED
positive integer vector k, rational solubility of all affine
equations implies analogous mod-q solubility outside finitely
many primes (exclude lattice denominators and nonzero minors).
Do not infer a rational detector from a modular rank jump
at a single bad prime, nor exchange varying arc orders and
fixed-arc specialization silently.

## 3. The Hodge filter on actual local relation space

There is an independent Hodge-sensitive check on this exact
local word construction. Under a transverse one-parameter
smoothing of all nodes, the vanishing-cycle exact sequence
of mixed Hodge structures (with the limiting Hodge structure
on the nearby fiber) has the segment

    H^(n-1)(D_lim) -> direct sum_i H^(n-1)(F_i)
        -> H^n(D0) -> H^n(D_lim),

where the reduced Milnor cohomology of the ordinary quadratic
node in odd complex dimension n-1=2p-1 is Q(-p), one copy per
node. The last assertion is the ordinary quadratic-node
vanishing Hodge structure; equivalently it follows by the
quadratic-cone exceptional even quadric and its middle ruling
difference, with the vanishing-cycle Tate twist. The critical
values can all be smoothed transversely by choosing one tangent
direction nonzero at every node. The image of the middle map
is therefore pure Tate weight n. The restriction of a
primitive class from X to D0 lands in this image, since
specialization to the smooth fiber equals the ordinary
restriction there and primitive classes restrict to zero.

Consequently the map from the entire rational primitive
cohomology of X to H^n(D0) factors through its maximal rational
Tate quotient: the non-Tate Hodge summands are killed.
Use semisimplicity of the pure rational Hodge structure
and the primitive polarization to identify that quotient
with the rational primitive Hodge subspace. Equivalently
R in primitive homology is a pure Tate sub-Hodge structure
of type (-p,-p). This is stronger than just saying its
evaluation on some chosen Hodge class is meaningful.
It does not prove R is the entire Tate subspace or that every
Tate class has a nonzero pairing with some R. The preceding
nodal constructions give the maximal algebraic projection,
and the lower-codimension source theorem turns the converse
period into an actual cycle. The remaining universal
existence statement cannot be inferred from the pure Tate
property of each local relation.

The practical consequence is a precise geometric target:
find a genuine integral nodal divisor and one signed local
monodromy word whose variation image contains a primitive
class pairing nontrivially with a prescribed rational Hodge
direction. The global word-algebra theorem already supplies
an analogue without locality; the signed-word result here
does not license substituting a global word for a local one.

## 4. Exact test and audit

For the local formal circuit with boundary columns e1,e2,e1+e2
and offset vector (0,0,1), take relation c=(-1,-1,1)
and w giving evaluations (1,2,3). Signed weights are
(-1,-1/2,1/3); clear denominators by 6. The linear coefficient
matrix and right side for the affine fixed-point equation
before clearing denominators are
    [[-2/3,1/3],[1/3,-1/6]], [1/3,1/3].
The first matrix kills (1,2), while the pairing with the
right side is 1; ranks are 1 and 2. All-positive unit weights
have ranks 2 and 2, hence an affine fixed point. Wolfram
Language returned those exact values. This fixture is a
linear circuit, not an asserted actual algebraic divisor.

The two finite algebra identities are in the new namespace
GSTSignedLocalWord in GSTSpecialCutDefectBudget.lean.
No new field of the universal hypothesis is weakened or
assumed. The classical topological and Hodge geometry is
mathematical reasoning, not formalized in that Lean namespace.

## 5. Optimal simultaneous-word criterion (diagonal radical)

This subsection distinguishes one word for each prescribed direction
from one word for ALL directions. It provides a finite, exact
all-direction test without changing the quantifiers of the original
native GST orbit law.

Use the coefficient space Q^s with the usual nondegenerate dot product
and K=ker B. The image of w -> (<w,v_i>)_i is K^perp: symplectic
duality identifies V with V*, and the image of the dual B is exactly
the annihilator of its kernel. For any signed vector k, put
J={i:k_i!=0}. Restrict B,T to its columns in J and let K_J=ker B_J.
The same argument gives the image of one local word as
T_J diag(k_J) K_J^perp. Therefore

    R_(g(k)) = T_J ( K_J intersect diag(k_J) K_J^perp ).

Since diag(k_J) is invertible, the parenthesized space is exactly
the radical of the symmetric bilinear form on K_J

    C_k(c,d)=sum_(i in J) c_i*d_i/k_i.

Indeed c is in that intersection iff c is in K_J and
diag(1/k_J)c is orthogonal to every d in K_J.
No positivity, genericity, or linear independence of thimbles
is used in this exact formula.

Let A be any specified primitive rational Hodge target subspace,
and q:K->A* the period map c -> (alpha -> alpha(Tc)).
For a word the detected rank is the rank of q on the radical
above (extend by zero outside J). In particular the rank is
bounded by rank B_J, because its radical is contained in
diag(k_J) K_J^perp. Thus even if the entire local relation space
detects rank d, a single word need not detect rank d.

For the full-support case, with C a matrix whose columns form
a basis of K, and L the period matrix in this basis, the exact
word test for maximal possible target rank is

    rank ( L restricted to ker(C^t diag(1/k) C) ) = rank L.

Equivalently ker of the displayed Gram matrix plus ker L
must equal the entire coefficient space Q^(dim K).
If L is injective, this condition reduces to the LINEAR equations

    C^t diag(e) C = 0,     every e_i != 0,

in e_i=1/k_i. They admit a full-support rational solution iff
their solution vector space is not contained in any coordinate
hyperplane. To prove the latter criterion, a finite union of
proper subspaces cannot cover a vector space over Q. Given
such e, put k_i=1/e_i and multiply all k_i by a positive
common denominator to obtain integer powers; scaling the
Gram form does not change its radical. Thus the simultaneous
problem in this injective case is exactly a finite linear
system, not a search over unbounded words.

Even without a single word of maximal rank, at most d=rank q
actual signed local words suffice to detect the full local
target quotient. Start with zero span of detected functionals
in A*. If its span is still smaller than im q, choose alpha
in A annihilating that span but not im q. Section 1 produces
a word whose variation contains a relation with nonzero
alpha-evaluation. Its detected functionals increase the span
by at least one. Repeat at most d times. This is a finite
construction at a GENUINE nodal divisor, not the proof that
such a divisor has rank d equal to dim A.

### Arbitrarily long-circuit obstruction to a single simultaneous word

To test the distinction against a toy example with the
small-support objection removed, fix any r>=2, take s=2r+1,
and let B be the r by s rational Vandermonde matrix with columns
(1,i,...,i^(r-1)), i=1,...,s. Realize its columns in an isotropic
half of a symplectic space V of dimension 2r. Every r columns
are independent by the Vandermonde determinant; hence the
minimum nonzero relation support in K is exactly r+1.
Let T=(A0,B) where A0 selects the last s-r coordinates into
P=Q^(s-r). The first r columns of B are independent, so
T is injective and A0 restricts to an isomorphism K->P.
The full relation space has rank r+1 on P*; each individual
word has detected rank at most r by the diagonal radical
formula, no matter how large or signed its integer powers.
This gives arbitrarily long minimum support and a strict
single-word rank shortfall. It concerns an abstract packet,
not a claim of realization by a nodal hypersurface.

The exact signed-compression theorem of Section 1 remains
valid for every particular direction in this packet. This
counterexample is to an additional simultaneous-local-word
claim, not to GSTHypothesis. The branch's eventual native
single cyclic orbit still follows from the strict compiler
AFTER actual algebraic source spanning, so there is no new
logical dependence in that compiler.

## 6. Verification receipt

GitHub Actions run 47700128244 at 0702c7ae87546cd2800a390d0fdab51f5bedf6be
completed successfully. The independent source diagnostics
and original GST implication builds passed. Lean reported only
[propext, Classical.choice, Quot.sound] for both new lemmas
GSTSignedLocalWord.signed_relation_replay and positive_weight_kernel,
and for GSTHodgeProofSpine.closeFamily. No sorryAx or project axiom
was introduced. The geometric argument is not a kernel-formalized
universal source theorem.

Wolfram checked the Vandermonde example with r=4, s=9:
boundary rank 4, kernel dimension 5, target rank 5,
all 126 four-column minors nonzero, lifted rank 9.
This verifies the stated finite model; the general statement
follows from the Vandermonde determinant proof above.
