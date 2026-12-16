# K3 endomorphism-field source compiler: CM closure and real-field boundary

Target: the original canonical all-weight GST hypothesis, not a replacement
for the strict word type. This note uses classical Hodge theory now authorized
by the owner, the earlier orthogonal determinant source analysis, and the
same-X strict converse. Classical geometry here is mathematical, not Lean
formalized. No universal source assertion is added to the proof spine.

## 1. An exact field-generation theorem

Let E be a number field with a nonidentity involution c, and let
U={u in E : u c(u)=1}. Then span_Q U = E.

Proof. A=span_Q U contains 1 and is closed under multiplication, because
U is a group. It is a finite-dimensional subalgebra of a field. For each
nonzero a in A the multiplication-by-a map A -> A is injective, hence
surjective. Therefore a^-1 is in A, so A is a field.

For any b with c(b)=-b, both 1-b and 1+b are nonzero (otherwise c(1)=1
would contradict characteristic zero). Define the Cayley transform

    u_b=(1+b)/(1-b),   c(u_b)=(1-b)/(1+b).
    u_b c(u_b)=1,      b=(u_b-1)/(u_b+1).

Thus b is in A. Choose a nonzero anti-invariant b0 (take y-c(y) for any
non-fixed y). For arbitrary x, both x-c(x) and (x+c(x)) b0 are
anti-invariant, hence in A. Since b0 is nonzero and A is a field,

    x = 1/2 [(x-c(x)) + ((x+c(x)) b0)/b0] in A.

This proves the theorem without approximation, a density argument, or a
new geometric source axiom. In particular a finite subset of actual
norm-one isometries spans E; Gaussian elimination can select a basis.
The companion GSTCMNormOneSource Lean namespace checks the algebraic
construction separately from the Hodge-theoretic application.

## 2. Geometric application: all powers of K3 surfaces with CM endomorphism field

Let S be a complex projective K3 surface, T its rational transcendental
Hodge structure in H^2, q its cup-product form, E=End_HS(T).
Assume E is a CM field (the dimension of T over E need not be one).
We use the following established classical inputs, in their precise scopes:

* Zarhin's K3-type Hodge group theorem: the adjoint involution of E for q
  is complex conjugation; the Hodge group of T is the restriction of
  scalars of the unitary group of the E/E^+ Hermitian form.
* Buskin's theorem, "Every rational Hodge isometry between two K3
  surfaces is algebraic": a rational Hodge isometry on H^2 of a complex
  projective K3 surface is induced by a rational algebraic correspondence.
* The invariant theory of GL_m on V and V*: all mixed tensor invariants
  are spanned by pair contractions between a V and a V* slot.
* The algebraic Chow/projector and strict correspondence computations
  in the previous determinant and universal strict converse notes.

For each u in U, multiplication by u on T is a Hodge isometry:
q(ux,uy)=q(x,c(u)uy)=q(x,y). Extend by identity on NS(S)_Q to a rational
Hodge isometry of H^2(S,Q). Buskin supplies an actual rational codimension
2 cycle Gamma_u on S x S inducing this map. The explicit algebraic
transcendental projector P_T from the diagonal, NS Gram-matrix inverse,
and the degree-0 and degree-4 projectors cuts down to exactly the T action.

By section 1, every e in E is a rational linear combination of these
actual isometries. The identical sum of P_T Gamma_u P_T correspondences
realizes e on T. Thus the entire field E consists of algebraic
endomorphisms, with no unproved source premise. This step works even
if dim_E T > 1; it is not restricted to maximal CM.

## 3. Generate all Hodge classes in all powers

Over C, decompose T_C into the E-embedding spaces T_sigma. The q-pairing
pairs T_sigma perfectly with T_bar_sigma, and no other embedding space.
By Zarhin, the complexified Hodge group is a product of GL_m factors,
one for each conjugate pair of embeddings; the two paired spaces are
the standard and dual representations. In tensor powers the invariant
space is spanned by pair tensors linking opposite embeddings and
ordinary Tate factors from H^0, NS and H^4.

For each e in E the algebraic correspondence just constructed has
T x T cohomology tensor (e x id)q^-1. After complexification, the algebra
E tensor_Q C is the product of copies of C indexed by embeddings;
its primitive idempotents project onto T_sigma. Thus the complex linear
span of these actual rational correspondence classes contains every
individual pair tensor. Tensor products, slot permutation, and products
with Tate factors are realized by actual Chow cycles. Consequently
the image of rational algebraic cycles on S^r, complexified, contains
the entire invariant subspace. The reverse containment is automatic.
Finite-dimensional faithful scalar extension implies equality over Q
in every degree. This is rational Hodge algebraicity on S^r for every
r; no orientation/volume generator remains because GL_m, not SL_m,
is the unitary complex group.

The exact strict converse constructs one native seed and one individually
realized rational word on S^r in each weight. Hence the canonical
original all-weight GST law holds mathematically for all powers of S.

The de Cataldo--Migliorini incidence decomposition is algebraic, so the
same conclusion transfers to every product of Hilbert schemes S^[n_i],
without a triangular-length threshold in this CM-field case. For every
incidence summand use the already algebraic S^ell tensors, average over
the equal-size permutation blocks, and apply the algebraic return maps.
All weights are covered. This uses the actual varieties, not the
replacement of Hodge class by a synthetic finite carrier.

## 4. Real multiplication: the exact boundary and a single-volume source

If E is totally real, its adjoint involution is identity. Then a scalar
Hodge isometry in End_HS(T)=E satisfies u^2=1 and is therefore +1 or -1.
Its Q-span is just Q, so the previous source generation cannot prove
algebraicity of E when [E:Q]>1. This does not imply that the other E
endomorphisms are nonalgebraic. It identifies what this route cannot do.

Write e=[E:Q] and m=dim_E T. Zarhin instead gives the restriction of
scalars from E of the special orthogonal group. Its complexification is
a product of SO_m groups indexed by embeddings sigma:E -> C. The
orthogonal FFT gives the pair tensors and the volume tensor in each
embedding space. Two volumes in the same embedding can be replaced by
the determinant-of-pairings identity. Different embedding volumes may
coexist, but each still occupies m distinct slots.

Suppose actual rational correspondences on S^2 realize a Q-basis of E.
This is the first independent source condition. Then:

* Every individual complex pair tensor is in the complexification of
  the rational algebraic image, by the embedding idempotent argument.
* Let D in T^tensor m be the rational determinant sector. Over C it is
  direct sum_sigma wedge^m T_sigma. The rational projector onto D is
  constructed by P_T on every slot, the signed permutation average,
  and for each slot j>1 the separability idempotent of E tensor E acting
  on slots (1,j). The latter has coordinates 1 on equal embeddings
  and 0 on unequal embeddings. All those operators are represented
  by actual cycles given the first source condition.
* D is an E-vector space of dimension one: E acts by its embedding
  scalar on the first slot, with one complex dimension for each
  embedding. Therefore for any actual cycle Z on S^m with nonzero
  D-projection, the E-span of its projected class is the entire D.
  Apply the rational algebraic correspondences for an E-basis to the
  projected cycle. This gives actual rational source classes spanning D.
  Equivalently, the second source condition is just one nonzero
  D-projection, not a separately supplied source for every embedding.

Together these two finite conditions generate all tensor invariants
through products and slot permutations, followed by rational descent.
Conversely all-weight Hodge algebraicity on S^2 and S^m supplies the
two conditions: the E basis corresponds to Hodge tensors of degree 4
and the D sector consists of Hodge tensors of degree 2m. The strict
converse identifies this with all-power canonical GST. For E=Q this
reduces to the previous single-volume-source theorem.

## 5. Real-field Hilbert scheme threshold (assuming the E source)

Under the first source condition, S^[n] satisfies all-weight canonical
GST for n < m(m+1)/2. Indeed each partition summand has fewer than m
distinct part sizes. Every volume tensor occupies m slots, so two
belong to one equal-size permutation block. Its transposition negates
that volume and fixes the other factors (all cohomology degrees are
even). The incidence averaging kills this tensor, including any tensor
with additional volumes in different embeddings. The remaining pairing
and Tate generators are algebraic.

At n >= m(m+1)/2 the partition with m distinct sizes
(1,...,m-1,m+n-m(m+1)/2) contains the full S^m motive. The determinant
sector is extracted by its actual incidence correspondence. Therefore
GST on S^[n] is then equivalent to the second source condition,
assuming the first. More generally for products use independent
block budget sum_i floor((sqrt(8 n_i+1)-1)/2) in place of the number
of distinct sizes. At budget >= m a full S^B summand returns any
chosen nonzero D class by projection and multiplication by actual
point classes on the unused factors.

This makes the previously derived rank-21 cutoff sensitive to the
actual endomorphism field. It also distinguishes the source-free CM
field case from the real field case.

## 6. Exact arithmetic check and scope

For E=Q(sqrt(2),i), the four norm-one elements 1, i,
u=(-1+2i sqrt(2))/3, iu span E. In the ordered basis
(1,sqrt(2),i,i sqrt(2)) the four columns have determinant -4/9.
The corresponding Wolfram computation checks all four norms and
matrix rank 4. This is a concrete instance, not evidence replacing
the universal field-generation proof.

Neither the CM K3 theorem nor the real-field finite-source criterion
proves canonical GST on arbitrary smooth projective X. The remaining
task is not another cyclic-word computation: the real-field volume
source and arbitrary-X primitive algebraic source constructions still
need independent proofs. No change to GSTHypothesis or its landing.
