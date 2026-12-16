# Permanent Sigma: exact Hilbert return and a maximal primitive native orbit

Base: 3941e316434ac99850c53674918e56996a15babd.
This base passed GST Proof Spine run 48125717122, including the actual
reserve and finite-depth D-fold equivalence. Original target G1/G2 and
the canonical-data requirement in target-contract.md are unchanged.

## 1. Actual real Hilbert charts on rational Hodge fibers

Given a finite-dimensional rational vector space B (one emergent
Hodge or Betti chart), choose a rational basis b_1,...,b_d. The real
chart j sends x to the d rational coordinates considered inside the
real Euclidean Hilbert space R^d. For *any* rational subspace U,

    j(B) intersect closure_R(j(U)) = j(U).                 (1)

Proof: if x is outside U, the owner's atomic annihilator module gives
a rational linear functional ell killing U but not x. Its real
extension is the finite sum

    L(y) = sum_i ell(b_i) y_i.

It is continuous on the finite Hilbert chart and on j(B) equals ell.
Its closed kernel contains the closure of j(U), but not j(x), proving
(1). The other inclusion is immediate. Neither an infinite summation
of Chow cycles nor a topology on their globally cardinal many labels
is necessary. Each emergent finite coordinate chart has its own
actual real Hilbert topology.

Set U to the class image of the native geometric reserve. Thus if
arbitrary genuine native cycles approach one rational target alpha
in the Hilbert chart, an exact *finite* native cycle of that class
already exists. This is a targetwise return theorem: it requires no
approximation of a preselected entire Hodge basis and no error budget
chosen in advance. Section 16 of gst-persistent-d-fold.md gives
the permanent Sigma coordinate gluing, so this statement applies to
each chart regardless of rank or cardinal index family.

Likewise for the SAME strict realized word C and fixed seed,
with the owner's recurrence w_0=0, w_1=z, w_(n+2)=T w_(n+1)+w_n+z,
one has
    j(B) intersect closure_R(j(span_Q{w_n})) = j(span_Q{T^n z}).
Hence real closure density is EXACTLY original GST cyclicity, not
a weaker or substituted GST hypothesis.

## 2. New strict successor synthesis on any geometric dual frame

Suppose v_0,...,v_(r-1) are independent genuine native Hodge classes
and ell_i are actual geometric dual readouts:
ell_i(v_j)=delta_ij. Instead of completing v to an entire Hodge basis
or assuming all abstract basis vectors have native cycles, construct

    T(x) = sum_(i=0)^(r-2) ell_i(x) v_(i+1).                (2)

If these rank-one operators have genuine individually realized
correspondence letters, their finite sum is one realized word, using
the existing GSTHodgeOrbitFrontier.word_of_mem_realized_span compiler.
Starting at a real native cycle Z_0 of class v_0 gives
    T^i v_0 = v_i (0<=i<r),  T^i v_0=0 (i>=r).
The actual permanent D-fold finite-prefix theorem gives
    span{w_1,...,w_r} = span{v_0,...,v_(r-1)}
and the entire infinite wave has precisely the same span. In
particular one fixed permanent source and one strict word produce
every class in this frame. The Lean theorem strictNativeFrame is
formulated in the existing strict correspondence type; it requires
geometric realization of (2), not an arbitrary assigned operator.

## 3. A geometric consequence for every middle primitive chart

Take any smooth projective complex X of dimension 2p, with the
canonical data, polarization h, and rational primitive Hodge fiber P.
Let A = P intersect im cl_X, the complete algebraic primitive
subspace, *not* an arbitrary previously chosen source sector.

By finite dimensionality, A has a finite rational basis v_i;
choose actual rational primitive-class cycle representatives Z_i.
If A=0 use the zero seed and zero word. Otherwise let
Q(x,y)=(-1)^p integral_X x y, restricted to P.
Hodge-Riemann makes this positive definite, so its Gram matrix on the
v_i is invertible, including when A is smaller than P.
The complementary probe classes are actual rational combinations:

    Y_i = (-1)^p sum_j (G^(-1))_(ij) Z_j,
    ell_i(x) = integral_X x cl(Y_i).

Then ell_i(v_j)=delta_ij. Each operator x -> ell_i(x) v_(i+1)
has an independently geometric strict realization by the actual
finite-left rank-one construction in universal-strict-converse.md:
finite-flat determinantal incidence over an auxiliary projective
space, recursive collision recycling, and separable finite projection
of the target cycle's integral components. That note proves each
final letter's original reduced-point rule, not just an aggregate
naturality identity. Both complementary probes and sources here
are genuine cycles since p is the middle weight, and linearity
handles signed rational sums. The operator is Hodge-compatible on
the whole Hodge fiber and preserves P, with output in A.

Thus on EVERY original smooth projective middle primitive chart
there exists one strict realized word and one native seed whose
entire primitive orbit and permanent D-fold wave span are exactly A.
This does not require Hodge algebraicity of any non-algebraic target.
Conversely, any strict native wave with primitive outputs has span
contained in A by actual cycle-class naturality. Therefore the
maximum possible rank of a primitive strict D-fold orbit is exactly

    dim_Q (P intersect im cl_X).                           (3)

The rank-one geometric realization in this argument is a
mathematical theorem from the repository's strict-converse
derivation; it is NOT a new Lean-checked geometric discharge.
The generic finite-wave compiler is Lean code in
GSTPersistentHilbertReturn.lean. This distinction matters.

## 4. Actual target and independent remaining input

Equation (3) settles strict primitive orbit synthesis on the complete
native primitive space, without asking for new rank-one
correspondence geometry separately for each primitive Hodge target.
It does not establish dim A=dim P. For the user's proposed Hilbert
mechanism, a new genuine geometric approximation theorem would
suffice: construct actual native cycles whose rational class
coordinates approach every prescribed primitive rational Hodge class.
Then (1) gives exact cycle return, (2) gives the single fold, and the
existing all-codimension spread/strict-converse proof lands in the
unchanged GSTHypothesis and stage2G_of_GST. No such unrestricted
approximation is asserted here.

The existing fixed-degree local monodromy route
(universal-affine-thimble-control.md, sections 6-10) is consistent
with this criterion: it constructs exact native sources if Hodge-
sensitive local detection is obtained. Full global affine control
alone does not imply local detection, and the real Hilbert completion
alone also does not remove the missing directions (equation (1)).
These are distinct constraints on the geometric source step.
