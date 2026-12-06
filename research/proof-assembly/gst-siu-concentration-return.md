# GST concentration return on the original X
Base: a3248de585d043fb2d9785446d0792a0bb3b0884.
Status: classical proof of a source criterion and loss-of-concentration
obstruction, with a standalone Lean arithmetic companion. Not a
construction of the criterion on arbitrary X, nor a strict-word proof.

Let X be the original smooth complex projective n-fold. Let m=n−p and
assume 0<m<n, the nontrivial range. Fix a Kähler metric g with form ω,
φ=ω^m/m!, and d=2m. Write β for a fixed rational homology class, e.g.
the Poincaré dual of α+k h^p with the original GST ample shift. For a
real d-current S let μ_S be its mass measure and
δ(S)=M(S)−S(φ). No denominator bound is imposed below.

## Metric test for the algebraic part of any closed calibrated current

If S is closed, finite-mass and φ-calibrated, it is a strongly positive
current of bidimension (m,m): the exposed face of the mass unit ball
where φ=1 is the convex hull of the oriented complex m-planes, by the
Wirtinger equality case. Use Siu's decomposition

    S = A + R,      A = Σ_l a_l [V_l],       a_l>0,
    μ_S = μ_A + ν,      ν(f) = R(fφ).

Here V_l are m-dimensional irreducible analytic subvarieties and R is
closed positive with dim{ν(R,·)≥t}<m for every t>0. By Chow's theorem
the V_l are algebraic on the same projective X. The integration terms are
calibrated. For the metric test it suffices that the trace measure ν
of the positive remainder has the Lelong bounds below.

For a finite measure μ define Q_r(C;μ) as the supremum of μ(U) over
unions U of at most C r^(−d) closed metric balls of radius r. Then

    sup_(C>0) liminf_(r→0) Q_r(C;μ_S)
      = μ_A(X)
      = sup_(C>0) limsup_(r→0) Q_r(C;μ_S).

Proof of upper bound.
In finite coordinate charts, Lelong monotonicity and comparison
between Euclidean and Kähler balls give a uniform estimate
ν(B(x,r))≤L r^d for all x and sufficiently small r. Thus ν is
absolutely continuous with respect to d-dimensional Hausdorff
measure. For rational t>0 the analytic upper-level sets of R have
complex dimension <m; the union of these sets is ν-null. Hence
ν(B(x,r))/r^d→0 for ν-almost every x. The assertion holds for closed
balls by comparison with open balls of twice the radius.

Fix a>0 and η>0. Discard a set of ν-measure <η so that for all
remaining points y the bound ν(B(y,s))≤a s^d holds for all sufficiently
small s, with one cutoff independent of y. This follows from
continuity from below for the sets on which the bound holds at every
small radius (or first use rational radii and an arbitrarily smaller
threshold). For a radius-r ball that meets the good set choose one
good point in it; its contribution from the good set is bounded by
ν(B(y,2r)) ≤ a(2r)^d. Consequently every allowed union U has

    ν(U) ≤ η + (C r^(−d)) a (2r)^d = η + C 2^d a.

Let a and η go to zero at fixed C. This proves the uniform vanishing
of the residual contribution, not a vanishing estimate for just
one ball or one preselected set of centers.

Proof of lower bound. For each V_l, the lower local density of [V_l]
at every point is positive uniformly at small radii: in charts, the
monotonicity bound starts from its analytic multiplicity ≥1; finitely
many charts give the compact uniform constants. Take a maximal
r-separated set of centers in V_l. The r/3 balls are disjoint and
each contributes ≥c_l r^d to its volume, so there are ≤C_l r^(−d)
centers. Their radius-r balls cover V_l. Use a finite number of the
V_l carrying all but any prescribed ε of μ_A(X) and sum their
constants. This survives r→0, proving the other inequality.

Also ν(V_l)=0 for each l: the lower-bound packing construction covers
V_l for every small r, and the upper-bound estimate sends its residual
measure to zero. Positive currents have coefficient measures dominated
locally by their trace measures. Thus R has no coefficient mass on the
union of the V_l, and outside the union it equals the restriction of S
as a vector-valued measure. In particular R remains calibrated and ν is
its mass measure. This justifies the comass estimate below without
presuming strong positivity of a difference of positive currents.

Primary analytic input: [Siu 1974](https://people.math.harvard.edu/~siu/siu_reprints/siu_analyticity_lelong_set_invent1974.pdf);
the decomposition and Lelong facts in the precise bidimension convention
are also stated in [Demailly, §8, (8.16)](https://www-fourier.ujf-grenoble.fr/~demailly/source_files/analgeom/agbook.pdf#page=181).

## Source criterion for the GST normalized sequence

Suppose S_j=T_j/N_j are closed normalized currents on X in the
exact class β, with δ(S_j)→0. The T_j can be integral with N_j
unbounded. Since φ is closed, S_j(φ)=β(φ)=M is fixed. Thus M(S_j)→M,
and bounded normal mass gives a weakly convergent subsequence with
closed limit S in the same class. Lower semicontinuity and calibration
give M(S)=M. Moreover μ_(S_j)→μ_S weakly along this subsequence:
for each nonnegative test f, μ_(S_j)(f)−S_j(fφ) is integration against
a nonnegative measure of total mass δ(S_j), and μ_S(f)=S(fφ).

To return an actual rational Chow representative of β it suffices:
for every ε>0 find C_ε<∞ and a sequence r_k→0 such that, for each
fixed k, all sufficiently large j have at least M−ε of μ_(S_j) in
≤C_ε r_k^(−d) balls of radius r_k. The order matters: first take the
current limit at a fixed radius, then send the radius to zero.
For each k individually, on a further subsequence the finitely many
centers converge on compact X (pad the lists if needed). Every old
ball is eventually inside a closed ball of twice the radius about
the limiting center. Weak convergence of measures gives at least
M−ε on that finite closed union for the limit. The doubled balls
still have an entropy budget, with constant 2^d C_ε. The metric
test proves μ_R(X)≤ε, hence R=0 as ε is arbitrary.

Now S has rational class β and is a possibly infinite sum of
integration currents with real coefficients. Evaluating against a
finite smooth cohomology basis shows that the class is a limit of
finite real combinations of the [V_l]. Their real homology span
is closed, since finite dimensional, and is defined over Q, since
each generator has a rational fundamental class. A rational class
in this real span is in the rational span (Gaussian elimination
on a finite rational basis). Thus β has a finite signed rational
algebraic representative. If β is the ample-shifted GST class,
subtract the same ample cut on X. This does not claim an effective
rational representative from the real decomposition alone.

**One-direction version.** The metric test is useful before full
return. If θ is a smooth closed degree-d test form annihilating the
already reached algebraic classes, β(θ)≠0, and the same capture
bound holds with one ε<|β(θ)|/||θ||_comass, then μ_R(X)≤ε and
|R(θ)|≤ε||θ||_comass. Therefore A(θ)≠0 and at least one actual
V_l on X supplies a missing detection. This is the precise GST
primitive-source test, with no formal orbit or fake cycle introduced.

## Adversarial check and concrete next task

Small defect and exact periods do not force this concentration,
even when defect is identically zero. On X=P¹×P¹, let T_j be the
sum of j fibers {x_i}×P¹ whose base points equidistribute for the
normalized smooth area on the first factor. Then T_j/j is calibrated
and has the exact same fiber class for every j. Its weak limit is
integration over the fibers against diffuse area, a smooth current
with smooth 4-dimensional trace measure and no Siu components.
At most C r^(−2) radius-r balls collect O(C r²) of its mass.
Thus no positive fraction of the normalized mass necessarily stays
concentrated, even for exact algebraic T_j and exact zero defect.
This is a counterexample to that inference, not to algebraicity.

The constructive next test is now scale-specific. For each required
r, exhibit a good set of normalized mass ≥M−ε on which
μ_(S_j)(B(y,r/3))≥a_ε r^d, with a_ε independent of j and of small r
in the chosen family of scales. Maximal r-separated packing gives
the required cover: disjoint r/3 balls cost ≥a_ε r^d each,
and the total mass is bounded. A lower multiplicity of one on an
UNNORMALIZED branch does not provide such a density bound when
N_j diverges. The already Lean-verified local (u,wv) split gives
directions and scheme supports, but gives neither scaled
multiplicity nor a same-X detector. Try to prove this budget on
actual residual branches after removing the known ambient part;
the one-direction test shows exactly how much of the mass matters.

The [finite arithmetic companion](../../GSTConcentrationBudget.lean)
checks the uniform ball sum and the smooth dimension-gap estimate.
The analytic convergence and Siu conclusions above are mathematical
proofs, not Lean formalizations. A universal construction giving
concentration for an arbitrary missing primitive channel is open;
the independent strict correspondence-word condition remains intact.
