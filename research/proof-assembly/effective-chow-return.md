# GST one-sided effective Chow return

## Statement

Use the same smooth projective deformation, flat rational target alpha, and
projective embedding as the existing GST bounded-Chow specialization route.
Fix a single ample-cut class h represented by a relative codimension-p
complete intersection H on that family, with the chosen canonical cycle
class, and a single nonnegative rational offset k. Write
tau = alpha + k h. Work in flat integral coordinates on a simply connected
neighborhood, modulo torsion, and choose d > 0 with d tau integral.

Suppose on a sequence of distinct fibers tending to the original X there are
actual effective integral cycles P_i and integers 1 <= m_i <= C with every
coordinate error of cl(P_i)/m_i versus tau strictly below 1/(d C).
No projective degree bound on the P_i is needed as a separate input.
Then the original X has an actual rational Chow representative of alpha.

## Derivation from the existing GST laws

1. Apply [the GST quantization theorem](../../GSTNativeQuantizedApproximateSource.lean)
   coordinatewise. The chosen flat integral coordinates give cl(P_i)/m_i
   = tau_i exactly. Torsion plays no role in rational Betti groups.
2. In [GST projective degree trace](../../GSTClassicalHodgeProjectiveDegreeTrace.lean)
   the trace on every finite native point presentation is the sum of
   point degrees weighted by multiplicities. Use the projective trace
   from the *same relative embedding*. It is the pairing with the flat
   complementary ample power followed by the top fundamental evaluation,
   so its value M on the flat tau is independent of i. Thus
   deg(P_i) = m_i M, and 0 <= deg(P_i) <= C M. This uses effectivity,
   not just an upper bound on a signed degree. If each nonzero
   multiplicity and each point degree is at least one, the same bound
   controls the number of distinct native codimension-p supports.
3. Pick one denominator and one degree from their finitely many values.
   Apply the repository's relative Chow properness and continuity of the
   canonical Betti class for this single positive profile. Equivalently,
   use the old signed procedure with the negative cycle zero. Its
   effective central specialization P_0 has cl(P_0)/m = tau_0.
   Return the actual rational cycle P_0/m - k H_0 on the original X,
   whose canonical class is exactly alpha_0.

For a nonzero primitive alpha with zero ample trace, an unshifted
effective lift cannot exist: zero degree forces an effective integral
cycle to be zero. A positive ample offset is therefore not optional in
this version for such alpha. With the offset and primitive trace zero,
the budget simplifies to C k deg(X) with h the complete-intersection
power of the embedding hyperplane.

For general signed presentations, a budget for *one* effective leg
still suffices: if deg(Q_i) <= B and exact quantization makes
cl(P_i-Q_i)/m_i = tau_i, then deg(P_i)-deg(Q_i) = m_i M,
so deg(P_i) <= B+C|M|. Without control on either leg, a bounded net
trace does not determine the two degrees. Even disjoint supports can
do this: on a projective line choose distinct points B and B', both
of degree one and equal Betti class. The reduced signed presentation
(N+2)B-(N+1)B' has constant class and both effective degrees diverge.
This does not contradict the possible existence of a smaller signed
presentation.

## Scope and next test

This is a new sufficient-input route for a *specified* relative family;
it does not assert that every original X and alpha has moving Hodge
fibers, a working fixed offset or the required effective numerators.
The existing isolated alpha-period examples still require a genuine
same-X source when moving is unavailable. The [Lean companion](../../GSTNativeEffectiveChowBudget.lean) verifies
only the trace budgets, support bound and signed cancellation, not the
geometric properness already used in the repo, nor source existence.
Standalone check: `lake env lean GSTNativeEffectiveChowBudget.lean`.

Try the GST projective positive-cut source directly for the shifted
target. The construction must produce an effective cycle on each tested
fiber with the stated canonical coordinate error, not merely positive
trace or an abstract native table. Its primitive discrepancy must be
measured after removing the fixed relative cut; recovering a positive
trace alone does not produce a new primitive class. Once an actual
source exists, test its realized left-finite GST action separately.

## Alternative geometric input: moving calibrated-current limit

There is also a route through the repo's
[fixed-X calibration gap](../records/2026-10-23-MATHBOX-CALIBRATION-INFIMUM-AND-CONIVEAU-DIRECT-CHOW-ATTEMPT.md)
which does *not* ask for algebraic numerators on the moving fibers.
Use a smooth local trivialization and smoothly varying projective Kähler
metrics. In the statement above replace P_i by actual closed integral
currents T_i of real dimension 2(dim X - p), with the same normalized
rational Poincare-dual coordinate bounds. Require their calibration
defects Mass_i(T_i) - T_i(phi_i) to tend to zero, where
phi_i = omega_i^(dim X - p)/(dim X - p)!.

Quantization gives [T_i]_Q = PD_i^-1(m_i tau_i). Pass to a constant
denominator subsequence. The calibration evaluations are bounded:
they are top pairings of these flat homology classes with the smoothly
varying Kähler powers, so Mass_i(T_i) is bounded too. Transport the
currents by the smooth trivialization to X. On the fixed compact
manifold, the metrics are uniformly close and the calibration forms
are uniformly close in comass. For some eps_i tending to zero,
the central mass is at most (1+eps_i) times the moving mass, and
the difference in the two calibration evaluations is at most eps_i times
the moving mass. Thus the transported defects tend to zero. Their
rational class is fixed and the integral torsion subgroup is finite,
so one integral class occurs on a further subsequence. The fixed-X
variational minimum for that class is zero. Its effective central
cycle returns alpha after subtracting the fixed cut, exactly as above.

This criterion assumes the genuine current sequence with vanishing
defect; neither smooth topological representatives nor stationarity
construct such a sequence. Conversely an already known effective central
lift can be transported to produce such currents, so this criterion
alone adds no claim about which alpha are algebraic. A useful next
attempt must force defect decay by a genuinely geometric GST move,
or use the separately constructed support-Gysin source. This
alternative is a mathematical reduction using the repo's fixed-X
compact-current theorem, not a new Lean formalization of it.

## Concrete next source test from the existing GST determinantal fold

The [same-alpha Rees/determinantal route](../records/2026-10-24-gst-original-alpha-twisted-determinantal-two-center-algebraic-return.md)
gives exactly the shape required above. Use the GST source for
(-1)^(p-1) alpha, so its pure degree-p Chern term after the Newton
conversion is +m(p-1)! alpha. A holomorphic realization of that source
with rank r, with the same lower Betti Chern vanishings, and a generating
ample twist t would give one effective algebraic degeneracy cycle D with
canonical class m(p-1)! alpha + binom(r,p)t^p h. Holding r, m and t
fixed gives a fixed normalization C and offset k for this return;
the degree bound is then automatic. The signs matter in even
codimension: using the uncorrected input would produce the negative
primitive direction before subtraction of the cut.

This specifies an actual target-to-source test without treating the
existing topological K-class as an algebraic bundle. The missing check
is to produce the integrable relative source of that fixed Chern data
and generation bound, not to re-compute the Newton identity or assume
an original-X cycle under a different name. For isolated marked periods,
test the same integrability on X or require true defect decay on X.
