# Universal construction campaign — GLM launch ledger (2027-01-01)

Owner's handoff: 40 distinct GLM worker tasks on the original-X geometry. Platform limit
observed: **4 concurrent sub-agents** (10 batches of 4, refilled as slots freed). No recursive
spawning. One integrator (the main session) owns shared files, lakefile, workflow and CI.
A parallel GLM session ("session 037", `research/glm/session-037/`) ran the same 40 items in
another workspace on the same branch; from item 17 on, overlapping items were assigned here as
INDEPENDENT CROSS-AUDITS of that session's notes instead of repetitions.

## Counts

| | |
|---|---:|
| Worker items launched | 39 (item 39 is the integrator's own task) |
| Launches | 43 (3 reassignments) |
| Completed with a note or Lean file | 38 at the time of this commit |
| Failed launches (stalled, no file; all reassigned) | 3 (first launches of B.10, C.21, C.24) |
| Running at commit | 1 (E.40; its note follows in a later commit) |

## Items

| Item | Topic | Kind | Output |
|---|---|---|---|
| A.1 | exact statement at X,p | research | W01-exact-statement.md |
| A.2 | independent detector q | research | W02-independent-detector.md |
| A.3 | q-sensitive cut parameter | research | W03-q-sensitive-parameter.md |
| A.4 | degree acquisition law | research | W04-degree-acquisition-law.md |
| A.5 | realize factors on X | research | W05-realize-factors.md |
| A.6 | nonreduced lengths | research | W06-nonreduced-lengths.md |
| A.7 | q of the signed push | research | W07-q-signed-push.md |
| A.8 | adversarial audit of A.3-A.7 | audit | W08-audit-A.md |
| B.9 | lower-grade center | research | W09-lower-grade-center.md |
| B.10 | conormal rank jump | research (reassigned) | W10-conormal-rank-jump.md |
| B.11 | expected codimension, support | research | W11-expected-codim.md |
| B.12 | exceptional multiplicity | research | W12-exceptional-multiplicity.md |
| B.13 | excess, singular contacts | research | W13-excess-contacts.md |
| B.14 | symbolic-power mutation | research | W14-symbolic-mutation.md |
| B.15 | transport exceptional class | research | W15-transport-exceptional.md |
| B.16 | q survives the push | research | W16-q-survives-push.md |
| C.17 | pivot u and primitive pieces | cross-audit | W17-pivot-audit.md |
| C.18 | complementary probe | research | W18-complementary-probe.md |
| C.19 | lower-grade descent | cross-audit | W19-descent-audit.md |
| C.20 | radical case | research | W20-radical-case.md |
| C.21 | finite-left geometry | research (reassigned) | W21-finite-left-geometry.md |
| C.22 | action on atoms | research | W22-action-on-atoms.md |
| C.23 | detected output to licensed fold | research | W23-detected-output-fold.md |
| C.24 | point agreement vs off-range extension | cross-audit (reassigned) | W24-point-gap-audit.md |
| D.25 | moving conductor | research | W25-moving-conductor.md |
| D.26 | signed anti-restriction | cross-audit | W26-anti-restriction-audit.md |
| D.27 | node bank | cross-audit | W27-node-bank-audit.md |
| D.28 | orientation signs | cross-audit | W28-orientation-audit.md |
| D.29 | nonsplit incidence | cross-audit | W29-nonsplit-audit.md |
| D.30 | hypersurface cokernel | cross-audit | W30-cokernel-audit.md |
| D.31 | lower-grade source trace | research + cross-check | W31-lower-grade-trace.md |
| D.32 | strongest construction vs blindness | test | W32-blindness-tests.md |
| E.33 | live seeds, empty fibres | research | W33-live-seeds.md |
| E.34 | monogenic and boundary grades | research | W34-monogenic-boundary.md |
| E.35 | formalize the bank lemma | Lean | GLMProposed/GLMUCW35.lean, W35-bank-lemma-lean.md |
| E.36 | formalize the probe lemma | Lean | GLMProposed/GLMUCW36.lean, W36-probe-lemma-lean.md |
| E.37 | wire into the universal signature | Lean | GLMProposed/GLMUCW37.lean, W37-wiring-lean.md |
| E.38 | circularity audit (both sessions) | audit | W38-circularity-final.md |
| E.39 | Lean, import registry, axiom checks | integrator | registrations in lakefile.toml and the workflow; verdicts read from CI |
| E.40 | independent reproduction, exact remaining statement | reproduction | W40-reproduction.md (follows) |

Shared note for DOT: `FOR-DOT.md`.

## Outcome in one paragraph

No route from either GLM session acquires a detector-visible native cycle on an arbitrary
original `X` without a supplied assumption (W38). The acceptance target at a chart is
equivalent to the owner's chart-level Hodge statement (kernel-checked on CI in
`GLMProposed/GLMJanAcceptance.lean` and `GLMS37W02.lean`). The exceptional push is a carrier
of an existing nonzero read and never a source of one. The constant-output letter that would
escape Astra's trap is not blocked by the finite-left geometry but by the trap itself: licence
is a property of the pair (functional, output). The remaining statement is the chart Hodge
statement in detector form, which the owner's own ledger calls the Hodge conjecture.
