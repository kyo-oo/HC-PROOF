# Wave 19 Round Record

## Lane 17-a repair rounds 6-8: CI-GREEN (run 48997105101 at 54c3842) — THE SPHERE BRIDGE IS CERTIFIED

**Branch:** integration/gst-hodge-proof-spine.
**Repair rounds:** f0c4ef5 (round 6, 13 errors -> 6), 55b766b (round 7,
6 -> 1), 54c3842 (round 8, 1 -> 0).
**GREEN: run 48997105101 at 54c3842** — all 14 workflow steps green,
9147 spine jobs, zero error, zero sorryAx, every axiom receipt
[propext, Classical.choice, Quot.sound].

* **The three strikes.**  Rounds 6-8 closed the five-round red streak in
  three strikes: 13 errors -> 6 (round 6, f0c4ef5: explicit rfl at the
  coordToSphere none-branch iota, goal-side habsdiv + linarith, hconv
  direction inverted to forward, the 869 beta-redex replaced by the
  exact h3.symm.trans congrFun chain, the 1013 zero-collision
  restructured into the hid/hB/hC chain so the cross-family zero
  meeting runs inside exact map_zero's default-transparency
  unification), then 6 -> 1 (round 7, 55b766b: the five if_pos/if_neg
  sites cured by the corpus show-from recipe), then 1 -> 0 (round 8,
  54c3842: the strict-positivity slot inside hle's div_le_div_iff₀
  replaced by the explicit hDENpos built from mul_self_nonneg +
  linarith).
* **CERTIFIED CONTENT: the projective line-sphere bridge** — two mutually
  inverse continuous maps between the honest analytification of
  projectiveWorld 1 and the corpus unit 2-sphere (cone-option
  roundtrips, forward continuity via the stereographic lift with the
  pole epsilon-delta and the tube argument at the inverse), the
  cohomology transfer (mutually inverse linear maps at every degree,
  plConePullback_comp_pushback + plConePushback_comp_pullback),
  exists_nonzero_ambient_line_class (THE FIRST UNCONDITIONAL NONZERO
  POSITIVE-DEGREE COHOMOLOGY CLASS AT ANY POSITIVE-DIMENSIONAL AMBIENT
  PROJECTIVE WORLD), and exists_live_ambient_line_chart (A LIVE AMBIENT
  LINE CHART DATUM EXISTS, UNCONDITIONALLY — the wave-18-a per-weight
  liveness debt at n=1 is discharged at weight 1 by the transferred
  class).
* **ERA-SCAR 1 (the branch-type-reconstruction disease).**  An ite whose
  declared type is a FOLDED semireducible def (projectiveCone n) and
  whose branches are anonymous constructors reconstructs each branch's
  type to the UNFOLDED Subtype; rw's kabstract runs at instances
  transparency and cannot unfold the def to reconcile them, so
  rw [def, if_pos/if_neg h] and split BOTH die ("has type {x // x != 0}
  but is expected to have type projectiveCone 1").  THE CURE: the corpus
  show-from recipe (GSTQuadricSmoothness:420-423,
  GSTQuadricPointsGateDischarge:380-386, the InverseA/B stale-Decidable
  law): rw [show def-app = branch-form from if_pos/if_neg h] — the
  branch check runs in the from-elaboration's DEFAULT-transparency
  unification and the rw pattern is the plain def application.  Spelling
  the branch as the optToConePt section (defeq by iota + proof
  irrelevance) avoids by-block retyping.
* **ERA-SCAR 2 (positivity square blindness at this pin).**  The pin's
  positivity core does not detect an anonymous self-mul (Complex.re t *
  Complex.re t) as a square — strict positivity of re*re + im*im + 1
  needs an explicit mul_self_nonneg pair + linarith (the +1 supplies the
  strictness).
* **Era-scar 3 (session-level).**  The sandbox's main-session tool
  infrastructure can die mid-session while Task-tool subagent shells keep
  working — route all shell/file operations through subagents when that
  happens; the remote (54c3842) is always the truth.
* **Named next strikes:** the honest P^(n-p) fundamental classes at
  general (n,p) (generalizing the n=1 transferred class), the Betti
  hrank rows, the rank >= 2 non-scalar letter front, C-1 fiber
  finiteness at arbitrary V.
