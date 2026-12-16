# STRIKES 133-134 — THE SEEDS REPAIR BATTLE + THE PRIMALITY KEYSTONE (WAVE 3 OPENS)

BOSS's standing order: complete the proof — the farm, the corpus, the new
mathematics. Executed: the seeds module's CI repair battle (strike 133, seven
pushes) + the truncation-tower keystone's first slice (strike 134, the
hyperbolic primality module opened).

## STRIKE 133 — GSTQuadricSeeds.lean: the 15-seam first push → the one-theorem repair war

The first push's 15 seams (run 47027227811 at `543ff40a`) fell to three repair
families (repair 1, `3bc11484`): the NAMESPACE LAW (`open
GSTGeometricRealizationStage2D` — `codimensionCycles`'s home; the FLPA mirror
at :59 — an unopened namespace becomes an autoImplicit phantom), the GREEN
TEMPLATES mirrored exactly (the involution twin's `map_sum` BEFORE the sum
congr; the FLPA `ker_blockProjAt` twin's `ht'` defeq bridge; the double-`show`
route through `Ideal.span_le`'s coe membership; the mem-iff show's element
was the retraction's VALUE — backwards membership), and the `ne_zero`
signature (`codimensionPointCycle_ne_zero` takes ONE explicit argument).

THE INDEPENDENCE WAR (six pushes on one theorem, runs 47050265115 through
47064465310): the module's last theorem — the two ruling seeds' linear
independence — consumed the sorry-cascade region. The elaborator laws learned
in blood:

* **THE IMPLICIT-TRANSPARENCY LAW** (repair 2, `750e849b`): `rw`'s keyed
  matching runs at implicit transparency, where `quadricWorld` (semireducible)
  does not unfold — the presentation map, the `CompactSpace` letI, and the
  point application ALL had to move to the `(quadricWorld m).X` world
  spelling, where the seed's type matches the map's domain syntactically.
* **THE THIRD-EYE VERDICT** (repair 3, `62d46c51`): the Finsupp-presentation
  congruence route fought simp-lemma instance battles the corpus never fought;
  the corpus's own green twin `independent_of_pair_readings`
  (GSTQuadricClassScaffold:289, the GATE-B engine) reads coefficients through
  LINEAR FUNCTIONALS — the independence rebuilt on the twin (the scaffold
  import + lane paths entry added).
* **THE WRONG-COMP LAW** (repair 4, `b66cb620`): `LinearMap.comp_apply` is
  stated for the SEMILINEAR comp (`∘ₛₗ`); the goal carries the plain `∘ₗ`.
  One defeq-`show` straight to the applied reading replaces the comp-rw
  entirely (the comp + lapply coes unfold by delta at default transparency).
* **THE POINT-SPELLING LAW** (repairs 5-6): world-spelled point twins
  (subtype intros at `(quadricWorld m).X`) die at the exact-unifier against
  scheme-spelled lemma conclusions; and the `LinearMap.mk` route's field-level
  `Finsupp.add_apply`/`smul_apply` rws die on the `RingHom.id ℚ`-decorated
  smul instances.
* **THE ASCRIPTION LAW + THE COMPOSITE** (repair 7, `630efce9`): the merge —
  the comp route (Mathlib proves comp's own linearity — zero field proofs),
  the repair-4 defeq-shows (which pass on the comp), and hcompA/hcompB's RHS
  single ASCRIBED at the world-Finsupp
  (`FiniteCodimensionPresentation (quadricWorld m).X m`), forcing the
  single's α to the world spelling so the rw-substituted goal stays
  type-correct at implicit transparency. Every layer's spelling aligned.
  VERDICT PENDING (CI burning at push time).

## STRIKE 134 — GSTHyperbolicPrimality.lean: the truncation tower's keystone opens

THE SYNTHESIS ANALYSIS (this round's new mathematics map): the gate input
`(Z : ∀ p, codimensionCycles (quadricWorld m).X p)` with `hZne` (nonvanishing
at every `p ≤ 2m`, `p ≠ m`) hangs on ONE keystone — **the hyperbolic form's
primality**:

* For `p > m`: the LINEAR sections (killing `p+1` tail variables) are
  ℙ^{2m-p}'s inside the quadric — prime linear-subspace ideals (easy).
* For `p < m`: the codimension-p sections are cones over the sub-quadrics
  `Q_{2(m-p)}` with vertex — prime iff the restricted (≥ 2-pair) hyperbolic
  form is irreducible — THE KEYSTONE.
* For `p = m`: the seeds' Z_A/Z_B (strike 133).

THE PRIMALITY ROUTE (designed): `quadricForm m` irreducible (a degree-2 form
over ℂ factors only into linear forms; the NO-SQUARES LAW forces the factors'
coefficient supports onto disjoint index sets; the SECOND-PAIR CONTRADICTION
reads 0 = 1) → prime element (UFD: irreducible ↔ prime) → prime ideal
(`Ideal.span_singleton_prime`).

SLICE 1 PUSHED (`77483880`): §0 the paired exponents (`quadPairExp` — the
head/tail bounds, the pair distinctness, THE INJECTIVITY (the head is
recovered as the ≤-m support point of the 2-point reading), the degree-two
sum) + the lane `gst-hyperbolic-primality.yml` + the
`GSTHyperbolicPrimalityLib` lakefile entry. DRAFT-NOT-COMPILED — the
coefficient bookkeeping (§1: the paired coefficient 1, the unpaired 0, the
total degree 2) and the irreducibility battle (§2-§4: the linear decomposition,
the antidiagonal product coefficients, the kill) continue in the successor
slices.

## THE FARM CASUALTY

The sub-agent dispatches this round FAILED at the infrastructure level (context
deadlines) AND the dead agents DESTRUCTIVELY overwrote both local clones (the
main clone's git history was replaced by a foreign repository — the remote
was safe; the main clone was rebuilt from the branch tip). LAW RECORDED: no
sub-agents on this machine until the infrastructure is trusted; the commander
forges alone.

## STATE

* ML-2 GREEN (`060ee7f`, run 47040791825) — the sector's generic engine.
* W-links GREEN (`9114125`) — the GATE-W support.
* STRIKE 133 (seeds): repair 7 pushed (`630efce9`), CI verdict pending.
* STRIKE 134 (primality): slice 1 pushed (`77483880`), CI verdict pending.
* NEXT: the seeds verdict → the record updates; the primality §1 (the
  coefficient bookkeeping) → §2-§4 (the irreducibility battle) → the tower
  module (GSTQuadricTruncationTower) → the Z-family assembly → GATE A's
  honest space → the three-gate convergence on `quadric_world_hodge_closure`.
