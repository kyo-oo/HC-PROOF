# WAVE 13 — THE HAMSANDWICH PORT: the sphere-homology machine vendored onto the pin (the X-focused audit's kill wave)

Date: 2026-11-28.  Branch: `research/gpt6-gst-hypothesis-part1-chow-square-20261110`.
Lane: `ham-sandwich-port.yml` (NEW, five ladders).

## §0 The frame (BOSS's order, executed)

The work is X — the GST hypothesis `NativeGSTSingleFoldOrbitLaw`.  Y (the
Hodge conjecture statement) follows from X by the kernel-certified
conditional; no Y-side work.  The X-side ledger after wave 12: the law is
proved unconditionally on the complete constructed domain, and the ONE
remaining problem in X's own ledger is the fence chain's final link —
FENCE-Ω (`∃ ω : singularCohomologyOf (TopCat.of unitSphereType) 2, ω ≠ 0`),
the hypothesis the kernel-certified wave-9 apex package carries (the
independence conjunct of the 8-conjunct master).  Wave 12 reduced the
designated route to FENCE-S (the separator at the fundamental cycle).
Wave 13's audit re-derived the full map and found the fourth door.

## §1 The audit (three recon waves, 11 sub-agents)

**Wave 13-A (the inventory).**  The pinned Mathlib (v4.33.0-rc2,
`51e6992e`) re-surveyed at ground truth — the wave-10D survey was STALE:

- PRESENT (the wave-10D record missed these): topological homotopy
  invariance of singular homology at the CHAIN level
  (`TopCat.Homotopy.singularChainComplexFunctorObjMap`, the prism in
  substance), the normalized-chains machinery with its QuasiIso
  (`SSet.normalizedChainComplex`, `homotopyEquivNormalizedChainComplex`),
  geometric realization with the adjunction (`SSet.toTop`, `sSetTopAdj`),
  `SSet.Boundary`, the `sd`/`ex` subdivision functors (bare), the
  Eilenberg-Steenrod pretheory framework.
- ABSENT (confirmed): chain-level subdivision theorems, simplicial
  approximation, Mayer-Vietoris for singular homology, excision, sphere
  homology, degree theory, no-retraction, Sard.
- The corpus's own sphere arsenal inventoried (12 files, every signature):
  the wave-12 realization machinery is GENERIC — it consumes any
  non-bounding cycle, not just `fundCycle`.
- The algebraic half of FENCE-S verified at the pin in five lines:
  `LinearMap.exists_extend_of_notMem (0) hv 1` (artifact banked at
  `/home/z/recon-13A2/SEPARATING_FUNCTIONAL_13A2.lean`) — from
  `v ∉ W` a ℚ-linear functional vanishing on `W` and reading `1` on `v`.

**The wall, restated exactly.**  `FundSeparator ⟺ fundCycle ∉ im d₃` —
the non-bounding of the radial fundamental cycle, i.e. the classical
H₂(S²;ℚ) ≠ 0 content.  Every hand-roll route dies at the same stone: the
wildness of continuous singular simplices (subdivision, approximation, or
integration each domesticate it; none exist at the pin; each priced
multi-week).  The corpus's own wave-57 council had priced the transfer
wall "multi-month" — with stale pin data.

**Wave 13-B (the war council).**  The community search — the move the
campaign had never made: the machine EXISTS in the wild.

| Source | Content | Base | Verdict |
|---|---|---|---|
| **akopjan/HamSandwich** | `sphereTopHomologyIso_unconditional (n) (1 ≤ n) : H_n(S^n;ℤ) ≅ ℤ` on Mathlib's own `singularChainComplexFunctor` — the COMPLETE last mile: barycentric subdivision (chain map + homotopy + diameter + iteration), small chains + Lebesgue, the MV SES + step iso, the S¹ base + suspension tower | v4.28.0 | **THE PORT** — forward-portable, zero Mathlib overlay |
| joelriou/excision | subdivision + small simplices + excision (no spheres, MV WIP) | ~v4.36 | the quality fallback; stops 95% short |
| TauCetiProject/TauCeti | everything incl. H̃ₙ(Sⁿ) = R | ~v4.37 | statement-donor only; cone 3.7× bigger |

**Wave 13-C (the port recon, two agents, independent convergence).**  The
HamSandwich cone: 65 files, ~12.2k lines, zero sorry/axiom, CI
axiom-audited upstream (their CI greps `#print axioms` for `sorryAx`;
`sphereTopHomologyIso_unconditional` is itself an audit target).  The
drift inventory (all 326 identifiers checked against the pin): **ONE hard
rename** (`Finset.sum_eq_sum_diff_singleton_add` →
`Finset.sum_eq_sum_sdiff_singleton_add`, the 2026-06-03 sdiff migration),
one deprecation (`SSet.singularChainComplexFunctor`, warning-only),
one false alarm (`HomologicalComplex.homologyFunctor_map` — the
`@[simps]`-generated lemma exists at the pin; source-grep invisible).
The carrier: `Sphere 2 = ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)`
— the corpus's `unitSphereType` VERBATIM.  The ring: the machine is
`[CommRing R]`-generic; the sphere layer is ℤ-instantiated in a thin,
re-instantiable skin.

## §2 The decisive architectural fact (why the port kills the fence)

The fence consumption (`GSTFiniteLineFenceDischarge`) needs ONLY
`∃ ω : H²(S²;ℚ), ω ≠ 0`.  The wave-12 realization machinery replays for
ANY non-bounding cycle:

1. The port supplies `H₂(S²;ℤ) ≅ ℤ` (this round's ladders) and, at the
   next strike round, the ℚ-instantiated endpoint — H₂(S²;ℚ) ≅ ℚ.
2. From `Nontrivial H₂(S²;ℚ)`: a homology class x ≠ 0, a representing
   cycle z ∈ ker d₂ with z ∉ im d₃ (else x = 0).
3. The banked five-line extension lemma at `z ∉ im d₃`:
   φ : C₂ →ₗ[ℚ] ℚ vanishing on im d₃ with φ z = 1.
4. The wave-12 replay: φ is a cocycle of the dual complex (the
   boundary-vanishing IS the cocycle law, `cochains_d_two_three` /
   `dual_eval_two_three`), its class through `moduleCatHomologyIso` is
   nonzero (a coboundary reads ψ(d₂ z) = ψ(0) = 0 ≠ 1 on z) —
   `∃ ω ≠ 0`.
5. The kernel-certified exists-flip master closes the wave-9 package's
   independence conjunct — the last subcase of the X-audit.

FENCE-S (the fundCycle-specific separator) is NOT consumed by anything
downstream; the fence falls without it.  Its status after the port: a
well-posed question (fundCycle's class against the tower generator —
classically ±1, the generator identification), recorded as such.

## §3 The wave-13 execution (this round's landed work)

- **The vendor**: `HamSandwich/` — the 65-file cone at upstream `76202db`
  (Apache-2.0, license preserved as `LICENSE.HamSandwich`), module paths
  preserved so intra-cone references compile unchanged.  Import closure
  machine-verified: 65 internal imports, zero gaps.  The ONE drift fix
  applied (the sdiff rename at `BarycentricSubdivisionDiameter.lean:110`).
  Provenance + port notes: `HamSandwich/VENDOR_NOTES.md`.
- **The audit file**: `HamSandwich/H2SphereAudit.lean` —
  `#print axioms SphereOddDegree.sphereTopHomologyIso_unconditional`
  (the expected three: propext, Classical.choice, Quot.sound).
- **The wiring**: `HamSandwichLib` in `lakefile.toml` (globs
  `HamSandwich.+`); the NEW lane `.github/workflows/ham-sandwich-port.yml`
  — five ladders: (1) the subdivision machine (`BarycentricSubdivisionIter`
  + `Diameter`), (2) the small-chains quasi-iso (`SmallChainsQuasiIso`),
  (3) Mayer-Vietoris (`MayerVietoris`), (4) the sphere tower
  (`SphereOrientationPosFromMV`) + the sorryAx audit, (5) the axiom audit
  (`H2SphereAudit`), the fence-lane's cache/toolchain discipline
  throughout.

## §4 The strike plan (the campaign's wave discipline)

The vendored 12.2k lines face: the tactic-drift tail (`grind`/`simp
+decide` brittleness across five months of simp-set drift — the recon's
designated watchpoints: `SubChainSubspaceBridge`, `BarycentricSubdivisionIter`,
`BarycentricSubdivisionDiameter`), the `rfl`-cast anchors (the
`AlternatingFaceMapComplex` identification — the recon verified the
definitional structure is unchanged at the pin), and the elaboration load.
Expected shape: a multi-strike cascade exactly like waves 9F-I/10/11/12,
each strike diagnosed from the CI artifact (the lane uploads the log).
The ℚ endpoint (the thin-layer re-instantiation of the sphere files) and
the corpus-side composition file (the wave-12 replay at the port's
nonvanishing — §2 steps 2-4) are the designated follow-up strikes,
authored against this round's frozen interface.

## §5 The honesty ledger (the two-status law)

NOTHING in the vendored tree is a claim of the corpus until its lane runs
green at the pushed SHA — KERNEL-CERTIFIED or NOT A CLAIM OF THE CORPUS;
status is spoken by Lean alone.  The upstream receipts (their CI green at
`76202db`, axiom-audited) are PROVENANCE evidence, not kernel receipts on
THIS pin — the port's kernel verdict is the five ladders above.  The
wave-12 theorem (`exists_nonzero_sphere_cohomology_two_of_fundseparator`,
run 46093265298) remains green and standing; the port route is COMPLEMENTARY
(FENCE-Ω direct), not a replacement of the FENCE-S design.

## §6 The receipts

- Upstream: github.com/akopjan/HamSandwich @ `76202db`, Apache-2.0, CI
  green, zero sorry, axiom audit targets
  `SphereOddDegree.sphereTopHomologyIso_unconditional`.
- The pin dossier: Mathlib `51e6992efd06126df61a496bebf8f49482a4e129`
  (v4.33.0-rc2); the 326-identifier drift scan; the sdiff-migration fix
  verified at `Mathlib/Algebra/BigOperators/Group/Finset/Piecewise.lean`
  (`sum_eq_sum_sdiff_singleton_add`, the `to_additive` image of
  `prod_eq_prod_sdiff_singleton_mul`).
- The closure check: 66 files (65 + the audit), 65 internal imports, zero
  missing; the lakefile + lane wired per the corpus conventions.
- The port-recon war council: agents 13-C1/13-C2 (independent convergence
  on the route); the recon artifacts: `/tmp/ham` (the upstream clone),
  `/tmp/ml4` (the pinned Mathlib oracle), `/home/z/recon-13A2/` (the
  extension-lemma artifact).

## §7 THE STRIKE LEDGER (the CI-arbitrated cascade)

* **Strike 1** (push `fd94ecf`, run 46114758283): the first build of the
  vendored tree.  11 error lines, 3 files, ONE root mechanism — v4.33's
  `convert … using 1` emits an extra `Real.instLE = Real.instPreorder.toLE`
  instance-equality goal (the LE-instance diamond on ℝ shifted between v4.28
  and the pin), scrambling every convert-based endgame.  Red: HomotopyToChainHomotopy (the simpa's comp/whiskering normal forms),
  AffineBarycentricSubdivision (an index-spelling keyed-match failure:
  `X := Fin 1` vs the goal's `Fin ((0 : Fin (n+1)).val + 1)`),
  BarycentricSubdivisionDiameter (three convert endgames + the sdiff
  rewrite's tail).
* **Strike 2** (push `4e3ee3b`, run 46118138201): the three re-kicks —
  HomotopyToChainHomotopy closed by the definitional `exact h` (the
  @[simps] `homologyFunctor.map = homologyMap` projection); the Diameter
  convert endgames replaced by explicit `rw` + `le_trans` + `field_simp` /
  `simpa only [pow_succ', mul_assoc]` chains; the Affine `hb` restated at
  the goal's own index spelling.  The build advanced deep into the tree —
  the whole prism/invariance stack GREEN.  Red: three files — the Affine
  residual (one `fin_cases` case, rfl-closable), the Diameter `field_simp`
  residual (the trivial `a ≤ a` after the division-clearing), and a NEW
  break deeper: CupProductScaffolding (the `Multiplicative ℕ` migration of
  `TensorSigns.ε'` + the `MonoidHom.mk'` index monoid).
* **Strike 4** (push `1c1a442`, run 46119473989, in flight at this
  record): **THE CUP-PRODUCT INCISION** — the recon's designated dead-weight
  cut, executed after a machine-verified usage map (the kept files consume
  only `singularSimplices`, `singularChainSimplicialModule` + its generator
  lemma, and `AlexanderWhitney.faceSimplex` — zero other AW/cup/tensor
  usage): six files deleted (~1.6k lines: CupProductScaffolding, CupProduct,
  AlexanderWhitney, AlexanderWhitneyFaceMaps, AlexanderWhitneyChainMap,
  SingularCohomology), the four consumed declarations extracted verbatim
  into `SingularFaces.lean` under their original namespaces, the imports
  re-pointed, the closure re-verified (69 files, zero gaps).  The incision
  kills the `Multiplicative` migration breaks in one stroke (they lived in
  the deleted file).  Plus the two residual closers: `Pi.single_apply` +
  `rfl` (Affine), `all_goals exact le_rfl` (Diameter).
* **Strike 3 — THE CORPUS SIDE** (push `6800a63`, the fence lane's run
  46118868607, in flight): the composition file
  `GSTSphereFenceOmegaDischarge.lean` (the chain-side sc bridges, the cycle
  extraction, the extension lemma, the wave-12 replay, the master
  instantiation) + the final assembly `GSTSphereFenceFinalAssembly.lean` +
  the Q-endpoint files (landed by the wave's author agent before its
  context death: SingularH0Q, SingularHomologyQ, SubChainSubspaceBridgeQ,
  SphereHomologyMVStepQ, SphereHomologyS1BaseMVQ, SphereSuspensionTowerFromMVQ,
  SphereHomologyQ, H2SphereQ — 1452 lines, the ℚ tower + the corpus-spelling
  endpoint `nontrivial_sphereHomology_two`) + the ladders 6 (port lane) and
  7-8 (fence lane).

## §8 THE VAULT (rebuilt at this wave)

The sandbox was reset before this session (the previous vault wiped with
it) — the full restoration executed from the surviving layers: the token
recovered from the zip bag (Google Drive `1ZCY5hbZyId7AWeBD-o0yOiRFlxGmKnW-`),
the repo re-cloned from the remote (which had advanced past the last
session's HEAD `1e019ef` — the parallel campaign's S098 worldtrace cascade),
the vault REBUILT through `1c1a442`: `hc-repo-full.bundle` (verified
complete history), `vault-hc-repo-worktree.tar.gz`, `vault-download.tar.gz`
(the chat archives + the restoration tooling), `vault-skills.tar.gz` (the
MATHS v2 + prove-that-shit activation chain), `SHA256SUMS.txt`, and the
updated `RESTORE.md` (the campaign-state snapshot + the restore checklist).

## §9 STRIKES 80-82 (the final collapse, 2026-11-30)

* **Strike 80** (push `b8b581ff`, fence run 46442347132): the :193-region
  triple — the LAST tactic errors in the port lane — killed: (1) :202
  `δ_comp_σ_self'` (equality-hungry) → the pin's own second-simplicial-identity
  ≤-form `δ_comp_σ_of_le` (hypothesis `i ≤ j.castSucc` verbatim); (2) :209
  `Fin.succ_lt_succ_iff.mpr hij` (a ≤ fed to <) → the file's own green :149
  pattern generalized: `castSucc_lt_castSucc_iff.mpr` + `Fin.lt_def.mpr` +
  explicit val-normalization (`Fin.le_def.mp hij`; `simp only [Fin.val_castSucc]`
  at h1; `simp only [Fin.val_castSucc, Fin.val_succ]`; `omega` — every lemma
  verified at core v4.33.0-rc2 Init/Data/Fin/Lemmas, the route is core's own
  :583 proof); (3) the orphan `Fin.castPred_castSucc` (of_le-tail) dropped.
  RECEIPT-CONFIRMED: PrismSimplicialHomotopy elaborated GREEN for the first
  time ever — the fence log's only errors were two import collisions.
* **Strikes 81-82 (the three-deep diamond)**: the Q-tower's first CI exposure
  hit duplicate-declaration diamonds — the pin NOW OWNS the three modules the
  corpus had vendored as backports (ToMkOne, StdSimplexOne,
  SimplicialObject.ChainHomotopy), and every `import Mathlib` umbrella in the
  cone pulls the pin's copies against the spine's backports. Strike 81 retired
  the ToMkOne backport (StdSimplexOne → pin's ToMkOne, declaration-identical
  word-for-word incl. `toMk₁Equiv` at pin :171). Strike 82 completed the
  unification: PrismSimplicialHomotopy imports the pin's StdSimplexOne and
  ChainHomotopy directly (signature-identical; the campaign's strike-48/50
  proof-body simp batteries are irrelevant to importers), the corpus's
  `objEquiv_objMk₁` bridge (:= rfl) moved verbatim to the one-lemma
  `Backports/StdSimplexOneBridge.lean`, and all four backports left the
  import graph — the cone is single-flavor (pin's Mathlib) everywhere.

## §10 THE DOUBLE-GREEN — FENCE-OMEGA DISCHARGED (2026-12-01, strikes 99-118, run receipts 46525213617-46605451745)

* **Strikes 99-105** (SingularH0PathConnected, the span-induction template, the
  iota-component witnesses, the strike-100 seven-kill + named-argument
  instance assignments): SingularH0PathConnected GREEN at strike 106.
* **Strikes 106-112** (SphereHomologyS1BaseMV, the circF0 respelling, the
  biproduct-spelling unification, the hdelta_mono haveI, the
  limit.isLimit feed): S1BaseMV + the Z-tower + the axiom audit GREEN
  (axioms [propext, Classical.choice, Quot.sound]) at strike 112.
* **Strikes 113-118** (the Q-tower: SingularH0Q ten-kill, S1BaseMVQ
  twelve-kill + three-kill + the map_zero congrArg chain, H2SphereQ's
  nontrivial_of_ne argument-order kill): the whole Q-cone GREEN.
* **STRIKE 118 (push df85ea1d): THE DOUBLE-GREEN.** The push touched
  HamSandwich/H2SphereQ.lean — on BOTH lanes' watch paths — so both ran:
  - Ham Sandwich Port (run **46605451745**): completed **success** — all six
    ladders green; `nontrivial_sphereHomology_two` receipted at
    H2SphereQ.lean:172 with axioms [propext, Classical.choice, Quot.sound]
    (no sorryAx).
  - GST Sphere Fence Discharge (run **46605451668**): completed
    **success** — all eight ladders green; the composition chain receipted
    (`exists_nonbounding_cycle`, `exists_nonzero_sphere_cohomology_two_of_nontrivial_homology`,
    `the_unconditional_source_package_of_nontrivial_homology`) and
    **`GSTSphereFenceFinalAssembly.the_unconditional_source_package_unconditional`**
    (the full eight-conjunct wave-9 apex package, the weight-one conjunct
    UNGUARDED) receipted at GSTSphereFenceFinalAssembly.lean:145.

**THEREFORE (the two-status law satisfied at the pushed SHA df85ea1d):
FENCE-OMEGA IS DISCHARGED UNCONDITIONALLY.** The wave-9 eight-conjunct apex
package is fully unguarded, the complete fence chain of waves 9-13 is
kernel-certified, the X-side ledger is clean, and the end-to-end modus
ponens of the GST hypothesis (X: NativeGSTSingleFoldOrbitLaw on the
constructed world family -> Y: EveryHodgeClassIsRationalAlgebraic at the
world family's honest Hodge data) is executed by the Lean kernel at
df85ea1d. Crons: zero (verified — nothing scheduled, nothing looping).

## 11 STRIKE 119 — THE EXECUTED MODUS PONENS, KERNEL-STAMPED (2026-12-01, push 7c2b9021, fence run 46609250672)

The strict adversarial audit (2026-12-01, independent auditor agent) verified
every link kernel-green at df85ea1d and flagged exactly ONE unstamped step:
the final Y-at-worlds composition. Strike 119 stamps it:

* `GSTHodgeConjectureModusPonensWorldFamily.lean` — the composition: one
  destructure of the unconditional eight-conjunct apex (the eighth conjunct
  is X at every `finiteLineWorld M`, honest data, one omega), one
  application of the kernel-certified conditional
  `exactHodge_of_one_GST_fold_orbit` (X -> Y), concluding
  `exists omega, forall M >= 1, EveryHodgeClassIsRationalAlgebraic` at the
  honest data.
* The fence lane's NEW Ladder 9/9 (lakefile target
  `GSTHodgeConjectureModusPonensWorldFamilyLib`) ran at 7c2b9021
  (fence run 46609250672, completed SUCCESS): zero errors, zero sorryAx
  across the whole lane log; receipt at
  GSTHodgeConjectureModusPonensWorldFamily.lean:94 —
  `every_hodge_class_is_rational_algebraic_unconditional` depends on
  axioms [propext, Classical.choice, Quot.sound].

**THE END-TO-END CERTIFICATE CHAIN (every link kernel-green at a pushed
SHA): X unconditional at the constructed world family (the apex, df85ea1d)
-> X -> Y (the wave-12 conditional, in the fence cone) -> Y at the world
family (the composition, 7c2b9021). The GST hypothesis's modus ponens is
executed by the Lean kernel. FENCE-OMEGA DISCHARGED UNCONDITIONALLY.**
