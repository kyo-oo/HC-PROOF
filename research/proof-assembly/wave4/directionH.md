# DIRECTION H — INDEPENDENT BREAKTHROUGH INVESTIGATION (Wave 4, math)

Task 3-f. Disposition: free radical — no loyalty to any prior route. Target: find what
nobody has looked for, across ten fronts F1–F10, in the GST Universal Hypothesis farm
(repo `/home/z/my-project/hc-repo`, 945 root `.lean` files, Lean 4.33 + Mathlib, CI-green
tip `integration/gst-hodge-proof-spine`). Sources read in full before any verdict:
`campaign/WAVE1_SYNTHESIS.md`, `campaign/WAVE2_SYNTHESIS.md`, the four committed wave-3
modules (lakefile `GSTHodgeProofSpineLib` roots: `GSTHodgeProofSpine`, `GSTHodgeProofTransport`,
`GSTHodgeProofScope`, `GSTOrbitTrapFirewall`, `GSTHypothesisBBHSAssembler`,
`GSTDegenerateFamilyRefutation`, `GSTCrossWorldCertificateTransfer`), and the load-bearing
corpus files cited below. Method: full-corpus greps (identifier inventories, constructor
scans, atlas cross-checks) + direct reads. Every claim carries a file:line receipt.

## §0 EXECUTIVE VERDICT

The farm's three-wall verdict is CONFIRMED AIRTIGHT — no fourth wall, no bypass found.
The honest universal `G2` is exactly the Hodge conjecture on the stratum
`{(V,p) : h^{p,p}(V) ≥ 2}`; the law is FREE on the complementary stratum
`{p = 0} ∪ {h^{p,p} = 0} ∪ {h^{p,p} = 1}` (dead/monogenic/Vandermonde). The single most
promising UNEXPLOITED route is committable now with green machinery: **the Wave-2 §D2/§D3
pair (weight-0 component-Vandermonde discharge + empty-chart law) — never drafted, never
committed — plus its two corollaries: the total zero-dimensional discharge (gate form) and
the chart stratification theorem.** The cross-world transfer machine (F4) currently buys
NOTHING: zero instantiated edges in the entire corpus.

## §1 F1 — classes where fiber = algebraic holds trivially, beyond the kills list

**Finding.** The WAVE1 §2 kills list is per-family; two per-CHART strata are outside it:

(a) **The weight-0 stratum (all V).** For honest point-pinned data every class of `H⁰` is
the class of a 0-cycle (points exist on every component; degree-zero cohomology is the
function space on path components, `GSTComponentCohomologyZero.lean:492`
`componentCohomologyZeroEquiv`). Cyclicity is supplied by component-diagonal letters with
distinct rational weights + the Vandermonde invertibility — the Wave-2 §D2 specification.
Anchors verified on disk: `codimensionZeroPointFinset`, `codimensionZeroFundamentalCycle`
(used at `GSTClassicalHodgeNativeMassBridgeAudit.lean:163`, `GSTClassicalHodgeDegreeCertifiedFrontier.lean:141,179`);
Mathlib `Matrix.det_vandermonde`; the Hankel/matrix-inverse pattern
`GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean:124-138,200`.
**No draft or commit exists** (grep: `weight_zero_cyclic`, `GSTWeightZeroUniversalDischarge`,
`GSTEmptyChartLaw` — zero hits in the whole repo; only research notes).

(b) **The `h^{p,p} ≤ 1` stratum.** The dead-or-monogenic engine
(`GSTNativeSingleFoldOrbitLawLanding.lean:227,241`) is unconditional for EVERY family; a
live chart of fiber-rank 1 is discharged the moment one genuine cycle has a nonzero class
there (empty word + that seed; `isKrylovCyclic_of_monogenic` :208-218). Mathematically the
witness is a hyperplane power (hard Lefschetz level); in-model the corpus supply is
`projectiveCutTower` (every weight, every V, `LefschetzTower:79-83`) but its NONZERO-class
certificate is only the abstract unwired `all_hyperplane_sources_of_top_intersection`
(WAVE1 §4) — so (b) commits as a gate-form engine (witness as hypothesis).
This stratum contains: all of `P^n`, all smooth projective curves (p=0 connected is
monogenic via the fundamental cycle; p=1 via a point), and every `(1,1)` chart of
hypersurfaces of dim ≥ 4 (Lefschetz).

**Verdict F1: YES — two chart strata outside the kills list; (a) is committable now, (b) as a gate.**

## §2 F2 — the pointGenerated total family

**Findings (receipts).** `pointGeneratedHodgeData H pt`
(`GSTCanonicalPointGeometryStage2G.lean:40-47`) KEEPS the base `H.analytification` and
`H.hodgeBigrading` and rebuilds only `cycleClass` from `pt`. `PointBettiClass`
(`GSTClassicalHodgeGeometricCycleClassPointRigidity.lean:48-50`) is
`CodimensionPoint V.X p → RationalSingularCohomology A (2p)` — a **completely free
function, zero in-model honesty constraint**. `cycleClass_ext_points` /`
suppliedCycleClass_eq_geometric` (:85-111) show the freedom is RELOCATED (values on
irreducible subvarieties determine the map), not reduced.
`pointGeneratedHodgeStatement_iff_actual_point_span` (:78-98): BBHS(pointGenerated) ⟺
`rational (p,p) ≤ span(point classes)` — the classical HC in subvariety-spanning form.

- **Total-izable?** Only as (total base family) × (total point supply). Both hit the F3
  wall; no total base family exists anywhere (WAVE1 §3, confirmed).
- **Weight-0 chart:** dischargeable NON-circularly — pin `pt 0` to the component-class
  basis via the `componentCohomologyZeroEquiv` machine; D2 supplies cyclicity. This is the
  only defensible honest win.
- **Positive weights:** route through BBHS = HC-spanning + operator supply. No honesty
  grading escapes it; any grading strong enough to win is itself HC.

**Verdict F2: wins only the weight-0 stratum honestly; total-ization blocked by F3; positive weights are exactly HC (circular).**

## §3 F3 — the analytification blocker

**Findings.** `AnalytificationData V` = `space : TopCat` + `pointsEquiv : ComplexPoint V ≃ space`
(`GSTGeometricRealizationStage2F.lean:60-63`) — ANY topology on the ℂ-points. Every honest
world hand-builds its topology (discrete for 0-dim; `sphereUnionSpace` for disjoint P¹s);
no genuine construction for arbitrary V exists (grep: no Analytification existence
theorem; Mathlib 4.33 has no GAGA, no scheme-topology comparison, nothing étale/singular).

**New substitute analyzed (the schematic-topology candidate):** pull back the Zariski
topology of `V.X` along the evaluation map `ComplexPoint V → V.X` — constructible for
EVERY V. It is honest in degree 0: path components = connected components (components of a
smooth variety are clopen in the induced topology, so no path crosses; classical paths
are continuous into the coarser topology since Zariski-closed sets are classically
closed) ⇒ `H⁰ = ℚ^{π₀}`, correct, via `componentCohomologyZeroEquiv`. At positive degrees
the singular theory is UNCONTROLLED: the singular complex strictly contains the classical
one (every classical simplex is continuous), giving no finite-rank guarantee and no
`(p,p)` pinning — it cannot carry the honest Hodge bigrading for `p ≥ 1`.

**Verdict F3: BLOCKED. No total-izing route; the induced-Zariski substitute is honest in degree 0 only; a genuine analytification functor is outside Mathlib 4.33 (out of reach in-round).**

## §4 F4 — cross-world transfer: what it actually buys

**Findings.** `SchemeExceptionalCenterRetract` / `SchemeProjectiveMiddleStabilization`
(`GSTUniversalChowRetractToTarget.lean:897,1036`; 7–8 field laws each) appear in the ENTIRE
corpus in exactly TWO files (the defining file + the wave-3 transfer module); every
occurrence is the structure definition or a hypothesis binder. **No `def`/`instance` ever
constructs one** (verified by re-scanning the full-corpus grep capture; zero constructor
matches). The transfer theorems — `hodge_on_arbitrary_center_of_solved_blowup` (:983),
`arbitrary_variety_hodge_from_rational_middle_world` (:1128), wave-3
`hodgeAtWeight_of_middle_cyclic_certificate` — are conditional reductions; the file's own
words: "an EQUIVALENT REDUCTION, not a proof" (:1018-1020), "independent geometric
obligations" (:889-891).

**Transfer graph:** nodes = worlds; an edge `X ← M` (payload: every rational (p,p) class
on X is a native cycle class on X) exists iff `∃ E(X,Y), ∃ S(Y,M)` — **edge count = 0**.
To gain worlds one needs solved M-worlds carrying E/S; no solved world has them, and even
with edges the transfer is strength-preserving (algebraicity on X ⟺ algebraicity of the
stabilized middle class on M).

**Verdict F4: the transfer currently buys NOTHING — empty graph; the geometric instantiation (exceptional Gysin + projective pushforward satisfying the field laws) is a heavy separate campaign, not a free route.**

## §5 F5 — exact boundary of the degenerate refutation

**Findings.** The committed engine `not_GSTHypothesis_of_zeroCycleClass_at_live_world`
(`GSTDegenerateFamilyRefutation.lean:233-245`) fires iff at SOME world V:
`zeroCycleClassData (data V) = data V` — iff the cycleClass field is literally the zero map
(structure eta, :132-134, `rfl`) — AND a nonzero rational Hodge class exists at some weight
there. Hence the exact survivor condition (negation): every world either carries a
somewhere-nonzero `cycleClass`, or has all fibers dead (where the law is free anyway,
Landing:227). Weakest total-family semantic condition excluding the degenerate witness:
**"no world with a live fiber carries the all-zero cycleClass"** — totality is untouched
(pointGenerated with any nonzero pt satisfies it).

But surviving D1 ≠ provable: survivors face the orbit trap (WAVE2 §1) — at every live
weight the law needs `AlgebraicHodgeSubspace = fiber` + cyclic supply; dishonest
`spanBigrading` survivors fail there without the zero-map signature.

**Verdict F5: boundary exactly localized — refuted ⟺ (∃V: cycleClass ≡ 0 ∧ live fiber); survivors still face the orbit trap; the law's boundary is strictly wider than the refutation's.**

## §6 F6 — rank-1 / monogenic fibers: the law is free there

**Findings.** YES, unconditionally, for EVERY family: dead weights (Landing:227,
subsingleton ⇒ every certificate cyclic; free empty-word certificate
`GSTHodgeTriangularDischarge.lean:56-71`) and monogenic weights (Landing:241-261; chart
form `weight_of_spanning_native_seed`, `GSTHodgeWeilForwardOrbit.lean:120-136`). A live
rank-1 chart is monogenic iff some genuine cycle class is nonzero there — precisely that
chart's HC instance; otherwise the law FAILS (orbit trap: span ⊆ W = ⊥ ≠ ⊤).

**Quantification over all charts of honest data (dimension n):**
- FREE: `{p = 0}` (any π₀, via D2 Vandermonde — pending commit) ∪ `{p > n or h^{p,p}=0}`
  (dead) ∪ `{h^{p,p} = 1}` (monogenic; witness = hyperplane power at the honest level);
- OPEN CORE = `{1 ≤ p ≤ n : h^{p,p} ≥ 2}` — exactly the classical HC charts.

Examples: `P^n`, all curves, hypersurfaces of dim ≥ 4 at (1,1): zero core charts (law
free). Abelian `g ≥ 2`, K3, cubic fourfold middle: core = the HC-open charts.

**Verdict F6: confirmed; the honest open core is exactly the `h^{p,p} ≥ 2` stratum — "all charts" reduces to "all HC-nontrivial charts".**

## §7 F7 — the Weil fixture: new world families unchecked?

**Findings.** The fixture exists in GENERAL parameter form `forwardGraph_weight_discharge`
(`GSTHodgeWeilForwardOrbit.lean:41-77`: any `D,l,u,v ∈ ℚ` with `D≠0, l≠0, v≠0`,
`l²−ul−v≠0`; the frozen 625/25/−14/−625 instantiation has gap 1600≠0, `norm_num`-verified
in-file :156-160) plus the LAW-level assembler `gst_of_weil_middle_and_extremal_seeds`
(:166-179: one cyclic middle certificate at weight 2 + a spanning native seed at every
other weight). Its algebraic middle-block source is a SEPARATE input — the file discloses
it ("does not assert Floccari–Fu on arbitrary X", :139-140).

World scan: the only corpus worlds with a 3-channel middle structure are the quadric
worlds — already fully closed (Strike 128, all `m ≥ 1`, CI-green). Cubic-fourfold
machinery exists (`GSTCubicFourfoldPlanePrimitive`) but its middle `H⁴` has `h^{2,2}=21 ≠ 3`
— the fixture does not target it, and no world instance with the spectrum is built.
Capacity criteria (radix labels, `GeometryReturn:189`) were checked exactly where worlds
exist (quadrics).

**Verdict F7: NO new unchecked family exists; the unexploited piece is the (unindexed) law-level assembler — conditional on its algebraic source.**

## §8 F8 — total zero-dimensional discharge

**Findings.** NOT green. The "every family" form is FALSE in-model: `twelvePointWorld` is
0-dimensional and the committed D1 refutation lives exactly there
(`GSTDegenerateFamilyRefutation.lean:255-258`).
The honest form is assemblable but UNDRAFTED (grep: zero hits for the D2/D3 module names).
Components: D2 weight-0 (~80-120 lines; spec Wave-2 §D2 with N1 Vandermonde + N2
component-diagonal letters; anchors verified, §1 above); D3 empty/subsingleton (~20-30
lines; `finitePointCohomology_subsingleton` pattern).
CRITICAL GAP (new finding): D2's gates `Fintype (CodimensionPoint V.X 0)` + basis + pinning
cannot be discharged in general — **no `Fintype (ComplexPoint V)` / `Fintype (CodimensionPoint V)`
instance exists anywhere in the corpus** (grep-verified; all worlds are hand-built with
`Fin N` carriers) and no in-model "0-dim ⇒ finitely many ℂ-points" lemma exists (would
need Artinian/Noetherian scheme finiteness, unwired in Mathlib 4.33). So the total 0-dim
discharge is assemblable in GATE form (~50 lines over D2+D3), NOT gate-free.

**Verdict F8: gate-form assemblable now (first beyond-fixed-world 0-dim statement; current coverage is finitePointWorld N + twelvePointWorld only); gate-free form blocked by a genuine Mathlib gap, not by GST content.**

## §9 F9 — do blowup squares transfer the LAW itself?

**Findings.** NO. Full-inventory grep: no theorem anywhere concludes
`NativeGSTSingleFoldOrbitLaw` on X from the law on Y or M (see §10 list — it contains no
transfer). What transfers: payload algebraicity (wave-3 F1) and orbit SPANS (wave-3 F2,
`transferred_orbit_spans_center_fiber`). The transferred orbit vectors are cycle classes
of genuine X-cycles — but they are produced by the recovery MAPS, not by correspondences
ON X; a certificate on X requires realized letters on `X×X` with finite left fibers, and
correspondence pullback along `X → Y` / `X → M` has positive-dimensional fibers (WAVE1 §7
records this for stabilization; identical for the blowup host). The recovery composite is
not a correspondence; no cheap route exists.

**Verdict F9: the LAW does not cross blowup/excitation squares in this corpus — only classes and spans do; no transfer theorem exists and none is cheaply available.**

## §10 F10 — complete inventory of law-concluding theorems (the map's misses)

Complete list (full-corpus grep + atlas cross-check; all green at tip in their own lake
libs; none import-banned):

| # | Theorem | Site | Indexed before? |
|---|---------|------|-----------------|
| 1 | `finitePoint_law` (+ package) | `GSTFinitePointLawLanding.lean:421,488` | yes |
| 2 | `twelvePoint_law` (+ package) | `GSTTwelvePointLawLanding.lean:396,456` | yes |
| 3 | stash route: `native_GST_law_of_stashed_positive_weights'`, `positive_dimensional_live_core_law`, `positive_dimensional_live_weight_law`, `native_gst_unified_family_live_core_extension` | `GSTPositiveDimensionalLiveCoreLaw.lean:248,217`; `GSTPositiveDimensionalLiveWeightLaw.lean:299`; `GSTUnifiedNativeWorldFamilyLaw.lean:255` | partially (as LiveCoreKit:513) |
| 4 | `native_gst_single_fold_orbit_law_finiteLine` (all M ≥ 1; also :78 world form, gatefree :206) | `GSTFiniteLineGeneralMLaw.lean:962` etc. | yes (at :206) |
| 5 | `native_gst_single_fold_orbit_law_of_sphereUnion_gate` | `GSTPositiveDimensionalLawLanding.lean:495` | as pattern |
| 6 | `native_gst_unified_world_family_orbit_law` | `GSTUnifiedNativeWorldFamilyLaw.lean:139` | worlds known, law-level NOT |
| 7 | `gst_of_readouts` (surjective-readout transport seam; ACTIVE spine root) | `GSTHodgeProofTransport.lean:74` | **NO** |
| 8 | `gst_of_triangular` (triangular-frame route) | `GSTHodgeTriangularDischarge.lean:93` | **NO** |
| 9 | `native_gst_single_fold_orbit_law_of_subsingleton_weights` / `_dead_or_monogenic` | `GSTNativeSingleFoldOrbitLawLanding.lean:227,241` | yes |
| 10 | `gst_of_weil_middle_and_extremal_seeds` (law-level Weil assembler) | `GSTHodgeWeilForwardOrbit.lean:166` | **NO** |
| 11 | `native_gst_single_fold_orbit_law_of_dimension_ladder` + point/curve/surface/fourfold pattern closures | `GSTHigherDimensionalStressTest.lean:151-318` | **NO** |
| 12 | `native_gst_single_fold_orbit_law_complete` (+ consequences + package) | `GSTCompleteSingleFoldOrbitLaw.lean:300,317,331` | **NO** |

None is a missed discharge of a NEW world (all are conditional assemblers or
already-known worlds). The two with genuine unexploited value: **the dimension ladder**
(item 11: certs at `p ≤ d` + dead above `d` ⇒ full law, ANY V, ANY H — the cleanest
per-chart reduction engine) and **the Weil law-level assembler** (item 10). Both belong
in the next synthesis.

## §11 THE ROUTE

**Route H1 (recommended; committable; ~150 lines total over green machinery):**

1. Commit **D2** `GSTWeightZeroUniversalDischarge.lean` (weight-0 component-Vandermonde,
   gate style — statement frozen in Wave-2 §D2: `[Fintype (CodimensionPoint V.X 0)]`,
   basis `b`, pinning `hcl`; word = component-diagonal letters with distinct rational
   weights; seed = `codimensionZeroFundamentalCycle`; word_hodge/seed_hodge FREE by
   `rationalHodgeSubspace_eq_top_of_degree_zero`, `GSTFinitePointHodgeData.lean:460`).
2. Commit **D3** empty/subsingleton chart law (fold into D2's file; Landing:227 + empty
   word).
3. Corollary A — total zero-dimensional discharge (gate form): law at every weight of any
   0-dim world for honest point-pinned data (weights ≥ 1 dead by the honest grading or by
   gate; weight 0 by D2).
4. Corollary B — the STRATIFICATION THEOREM (pure glue: D2 + Landing:227/:241 + the
   dimension ladder `StressTest:151` for the dead-above-d bookkeeping): for honest data
   the law holds on `{p=0} ∪ {dead} ∪ {monogenic}`; hence for honest L2 data,
   `GSTHypothesis` ⟺ HC on the `h^{p,p} ≥ 2` stratum — the farm's honest open core,
   precisely delimited for the first time.

**Why this is the one.** Every other front is blocked in-model (F3 analytification
functor; F4/F9 geometric instantiation of E/S — heavy separate campaigns), circular (F2
positive weights = HC), empty (F4 zero-edge graph; F7 no unchecked family), or already
banked (F6 engines, F10 items). Route H1 is the only move that converts verified-green
corpus machinery into a NEW committed theorem set this round.

**Risk register.** (i) D2's letters rely on `nativePointImage(η) = codimensionPointCycle η`
and `nativePointImage(η') = 0` for `η' ≠ η` — REQUIRES the carrier multiplicity to be
visible (`m·Δ_{C_η}` nonreduced; WAVE1 §7's DECIDES warning: if the point machinery is
reduced-only, weight-0 on disconnected honest V is blocked by scalar-collapse — verify
the `nativePointImage` image law first; spec receipts: ResidueField degree-1 claim).
(ii) Import-closure: D2 needs the component/codimension-zero files (already inside the
committed D1 module's cone as a root — legal; no `GSTTwelvePoint*` import needed for D2
itself). (iii) The `rfl` seams flagged in the spec (AUDIT markers, Wave-2 §D2 discipline).

## §12 Approach registry (investigation)

| Front | Status | Outcome |
|-------|--------|---------|
| F1 | resolved | two new chart strata; (a) committable, (b) gate-form |
| F2 | resolved | weight-0 win only; positive weights = HC (circular) |
| F3 | blocked | no total-izing route; induced-Zariski honest in degree 0 only |
| F4 | blocked | zero edges; equivalence-reduction, not a free route |
| F5 | resolved | boundary: refuted ⟺ zero-map ∧ live fiber; survivors face the trap |
| F6 | resolved | free on dead/monogenic; core = `h^{p,p} ≥ 2` exactly |
| F7 | resolved | no unchecked family; assembler unindexed |
| F8 | resolved | gate-form assemblable; gate-free blocked by 0-dim finiteness gap |
| F9 | resolved | law does not transfer; only classes/spans do |
| F10 | resolved | 12-item inventory; 6 unindexed; 2 valuable (ladder, Weil) |

The engine never stops; it never lies.
