# W38 (E.38) — Final circularity audit: assumptions for circular source acquisition (GLM worker 38, 2027-01-01; BOTH GLM sessions)

Pins: repo `glm53/universal-gst-word` (read-only). Read: BRIEF, FOR-DOT.md, W11 §4, W14 §6d, W16, W18, W20-W23, W25,
W27, W29, W31, W32, W33 (this directory); session-037 `W38-circularity-audit.md`, `W08`, `SUCCESS-CONTRACT.md` §3.
No lake/lean: Lean below is READ, not compiled. Labels: OWNER (file:line) / GLM-PROVED / GLM-PROPOSED / GLM-INFERENCE / OPEN.
Abbreviations: `WF` = GSTSWordFusion.lean, `Gate` = GSTStratificationGate.lean, `RCCA` = GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean,
`Operator` = GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean.

## 0. Verdict

1. No route of either session acquires a q-visible cycle on an arbitrary original `X` without a supplied assumption.
   R1 (forced rank-jump bank, FOR-DOT §1) is the only route passing T1, T2, T6; it FAILS T3 (five supplied inputs) and
   T5 (balanced bank; FALSE on `S_ℓ`/`X_ℓ` for degree bounds in the fixed data, W32 §3).
2. Every route that "works" is a carrier of an already-visible atom (R2: W16 Prop. D; W32:155), a letter needing a visible
   output (R3-R5), a Hodge statement at another grade (R3, R6), a constructed variety (R7) or nothing (R8).
3. The campaign rests on 31 supplied assumptions (§b); free for the canonical family are only the grade-0 fundamental
   cycle, the dead stratum, `proper_family` rows (no visibility) and letters killing every native class.
4. session-037 W38: all 8 verdicts CONFIRMED, 6 corrections/sharpenings (§c).
5. Remaining statement: `ChartHodgeStatement V H p` in detector form (§d). Honest ends: a kernel-checked proof of it
   (Hodge strength), or a kernel-checked refutation of the literal `∀ inp` form (W33 C3 / s037 W08).

## 1. Target statement (owner Lean)

OWNER `Gate:115-118`:
```lean
def ChartHodgeStatement (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)
```
OWNER `GSTHodgeProofSpine.lean:15-16`: `def GSTHypothesis (data : HodgeDataFamily) : Prop := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)`.
GLM-PROPOSED (BRIEF:23-25; `GLMProposed/GLMJanAcceptance.lean`, `GLMProposed/GLMS37W02.lean`): the January acceptance target
at `(V,H,p)` ⟺ `ChartHodgeStatement V H p`. OWNER `Gate:565-567`: (dead ∨ monogenic ∨ (supply ∧ `ChartHodgeStatement`)) at
every chart ⟺ `∀ V p, ChartHodgeStatement V (data V) p`.

The statement any acquisition must prove, detector form (GLM-PROPOSED W32:231-234; = s037 W38:196):
```lean
def MarkDependentAcquisition (V : SmoothProjectiveComplexScheme) (Hd : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ q : RationalSingularCohomology Hd.analytification (2 * p) →ₗ[ℚ] ℚ, ∀ α : ClassicalHodgeFiber V Hd p,
    q α.val ≠ 0 → ∃ Z : codimensionCycles V.X p, q (Hd.cycleClass p Z) ≠ 0
```
GLM-INFERENCE (W31:157): this is the detector form of `ChartHodgeStatement V H p` (⇐: take `Z` with `cl Z = α`; ⇒: the
contrapositive of `fixed_bank_iff`, s037 W08:35-36, with the bank `Set.univ`). So no detector trick weakens the target.

## 2. Tests (one line each)

T1 preselected: any cycle, prime, functional or probe chosen using the detector or the class later exhibited? (s037 W08
`fixed_bank_iff`; W08 of this directory, S-list `∀ q`). T2 image-as-target: the hit "proved" by defining the target as what
the construction outputs? (SUCCESS-CONTRACT §3 bullet 6). T3 assumed acquisition: live seed, visible bank, licensed
compiler, hard Lefschetz, Hodge statement at another grade, push-forward law supplied as a field (each with owner file:line).
T4 strength: exactly `ChartHodgeStatement V H p`, or weaker/stronger? T5 blindness: DOT's `S_ℓ`/`X_ℓ` (DOT 0953:58-62)
via W32 §1, §3, §4. T6 pulse-only separation: none allowed (BRIEF rule 3).

## 3. Routes

### R1 forced rank-jump bank (FOR-DOT §1; W11 §4)
T1 PASS — `G` from `proper_family (f) [Smooth f] (S := ∅) (c)` (OWNER GSTNativeProperFamily.lean:40-48), `H'` on `C`, bank
`mixedBank (supportIdeal e_C H')` a function of `(G, H')` only; `q` is read last (W11:191-196). Picking the visible special
row instead of the generic one would be T1 FAIL (W32:100-102).
T2 PASS — `ForcedJumpAcquisition` (W11:61-64) is a nonzero read on a forced component, not a definition of the target.
T3 FAIL — (i) `RegularAt V a ha N G hG W_i` at grade `p` (W11:204; W09 §4 step 5); (ii) conormal basis of `N_{W_i}` via
`actual_stalk_exact_normal_parameters` (GSTNativeActualNormalDimension.lean:79-85; W11:205-207); (iii) `htopC` (W11:208;
W09 §4/§13); (iv) an isolated difference read — the exponent `m` amplifies and creates none (FOR-DOT:31; W03); (v)
`ForcedJumpAcquisition` itself, "equivalent in strength to the chart Hodge statement" (FOR-DOT:32-34; W02, W03; s037 W02/W03).
T4 — the construction alone proves only a rank-drop locus (W11 F3-F4, GLM-INFERENCE): weaker. With (v) paid it is exactly
`ChartHodgeStatement V H p` (W31:157).
T5 FAIL — `Σ_i e_i q (cl [W_i]) = c·q(H^p) = 0` for every detector killing the ambient class (W32:144-146); on `S_ℓ` every
cut with `d < 2√ℓ/3` is blind and generic rows are blind for every `d` (W32:90-102); on `X_ℓ` blind when
`9(2p)! d^p < 12 p! √ℓ` (W32:104-109); FALSE for bounds in the fixed data (W32:161-164).
T6 PASS — arithmetic: `W32_balanced_bank`, `W32_independent_iff` (W32:224-227).

### R2 symbolic-power navigation (W14 §6d; W16; DOT 0953:32-36)
T1 PASS for the fixed `N+1` schedule (W16:177-188); FAIL for the superincreasing one-shot read, whose hypothesis
`v_{i₀} ≠ 0` IS the hit (W16:206; W14:247).
T2 PASS. T3 FAIL — push-forward is a supplied field (W07 §5; W16:221; OWNER `proper_blowup_mixed_push`,
GSTUniversalResolvedSupportHodge.lean:2638-2647, takes `push : B →+ A` as an argument; FOR-DOT:52-57); hard Lefschetz
(W16:221); Lefschetz hyperplane (W16:221; W13 §5); `BoundedGeometricDegreeCharge.class_degree` a supplied field (W14:228);
a visible atom: "transfers a KNOWN atom hit to a push hit and acquires nothing" (W16:154).
T4 weaker — Prop. D: `∃ m, q (cl Z_{J(m)}) ≠ 0 ⟺ b ≠ 0 ∨ ∃ W ∈ 𝔅, v_W ≠ 0` (W16:126-135; W32:155): an equivalence about an
existing hit, no Hodge statement. T5 FAIL — W32:181 (`S_ℓ`, `X_ℓ`: DOT:62; single exponent reads `base`, W14:290; E3: DOT:104).
T6 PASS — fixed schedule `1, 2₀, …, 2_{N−1}` is arithmetic (W16 §4.3).

### R3 conductor / complementary-probe letter (W18; W25 §5.3-5.5)
T1 FAIL — the letter is `⟨·, θ⟩ ⊗ cl c` for a LIVE DETECTED output `c` (W23:113; `see`, WF:531-545 per W23:64); the licence
of `g_D ⊗ cl c` is OPEN (W32:182).
T2 PASS — exact criterion "a probe exists iff `u ∉ (A_{n−p})^⊥`" (W18:37-39).
T3 FAIL — `ChartHodgeStatement V H (n−p)` for non-primitive `u` (W18:38-39, :164-166; not needed for primitive `u`, W18:76-80);
hard Lefschetz when `n < 2p` (W18:173); `ω = c₁(O(1)|_X)` and a cup product, absent (W18:304; W23:195); upper semicontinuity of
`w(c)` (W18:205), FALSE for the total multiplicity at `0 < p < n` (W21:135-137, CM-A); USC §1-3 left-finite carrier (W25:226,
REPO-PAPER); point spec `RealizesAmbientOnPoints T` (Operator:231, theorem :277; W22:165).
T4 other grade and weaker — sees one native `u`; needs the Hodge statement at grade `n−p`, proves none at `p` (W18:35-39).
T5 FAIL — `α_s` is algebraic, so the detector's conductor is blind on the pivot (W25:182-183; W32:182).
T6 PASS — type selection `g_{β_H} = q_H` is a pairing identity (W25:171-183).

### R4 moving conductor (W25 §2-4)
T1 PASS — built from `(D, C)`, no detector (W25 §2). T2 PASS.
T3 FAIL — `X` integral (paper, W21:9); a left-finite carrier for every algebraic conductor (USC §1-3, REPO-PAPER, W25:226);
a visible output class (W32:182); the incidence carrier `K(D,C)` is left-finite but NOT a carrier of the conductor letter (W25:117).
T4 weaker — one conductor gives a constant letter (W25:75-88); the item's non-existence at `0 < p < n` is FALSE (CM-B, W21:27)
but (R) is undecidable for the free `cl` (W21:167).
T5 FAIL — W32:183 (`S_ℓ`: constant letter; `X_ℓ`: incidence obstruction, W25:123-135; E4: base locus, W25:90-94). T6 PASS.

### R5 graph-type letters, "intersect with `D`, push by `f`" (W25 §5.4-5.5; W22; W21)
T1 PASS — `graphRealized G f` from an endomorphism `f` (RCCA:162-173 per W23:81). T2 PASS.
T3 FAIL — `G : GeometricCycleClassSpine V H` supplied (W23:81; record field, GSTCanonicalGenuineFamily.lean:282-284);
`pushforward_naturality` a field (GSTClassicalHodgeGeometricCycleClassSpine.lean:69-71); `smoothProjectiveNativePushforward`
for self-endomorphisms only (GSTClassicalHodgeProjectivePointTransport.lean:188; FOR-DOT:54-55); `cycleClass_nativeOperator`
only under the supplied point spec (Operator:277-288; W21:196, W22:23); `point_adjust` (WF:572-595).
T4 weaker — rank ≤ min(#live sources, #hit images), equality FAILS (W22:21, CM1); no owner same-grade intersection operator on
`codimensionCycles V.X p` exists at the pin (W22:172-173); the pairing `⟨x ∪ cl D ∪ f^*β⟩` is identically `0` for `p < n` (W25:230-231);
graph letters do not escape in general (W25:232-234, CM4-CM5).
T5 FAIL — W32:182-183 (conductor row); E4. T6 PASS.

### R6 lower-grade transport of the fundamental cycle (W31; W19)
T1 PASS — the source is `codimensionZeroFundamentalCycle V` (G0CArbitraryWorld.lean:201-202; W31:125-133), canonical. T2 PASS.
T3 FAIL — hard Lefschetz is a field `hardLefschetz` of `GeometricHigherLefschetzData` and a hypothesis of
`ArbitraryLefschetzData` (W31:95-104); cup iterate `cupIterate` supplied (W31:191); `MonogenicStratum V H p` a hypothesis (Gate:319-326).
T4 weaker — even with hard Lefschetz paid, a transported class is never primitive: only the non-primitive part `L·H^{2p−2}` of the
fibre is reached (W31:252-253); the free source pays exactly the detectors with `q_p (ω^p) ≠ 0` (W31:254-256); the link
`cl_p (transport D) = cup^{(p−q)} (cl_q D)` is GLM-PROPOSED glue on a supplied field (W31:242-245). T5 FAIL — CM1: the supplied square lets `cup` kill an ACTUAL class when the successor has zero class
(W31:107-121, :226); W32:187-188. T6 PASS.

### R7 double-cover node bank (W27; W28; W29 §3.3)
T1 FAIL (wrong variety) — the bank lives on a CONSTRUCTED cover; on the prescribed `X` OPEN / HODGE-STRENGTH (W27:172,
:120-124 quoting DOT 1023:122-125; SUCCESS-CONTRACT §3 bullet 1). T2 PASS.
T3 FAIL — `hlink`, `hread` supplied (W27:155); pull-back/push-forward for the finite cover, not in owner Lean (FOR-DOT:52-57);
a nontrivial deck group, impossible for `Bir(X) = 1` (DOT 0953:108; W29:42).
T4 N.A. on `X`; on the cover it detects only the distinguished `Δ` (W29:38). T5 FAIL — W32:185 (`S_ℓ`, `X_ℓ`; E3: equal sheet
classes cancel, W29:16; E6: `Δ_ε` simple zero, trace cancels, DOT:128). T6 PASS.

### R8 nonsplit incidence (W29)
T1 FAIL — no q-visible prime on the prescribed `X` (W29:5-8; W32:184). T2 PASS.
T3 FAIL — a nonambient intermediate `Z` (DOT:104-106; W32:171); a Galois cover with nontrivial deck group (DOT 0953:108); an
anti-invariant class on a double cover (W29:202, OPEN); fidelity defect: the Galois swap is modelled by an additive `σ : ℤ → ℤ` (W29:18).
T4 none — decides nothing on a general `X` (W29:8). T5 FAIL — W32:184 (all six examples). T6 N.A. — no separation is produced.

### R9 the owner's named constructors
* `canonicalApexCutCycle` (OWNER GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:420-425). T1 PASS (canonical program).
  T2 PASS. T3 FAIL — takes `G : GeometricCycleClassSpine V H` (supplied record field). T4 weaker — "every canonical apex/cut
  output is Hodge … without any target-cycle or surjectivity assumption" (:427-428): output ∈ `range cl` ∩ Hodge; the inclusion
  `rationalHodgeSubspace ≤ range cl` is not addressed. T5 FAIL — a complete cut of bounded degree, blind as R1 (W32 §1.3). T6 PASS.
* `positive_cut` (same file :463, :536). A HYPOTHESIS of the theorems at :463-476 and :536-551
  (`canonicalApexCutCycle_live_ne_zero_of_positive G D positive_cut`, :551). T1 FAIL — names a cut with nonvanishing live output.
  T2 PASS. T3 FAIL — no constructor for the honest family; `Law → positive_cut` OPEN (W33:188-191). T4 weaker — implies
  `NondegenerateCycleClass inp` (W33 C4: a NECESSARY condition, not a route). T5 N.A. T6 PASS.
* `proper_simultaneous_bank` (OWNER GSTNativeActualProperSimultaneousCut.lean:22-34). T1 PASS (points `x : B → X`, `hx`, `hgrade`).
  T2 PASS. T3 FAIL — `hgrade : ∀ b, Order.coheight (x b) = p` forces `c = p` (W09 §11; FOR-DOT:45-46). T4 weaker — a bank
  through the points, no read. T5 FAIL as R1. T6 PASS.
* `actual_seven_axis_birth` (OWNER GSTNativeSevenAxisBirth.lean:28-38). T1 PASS. T2 PASS. T3 FAIL — needs `x` with
  `Order.coheight x = p` and `hover`; `stalkLength` is a COLENGTH, not a multiplicity (FOR-DOT:47-51). T4 weaker — one length-1
  pulse cycle on `closure {x}`; nothing on `range cl`. T5 N.A. T6 PASS.
* `every_native_cycle_is_finite_wave` (OWNER GSTPermanentGeometryReserve.lean:116-119). T1 PASS. T2 PASS. T3 N.A. T4 weaker —
  every given `Z` is the output of some schedule: an encoding of `Z`, no class produced (W33:119). T5 N.A. T6 PASS.

## (a) Final table route × test

| route | T1 | T2 | T3 | T4 | T5 | T6 | net |
|---|---|---|---|---|---|---|---|
| R1 forced rank-jump | PASS | PASS | FAIL (5) | exactly, iff (v) paid | FAIL | PASS | carrier, not source |
| R2 symbolic navigation | PASS (fixed) / FAIL (superincr.) | PASS | FAIL (5) | weaker | FAIL | PASS | carrier of an existing hit |
| R3 probe letter | FAIL | PASS | FAIL (6) | other grade, weaker | FAIL | PASS | needs a visible output |
| R4 moving conductor | PASS | PASS | FAIL (3) | weaker | FAIL | PASS | constant letter |
| R5 graph letters | PASS | PASS | FAIL (5) | weaker | FAIL | PASS | blind on trapped pivot |
| R6 lower-grade transport | PASS | PASS | FAIL (3) | weaker (non-primitive part only) | FAIL | PASS | never reaches primitive classes |
| R7 double cover | FAIL (wrong `X`) | PASS | FAIL (3) | N.A. | FAIL | PASS | constructed variety |
| R8 nonsplit incidence | FAIL | PASS | FAIL (3) | none | FAIL | N.A. | no visible prime |
| R9 `canonicalApexCutCycle` | PASS | PASS | FAIL | weaker (`⊆`) | FAIL | PASS | honest, not an acquisition |
| R9 `positive_cut` | FAIL | PASS | FAIL | weaker (seed) | N.A. | PASS | supplied seed |
| R9 `proper_simultaneous_bank` | PASS | PASS | FAIL | weaker | FAIL | PASS | `c = p` only |
| R9 `actual_seven_axis_birth` | PASS | PASS | FAIL | weaker | N.A. | PASS | local birth |
| R9 `every_native_cycle_is_finite_wave` | PASS | PASS | N.A. | weaker | N.A. | PASS | reachability |

No row is PASS on T1, T2, T3, T5 at once. T3 and T5 are the blocking tests: T3 for every route, T5 for every route claiming
a read on `X`.

## (b) Every SUPPLIED assumption the campaign relies on (grade: F free for the canonical family / S supplied, unimplemented / N not in the repo)

| # | assumption | owner location | grade |
|---|---|---|---|
| 1 | `analytification`, `hodgeBigrading`, `cycleClass` (G0-A/B/C) | GSTCanonicalGenuineFamily.lean:211, :230-231, :252-254 | N (Mathlib has no Hodge theory, Chow groups, fundamental class: s037 SUCCESS-CONTRACT:48-49; only literal term is the zero map) |
| 2 | `spine : GeometricCycleClassSpine V H` (G0-D); fields `algebraic_is_hodge` :64-66, `pushforward_naturality` :69-71, `principalCutPair` :75-77, `principalCutPair_native` :81-84, `principalCut_hodge` :87-92 | :282-284; GSTClassicalHodgeGeometricCycleClassSpine.lean:60-92 | S (only instance `zeroCycleClassSpine` :162-181; no field excludes it, s037 W08:68) |
| 3 | `canonical_fiber_finiteness` (`hC1`) | GSTUniversalGenuineClosure.lean:237 | S |
| 4 | `canonical_live_chart_discharge` (`hC2`) | :277-289 | N (names the wanted cycle: = Hodge at live charts, Gate:565-567; s037 W08:116-118) |
| 5 | `positive_cut` | GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:463, :536 | S (W33:188-191) |
| 6 | `ProjectiveDegreeTraceSemantics` | W33:188 | S |
| 7 | `RegularAt` at grade `p` | W09 §4 step 5; W11:204 | S |
| 8 | conormal basis, `actual_stalk_exact_normal_parameters` | GSTNativeActualNormalDimension.lean:79-85; W11:205-207 | S |
| 9 | `htopC` | W09 §4/§13; W11:208 | S (no Mathlib name) |
| 10 | `push`, `hProjection`, `hExceptional` of `proper_blowup_mixed_push` | GSTUniversalResolvedSupportHodge.lean:2638-2647 | S (arguments; no instance for a blow-up) |
| 11 | a blow-up `π` and `E_J^p ∩ [B]` as owner data (`shiftedPushforward` itself is PAID, :112-116) | GSTClassicalHodgeShiftedCyclePushforward.lean:112-117; W16:71 | N |
| 12 | `smoothProjectiveNativePushforward` | GSTClassicalHodgeProjectivePointTransport.lean:188 | F for self-endomorphisms; N otherwise |
| 13 | hard Lefschetz (`hardLefschetz` field of `GeometricHigherLefschetzData`; `ArbitraryLefschetzData.lefschetz`) | GSTG0DArbitraryWorld.lean:212-216; W31:95-104 | S |
| 14 | Lefschetz hyperplane | W13 §5; W16:221 | N |
| 15 | `cupIterate` | W31:191 (W19 §7) | S |
| 16 | `MonogenicStratum V H p` | Gate:319-326 | S (free only under its own hypothesis) |
| 17 | `BoundedGeometricDegreeCharge.class_degree` | W14:228 | S |
| 18 | point spec `RealizesAmbientOnPoints T` | Operator:277-288 (W21:196; W22:23) | S |
| 19 | `Bank H p z`, `Bank.determines` | GSTSUniversalRead.lean:28-31 (s037 W38:112-114) | S |
| 20 | `live` nonzero commutator | GSTQuantaFluxEscape.lean:79-80 (s037 W38:123-128) | S |
| 21 | `basisCycle`, `basisCycle_address`, `HodgeCycleSurjectivity` | GSTGeometricRealizationStage2.lean:68-75, :142-156 (s037 W38:158-162) | S (= Hodge statement verbatim) |
| 22 | matched columns `hZ`, `hP`, `hW` | GSTOwnerNativeSourceConstruction.lean:86-96; GSTNativeForcedTwoWorldtrace.lean:95-104; GSTNativeWorldtraceSourceReturn.lean:252-258 | S (= conclusion) |
| 23 | `hit` | GSTSOriginalWord.lean:172-185 (s037 W38:85-101) | S (= conclusion renamed) |
| 24 | `ω = c₁(O(1)|_X)` and cup product on `RationalSingularCohomology` | W18:304 | N |
| 25 | USC §1-3 left-finite carrier for every algebraic conductor | strict-homogeneous-multiplicity-realization.md §1-3 (W25:226; W18:205) | N (paper) |
| 26 | vanishing `H^{2p}(X^an) = 0` for `p > dim X` | W33:64, :73, :190 | N (classical; authenticates only) |
| 27 | `X` integral (paper parts) | W21:9 | N |
| 28 | supply trichotomy `hsupply` (dead ∨ monogenic ∨ `LiveSupplyStratum`) | Gate:475-509, :592-598 | S |
| 29 | `[FiniteDimensional ℚ U]`; `AmbientProjectiveCohomologyData.vanishing` (model only) | W33:307 | S |
| 30 | instances of `GradedKernelStable (successorNativeOperator V p)`, `PrincipalCutKernelRealization` | W20:118-119 | S |
| 31 | Hodge–Riemann sign rule (`∫ u θ ≠ 0`); no owner cup, `ω` or `∫` on `X` | W23:194-195; W20:116 | N |

FREE for the canonical family: F1 `codimensionZeroFundamentalCycle V` / `arbitraryFundamentalClass`
(G0CArbitraryWorld.lean:201-202; GSTClassicalHodgeCodimensionZeroFundamentalCycle.lean:92) pays `p = 0` up to cyclicity for
disconnected `X` (OPEN, W33:191); F2 `chartHodgeStatement_of_dead_stratum` (Gate:299-302) pays dead charts; F3 `proper_family` with
`S = ∅` (GSTNativeProperFamily.lean:40-48) gives rows, no visibility; F4 `word_or_native_trap`, `transferPair`, `point_adjust`,
`point_gap`, `failure_split` (WF:480-682) state the trap, no escape; F5 `p > dim V` is free GIVEN #26 (W33:76, :202); F6 the only
free licensed letters kill every native class (`range cl ≤ ker D`, W23:184-188).

## (c) Comparison with session-037 W38

CONFIRMED (its 8 verdicts, checked against this session's notes and the owner lines read here, Gate and GSTHodgeProofSpine;
the other s037-quoted owner lines were not re-opened):
1. `source_iff_span` (GSTQuantaFluxSourceLaw.lean:86-89) NOT CIRCULAR: zero hypotheses; consistent with Gate:266-267.
2. `actual_source_iff_hodge` (:37-40) HODGE-STRENGTH: same equivalence as W32 §5 and W31:157 in detector form.
3. `owner_native_source_landing` CIRCULAR via `hZ`: the matched column (T1; s037 W08:51-53).
4. `actual_source_of_mod3_span` CIRCULAR via `hP`, `hW`. 5. `global_cyclic_with_seed` `hit` CIRCULAR (renamed conclusion).
6. `chart` TRICHOTOMY, discharges nothing; disjunct 2 is `¬ ChartHodgeStatement V H p` (Gate:115-118).
7. `native_escape` NOT CIRCULAR, `live` undischarged — same status as the radical-case hypothesis (W20 §2.2, OPEN).
8. The `Function.Surjective cl` theorems CIRCULAR (matching bank + partial surjectivity).
9. Telescope law (`blind_subtraction_seq`, `residual_never_extinct`): its geometric instance is W32 T1 — on a balanced bank
   `Σ e_i v_i = 0`, so subtracting components never changes the read.
10. Stage2 `basisCycle_address` carries the Hodge statement as a structure field: confirmed, and classified here as T2.

CORRECTED / SHARPENED:
C1. s037 W38 audits 8 theorems and finds each "circular or discharging nothing". Four owner constructors it did not audit
    (`canonicalApexCutCycle`, `proper_simultaneous_bank`, `actual_seven_axis_birth`, `every_native_cycle_is_finite_wave`) are
    honest (T1, T2 PASS) and prove something weaker (R9). The dichotomy is complete once "honest but weaker (T4)" is added.
C2. Its remaining statement (W38:196) has `α : _`; the owner-typed form is `α : ClassicalHodgeFiber V H p`, `q α.val ≠ 0`
    (W32:232-234; Gate:371-374). By `fixed_bank_iff` a T1-compliant proof gives `Z` by a function of `(V, H, p, α)` with no `q`
    argument, and W32 §5 adds the two exits such a function must take (rows built from the integral mark, or degrees growing
    like `|α²|^{1/2}`). Neither is in s037 W38.
C3. "No non-circular acquisition found" (W38:15) is strengthened: on `(S_ℓ, X_ℓ)` the forced bank with a degree bound in the
    fixed data is FALSE, not merely unfound (W32:161-164).
C4. Its flag that `Bank.determines` concerns `range cl`, not Hodge classes (W38:117), is a T4 defect (weaker), not circularity.
C5. The s037 W08 refutation (zero class at ALL grades, owner engine) is strengthened by W33 C3 (GLM-INFERENCE, uncompiled):
    `not_GSTHypothesis_of_zero_cycleClass_at_live_grade (data) (V) (p) (hzero : ∀ a, (data V).cycleClass p a = 0)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (data V) p)) : ¬ GSTHypothesis data`, zero class at ONE grade (W33:284-291).
C6. The seed hypothesis `ha : H.cycleClass p a ∈ rationalHodgeSubspace` of `global_cyclic_with_seed` is NOT circular: a live
    seed is necessary (W33 C1; the trap needs exactly one, W33:123-130). Only `hit` is.
NOT VERIFIED HERE (no toolchain): compile status and `#print axioms` of `GLMS37W38.lean`, `GLMS37W08.lean`, `GLMW52/62.lean`;
the S02 slice.

## (d) The remaining statement and the two honest ends

The single OPEN statement (owner Lean; = §1; = W32:231-234; = s037 W38:196 with types fixed):
```lean
def UniversalAcquisition (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
  ∀ α : ClassicalHodgeFiber V H p, q α.val ≠ 0 →
    ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0
```
A proof must (T1) give `Z` as the value at `(V, H, p, α)` of a function whose type has no detector argument, and (T3) use
none of §b #1-#28. By `fixed_bank_iff` (s037 W08:35-36) such a proof is exactly `ChartHodgeStatement V H p`
(GLM-PROPOSED). Per W33 it is FALSE at a seed-free live chart (`U ≠ ⊥`, `cl_p = 0`), and `ClassicalG0Inputs` does not
exclude the zero cycle class (s037 W08:68), so the honest form quantifies over records whose fields are genuine.

End 1 (proof): a kernel-checked `∀ (inp : ClassicalG0Inputs), Genuine inp → ∀ V p, ChartHodgeStatement V (canonicalGenuineFamilyOf inp V) p`
with axioms `[propext, Classical.choice, Quot.sound]`; with #28 it yields `GSTHypothesis (canonicalGenuineFamilyOf inp)`
(Gate:592-598). Strength: the rational Hodge conjecture on arbitrary smooth projective complex varieties (s037
SUCCESS-CONTRACT §5). No route in §3 or §c reduces it.

End 2 (refutation): a kernel-checked `¬ ∀ inp : ClassicalG0Inputs, GSTHypothesis (canonicalGenuineFamilyOf inp)` — record
`glmZeroInputs` (s037 W08:73-78: record and `rfl` PROVED-CI, final step LEAN-UNCHECKED), through the owner engine
`not_GSTHypothesis_of_zeroCycleClass_at_live_world` (GSTDegenerateFamilyRefutation.lean:240-247) + `noOrbitLawForZeroCycleClass`
(GSTHodgeProofScope.lean:14-21), or through W33 C3 at one grade (§c C5). Either kernel check answers the campaign's literal
question in the negative; it refutes only the `∀ inp` form over an unrestricted record type and says nothing about genuine records.

Not an end (SUCCESS-CONTRACT §3): a conditional on `ChartHodgeStatement`, a constructed variety, a fixed or matched bank,
a reduction to an equivalent statement, numerics, a renamed completeness premise.

## Candidate Lean statement for the integrator (GLM-PROPOSED, Mathlib only, unchecked)

```lean
/-- T1 collapses the detector form onto the owner's single-cycle statement: a detector-free choosing function answers
    every detector of α iff α is a rational multiple of the class it chooses (⇐ `map_smul`; ⇒ separator, s037 W08:47). -/
theorem detector_free_chooses_iff (F C : Type*) [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]
    (cl : C →ₗ[ℚ] F) (choose : F → C) (α : F) :
    (∀ q : F →ₗ[ℚ] ℚ, q α ≠ 0 → q (cl (choose α)) ≠ 0) ↔ ∃ r : ℚ, α = r • cl (choose α)
/-- The remaining statement with T1 in its type (the word/seed are chosen before the Hodge classes, s037 contract §1).
    OPEN; never an axiom. By ℚ-linearity of `codimensionCycles` this is `ChartHodgeStatement V H p` literally. -/
def UniversalAcquisitionFree (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∃ choose : ClassicalHodgeFiber V H p → codimensionCycles V.X p,
    ∀ α : ClassicalHodgeFiber V H p, α.val ≠ 0 → ∃ r : ℚ, r ≠ 0 ∧ α.val = r • H.cycleClass p (choose α)
```
Integrator notes: for `detector_free_chooses_iff` (⇒), if `α ∉ span ℚ {cl (choose α)}` the repo-used separator
`Submodule.exists_dual_map_eq_bot_of_notMem` (GLMJanAcceptance.lean:47, :53; GLMS37W02.lean:38, :65, :73) gives `q` with
`q (cl (choose α)) = 0` and `q α ≠ 0`, contradicting the hypothesis. `UniversalAcquisitionFree` is `MarkDependentAcquisition`
(W32:232-234) with the T1 condition in its type; W33 C1/C3 show it is FALSE at every live chart with `cl_p = 0`, so on the
unrestricted record type only End 2 (§d) is reachable without new geometry.
