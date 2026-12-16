# WAVE 4 — DIRECTIONS D + E (agent 3-d, disposition STRATEGIST)

Repo: /home/z/my-project/hc-repo, branch `integration/gst-hodge-proof-spine`.
Farm tip has ADVANCED past WAVE2's pin ee2ad321: tip `d5da65f` (WAVE2 D4/F2 landed in `017a277`: "Prove the degenerate-family refutation, orbit-trap firewall, BBHS assembler, and cross-world certificate transfer"). All file:line below verified against tip d5da65f.

---

## DIRECTION D — N-cohomology as source creator

### D.1 What the N_t operators are (FOUND, pinned)

The N_t "operators" of the tower Σ = (1/D) Σ_{t<K} 3^t (N_t⁺ − N_t⁻) are **Wave-II digit-difference readouts at positive/negative tower indices**:

- `waveIIAmplitude R p = ((R / 3^p) % 3) − ((R / 3^(p+1)) % 3) = digit3 R p − digit3 R (p+1)` — waves/GSTNCohomology.lean:104-112.
- `NShape` (holes + injective channel, waves/GSTNCohomology.lean:74-96); `towerHoleCoefficients R s i = waveIIAmplitude R (s.channel i)` — waves/GSTNCohomologyV3.lean:65-67.
- The tower Σ itself, verbatim: `every_packet_has_recursive_tower_chain` (GSTPermanentGeometryReserve.lean:642-662) and `every_native_cycle_is_recursive_tower_graph_wave` (:684-698): holePacket(shape, label, j ↦ (1/D) Σ_{t<K} 3^t (towerHoleCoefficients(positive t) j − towerHoleCoefficients(negative t) j)). Chart-glued global field form: `simultaneous_recursive_tower_graph_waves` (GSTCardinalTernaryGeometryReturn.lean:543-572); consumed by the landing in `oneGlobalSigma_of_chart_capacity` (:577). Prose: gst-cardinal-ternary-capacity.md:68-86 ("Simultaneous owner recursive N-hole field": Sigma(k) = holePacket with the (1/D_k) Σ_{t<K_k} 3^t formula).
- "Niemytzki" — no occurrence in the corpus (grep clean); the N is Wave-II N-cohomology, not a Niemytzki-type operator.

### D.2 VERDICT: **BLOCKED** as a source creator (Hodge-relevant sense)

The N_t tower is a **universal exact re-encoder of already-given native cycles**, not a creator. Three walls, all pinned:

- **W1 (decode-only / representation-not-creation, the WAVE1 §6 firewall #3).** Every tower-representation theorem consumes the cycle or packet as input: `encode` is built from `presentationOfNativeCycle` (Reserve:64-68), `birth_encode` (Reserve:70-81), `rational_tower_chain` decomposes *given* coordinates (Reserve:561-574, via `integer_tower_chain` :504-556); `every_packet_has_canonical_holes` (Reserve:579-614) takes the packet. The constructive direction exists combinatorially — arbitrary ternary digit profiles are realized by explicit tower indices (`encodeEvenTower` Reserve:410-412 + `single_tower_N_coordinates` :458-465) — but `birth` of any holePacket is always a ℚ-combination of `codimensionPointCycle`s at the *chosen* addresses (`birth_of_holePacket`, GSTPersistentDFold.lean:130-135; `source_self` Reserve:54-56). Steering labels/coefficients to a prescribed Hodge class is exactly the source-population frontier; the corpus never chooses labels from Hodge data.
- **W2 (orbit trap, as forecast).** Any realized-correspondence image of any N-cohomology class lies in `AlgebraicHodgeSubspace`: `nativeOrbit_cycleClass` (KrylovFinale:99-101), `hodgeOrbit_algebraic` (:113-119), `maps_algebraicHodgeSubspace` for HodgeCompatible letters (RealizedClosedCorrespondenceAlgebra.lean:144-155). So an N-cohomology class can map to native cycles only inside the algebraic Hodge subspace — creation beyond it is impossible in-model.
- **W3 (the corpus's own interface imports the creation).** `WaveNativeCompiler` (GSTHodgeGSTWaveGeometricCompiler.lean:59-69) — the typed bridge from Wave-II N-shape folds to original-X native cycles — carries `nativeFamily : HoleWaveSignals →ₗ codimensionCycles` as an INPUT field, doc: "must come from independent algebraic construction on X; no Hodge class is an input parameter". Likewise `targetCurvatureLinear` (V3:403-443) has image = span of its own input `alpha` (`targetCurvature_basis` :409-413). The corpus states its own boundary: gst-persistent-d-fold.md §6:174-181 ("A universal address is not itself a cycle realization").

### D.3 The positive statement (journal-grade, true, pinned)

The N_t tower is a **complete exact codec for native sources** (not a creator):
(i) every rational hole-coordinate vector is an exact finite tower chain — `rational_tower_chain` (Reserve:561-574);
(ii) every native cycle on every chart is the terminal wave of one recursive tower chain on the seven-axis graph — `every_native_cycle_is_recursive_tower_graph_wave` (Reserve:684-698);
(iii) every rational (p,p) class that HAS a native representative is recovered through the tower-decoded global Sigma — F1 of direction E below.
Completeness of the encoding ≠ creation of the encoded: the encode map needs the cycle (W1). This is consistent with the contract's central-open-step clause and with no-free-lunch (Landing:310-323).

---

## DIRECTION E — D-fold dimension emergence and transfer

### E.1 The commutative square cl_X ∘ R_native = R_cohom ∘ cl_Y: VERIFIED at three levels

- **S1 (same-world, PROVED from geometry).** `Program.naturality`, `step_square`, `run_square` (GSTPersistentDFold.lean:55, 84-86, 173-180); geometric instance `originalXProgram` (:375-384) where the square is *derived* from `realizedWordPair.cycleClass_cycleOperator`; graph form `class_on_graph` (GSTPersistentDFoldGraph.lean:73-77). Certificate form: `nativeOrbit_cycleClass` (KrylovFinale:99-101).
- **S2 (cross-world, as record fields — INPUTS, not theorems).** `CrossWorldEdge.class_natural` + `Route.canonical_square` (GSTCardinalConnectedNavigation.lean:39-46, 71-81); `Crossing.transport_natural/fold_natural` + `crossing_square` (GSTPersistentDFoldGraph.lean:103-127); `CardinalLanding.source_square` (GSTPersistentDFold.lean:333-336). The file headers are explicit (GSTCardinalConnectedNavigation.lean:15-19): each edge "MUST [be instantiated] with an actual algebraic correspondence… A relation on topological points alone is NOT such a correspondence."
- **S3 (scheme-typed retract pair — the geometric instance used by the farm).** `SchemeExceptionalCenterRetract` (GSTUniversalChowRetractToTarget.lean:897-927: exceptionalCycleClass, recoveryCycleClass, centerLeftInverseBetti, exceptionalPreservesHodge) and `SchemeProjectiveMiddleStabilization` (:1036-1068: stabilizeNaturality, recoverNaturality, bettiLeftInverse, preserveHodge). Abstract retract version: `native_retraction_reflects_algebraicity` (GSTCardinalIndexedNativeHodge.lean:101-117).

### E.2 Finite-left-fibers: **NOT preserved — and not even addressed**

The D-fold transport moves STATES by abstract linear maps (`Crossing.nativeTransport : A₀ →ₗ[ℚ] A₁`, `CrossWorldEdge.nativeMap`); no carrier is ever constructed. `FiniteClosedCorrespondence` requires carrier ⟶ X×X, closed immersion, and `leftFiber_finite` (GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78). Grep confirms: **zero** corpus theorems construct a `FiniteClosedCorrespondence` on X from one on Y. Naive carrier pullback along a recovery with positive-dimensional fibers (the P^r factor of stabilization) fails `leftFiber_finite` — the historical WAVE1 §7 failure, unchanged. So **letters never transfer; only cycles, classes, and packets do** (via the recovery/pushforward maps — exactly the routing WAVE1 §7 demanded).

### E.3 Transfer theorems: T0 proved, T1 assemblable (SPEC), T2 blocked (precise wall)

**T0 — ALREADY LEAN-PROVED at tip d5da65f (GSTCrossWorldCertificateTransfer.lean, landed in 017a277):**
- F1 payload: `hodgeAtWeight_of_middle_cyclic_certificate` (:86-103) — one Krylov-cyclic certificate on the middle world M ⇒ every rational (p,p) Hodge class on the center X has an actual native codim-p cycle representative.
- F2 span: `transferred_orbit_span_eq_center_fiber` (:245-298) and `transferred_orbit_spans_center_fiber` (:304-319) — cyclicity on M descends to a full-spanning statement on the X-fiber; `transferredHodgeOrbit_cycleClass` (:210-232) — every transferred orbit vector is the class of the explicit recovered native cycle `nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit n)`; `middleRecover_centerStabilize` (:164-174) — the composite left inverse.

**T1 — SPEC (assemblable now, ~25 lines, no new geometry): dead-or-monogenic transfer of the orbit law.**

```lean
theorem orbit_law_center_of_middle_cyclic
    {X Y M : SmoothProjectiveComplexScheme}
    {HX : HodgeBigradedBettiData X} {HY : HodgeBigradedBettiData Y}
    {HM : HodgeBigradedBettiData M} {p r : ℕ}
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (hCyc : C.IsKrylovCyclic)
    (hgen : ∀ x : ClassicalHodgeFiber X HX p,
      ∃ q : ℚ, x = q • ⟨transferredHodgeOrbit E S C 0,
        transferredHodgeOrbit_hodge E S hE hS C 0⟩) :
    ∃ C_X : RealizedCorrespondenceKrylovCertificate X HX p,
      C_X.IsKrylovCyclic
```
Composition (exact corpus theorems, file:line):
1. `transferredHodgeOrbit_hodge E S hE hS C 0` (GSTCrossWorldCertificateTransfer.lean:195-205) + `transferredHodgeOrbit_cycleClass E S C 0` (:210-232) ⇒ `hZ : HX.cycleClass p (nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit 0)) ∈ rationalHodgeSubspace (HX.hodgeBigrading p)`.
2. `emptyWordKrylovCertificate` (GSTNativeSingleFoldOrbitLawLanding.lean:132-148) with that Z (empty word = zero operator; `word_hodge` free by zero-membership).
3. `emptyWordKrylovCertificate_hodgeOrbit_zero` (:152-157) identifies the seed with the transferred vector; `isKrylovCyclic_of_monogenic` (:208-218) consumes `hgen`. Subsingleton case: `isKrylovCyclic_of_subsingleton` (:193-200).
4. Package over weights by the pattern of `native_gst_single_fold_orbit_law_of_dead_or_monogenic_weights` (:241-249) ⇒ `NativeGSTSingleFoldOrbitLaw X HX` whenever every weight is dead or monogenic-through-transferred-orbit.
Content: at rank ≤ 1 X-fibers the law transfers from M to X with NO contraction letters (the empty word's constant orbit spans a line). Nonvacuousness of `hgen` follows from F2 when the X-fiber has rank ≤ 1 (the transferred orbit spans it, so a nonzero transferred seed generates it).

**T2 — BLOCKED at general rank: the CONTRACTION-LETTER WALL.**
To promote the F2 span into a certificate at rank ≥ 2 one needs a realized word W_X on X (letters with `leftFiber_finite`) whose cohomology operator T_X satisfies the contraction intertwining
  T_X (middleRecoverBetti v) = middleRecoverBetti (T_M v) on the middle orbit
(then `hodgeOrbit_{C_X} n = transferredHodgeOrbit n` by induction, and `IsKrylovCyclic` = F2 verbatim). The linear map `middleRecoverBetti ∘ T_M ∘ centerStabilizeBetti` exists, but NO corpus theorem realizes it as the cohomologyOperator of a `RealizedCorrespondenceWord` on X: the available X-letters are the diagonal (scalar id — kills rank ≥ 2), endomorphism graphs (pushforwards), hyperplane powers / `projectiveCutTower` (supply, not operators). Carrier pullback from M fails `leftFiber_finite` (E.2). This is the operator-supply frontier (WAVE1 §5.3) in the cross-world direction; the minimal new construction required is a **correspondence-theoretic push-pull contraction letter** on X for the retract pair (E, S). Nothing in the corpus proves its existence — and per the orbit trap, if it existed, its orbits would still live inside `AlgebraicHodgeSubspace`.

### E.4 Historical-failure reconciliation

WAVE1 §7: "the transfer must route through the recovery/pushforward maps" — CONFIRMED and now Lean-proved for payload and span (T0); what still fails is precisely the letter-level transport (finite-left-fibers, E.2), which T1 sidesteps at rank ≤ 1 via the empty word and T2 isolates as the contraction-letter wall.

---

## NEXT ACTIONS
1. Lean-implement T1 per §E.3 spec (file GSTCrossWorldOrbitLawTransfer.lean; imports: GSTCrossWorldCertificateTransfer + GSTNativeSingleFoldOrbitLawLanding; CI per WAVE2 §P).
2. Attack the contraction-letter wall (T2) — candidate first instance: the stabilization π: M = Y×P^r with the existing `gst_universal_projective_stabilization_certificate` coefficient calculus (GSTAllDimensionProjectivePrimitiveCycles.lean:201-211); decide whether any closed subscheme of X×X realizes `π_* ∘ (·) ∘ π^*` — expected negative for dim P^r > 0, turning the wall into a provable no-go (dual to `missing_center_direction_survives_exceptional_birth`, ChowRetract:966-978).
3. Direction D needs no further action as a "creator" program; record its codec status (D.3) in the campaign ledger and redirect its energy to E.3/T2.
