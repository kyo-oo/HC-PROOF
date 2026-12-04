# SWEEP-F1 — THE FINITE-LINE TEMPLATE CORPUS (full deep read)

Branch `research/gpt6-gst-hypothesis-part1-chow-square-20261110`, read-only sweep of the 33-file certified
finite-line family (17,316 lines). Mission: extract the exact architecture the quadric front must transpose —
(1) the G0 points-gate discharge assembly, (2) the W-gate ideal-exchange twin, (3) the G5 coheight chain.

Canonical names of the world (used throughout):
`lineRing M = MvPolynomial (Fin (2*M)) ℂ`, `crossIdeal M = span {X a * X b | a/2 ≠ b/2}`,
`lineQuotient M = lineRing M ⧸ crossIdeal M`, `lineGrading M n = Submodule.map lineQuotientMap (homogeneousSubmodule n)`,
`finiteLineScheme M = Proj (lineGrading M)` (abbrev, WorldCarrier:65), `finiteLineStructureMap M = Proj.toSpecZero ≫ Spec.map (algebraMap ℂ (lineGrading M 0))` (:77),
`finiteLineWorld M : SmoothProjectiveComplexScheme` (OverBase:331), `ComplexPoint (finiteLineWorld M) ≃ Σ _ : Fin M, Option ℂ` = `FiniteLinePointsGate M` (Analytification:403).

---

## SECTION 1 — THE POINTS-GATE DISCHARGE TEMPLATE (the G0 mirror)

### 1.0 File topology of the assembly (who owns what)

The "points-gate" family is a five-layer stack, split per the wave-9-G module-split law (small pieces for the
runner-kill window):

| File | Role | Content |
|---|---|---|
| `GSTFiniteLinePointsGate.lean` | wave 7-B cover strike | point-level cover, unique line, chart-pair territory (20 decls) |
| `GSTFiniteLinePointsGateCoreBasic.lean` | FILE 1 §0–§3 | `complexBase_preimage_eq_top_of_mem`, `sectionInto`, `chartLeg`, `chartReading` + their receipts |
| `GSTFiniteLinePointsGateCoreTransport.lean` | FILE 1 §4 | the 6 authored bridges + `chartReading_ratio_eq_zero_of_mem`, `chartPoint_right_zero_mem` |
| `GSTFiniteLinePointsGateCore.lean` | receipts shell | `#check`/`#print axioms` only (imports CoreTransport; namespace `GSTFiniteLinePointsGateCore`) |
| `GSTFiniteLinePointsGateDischargeBridges.lean` | FILE 2 §0 | public re-derivations of the helpers (subsingleton, basicOpen, awayι-crux, chartPoint_avoids, right_avoids, left_preimage) |
| `GSTFiniteLinePointsGateDischargeInverseA.lean` | FILE 2 §1–§2 (part) | forward map (3 defs) + mono-counit machinery |
| `GSTFiniteLinePointsGateDischargeInverseB.lean` | FILE 2 §2 (laws) | LAW-R / LAW-L |
| `GSTFiniteLinePointsGateDischarge.lean` | FILE 2 §3–§4 | the gate `Equiv.mk` + the one-substitution kill shot |

All pieces share one namespace `GSTFiniteLinePointsGateDischarge` for FILE 2 pieces and
`GSTFiniteLinePointsGateCore` for FILE 1 pieces; import chain: PointsGate → CoreBasic → CoreTransport → Core →
(Bridges → InverseA → InverseB) → Discharge. Binder discipline everywhere: every `M`-mentioning declaration
re-binds `(M : ℕ) [NeZero M]` at its head.

### 1.1 The cover strike layer (PointsGate.lean — the point-level interface)

- `noncomputable def finiteLineComplexPointImage (M) [NeZero M] (p : ComplexPoint (finiteLineWorld M)) (x : complexBase) : finiteLineScheme M := p.1 x` — image point of a section at a base point; carrier-`X` defeq discharged inside; receipt `finiteLineComplexPointImage_eq : … = p.1 x := rfl`.
- `theorem finiteLinePoint_avoids_crossBlock_mem (M) (y : finiteLineScheme M) {a b : Fin (2*M)} (ha : lineQuotientMap M (MvPolynomial.X a) ∉ y.asHomogeneousIdeal.toIdeal) (hab : a.val / 2 ≠ b.val / 2) : lineQuotientMap M (MvPolynomial.X b) ∈ y.asHomogeneousIdeal.toIdeal` — proof shape: `crossMul_eq_zero` ⇒ product = 0 ∈ ideal ⇒ prime `y.isPrime.mem_or_mem` ⇒ contradiction split. (The `eq_lineGenericPoint_of_le` core pattern verbatim.)
- `theorem finiteLinePoint_avoids_same_block (y) (ha) (hb) : a.val / 2 = b.val / 2` — by-contra + crossBlock.
- `theorem finiteLineComplexPoint_cover (M) (p) (x) : ∃ j : Fin (2*M), lineQuotientMap M (MvPolynomial.X j) ∉ (finiteLineComplexPointImage M p x).asHomogeneousIdeal.toIdeal` — one-line: `exists_variable_not_mem M (finiteLineComplexPointImage M p x)` (PointAlgebra:885).
- `private basicOpen_of_avoids (y) (hj : … ∉ …) : y ∈ Proj.basicOpen (lineGrading M) (lineQuotientMap M (MvPolynomial.X j))` — `rw [Proj.mem_basicOpen]` (pin `Iff.rfl` simp) + `HomogeneousIdeal.mem_iff`.
- `theorem finiteLineComplexPoint_cover_basicOpen` — the `D₊` form.
- `noncomputable def finiteLinePointLineIndex (M) (y) : Fin M := ⟨(Classical.choose (exists_variable_not_mem M y)).val / 2, _⟩` with `finiteLinePointLineIndex_val : = rfl`, `finiteLinePointLineIndex_choose : … ∉ … := Classical.choose_spec …` (the `lineIndexOfGeneric` discipline at the general point level), and the well-definedness receipt
- `theorem finiteLinePointLineIndex_of_avoids (y) (ha) : a.val / 2 = (finiteLinePointLineIndex M y).val` — the KEY well-definedness receipt every later branch decision consumes.
- `theorem finiteLinePoint_lineGenericIdeal_le (y) : lineGenericIdeal M (finiteLinePointLineIndex M y) ≤ y.asHomogeneousIdeal.toIdeal` — span_le + crossBlock per generator.
- `theorem finiteLinePoint_on_line (y) : y ≤ lineGenericPoint M (finiteLinePointLineIndex M y)` — `le_iff_ideal` + `lineGenericPoint_asIdeal`.
- `theorem finiteLinePoint_line_unique (y) {i i'} (hi) (hi') : i = i'` — two containments ⇒ every variable inside ⇒ `not_irrelevant_le` contradiction (the `exists_unique_generic_above` core verbatim).
- `theorem finiteLinePoint_on_line_iff (y) (i) : y ≤ lineGenericPoint M i ↔ i = finiteLinePointLineIndex M y`.
- `theorem finiteLinePoint_avoids_chartPair (y) : [avoids left chart var] ∨ [avoids right chart var]` — parity `omega` split at the index's block; `lineLeftChart M i = ⟨2*i, _⟩`, `lineRightChart M i = ⟨2*i+1, _⟩` (Analytification:257/261).
- Section-side transplants: `finiteLineComplexPointLineIndex`, `finiteLineComplexPoint_on_line`, `finiteLineComplexPoint_on_line_iff`, `finiteLineComplexPoint_line_chart` (the `D₊`-membership form of the chart-pair law).

### 1.2 FILE 1 — the restriction machinery (CoreBasic + CoreTransport)

§0 `complexBase_preimage_eq_top_of_mem`:
```
lemma complexBase_preimage_eq_top_of_mem {Y : Scheme} (p : complexBase ⟶ Y) (U : Y.Opens)
    (h : ∀ x : complexBase, p.base x ∈ U) : p ⁻¹ᵁ U = ⊤
```
Proof: `le_antisymm le_top` + pointwise through the pin's TODO'd membership dance `rw [← SetLike.mem_coe]; simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]` in `first | … | …` two-shot form (no `x ∈ f ⁻¹ᵁ U ↔ …` lemma exists in the pin).

§1 `sectionInto` + triangle:
```
noncomputable def sectionInto {Y : Scheme} (p : complexBase ⟶ Y) (U : Y.Opens)
    (hpre : p ⁻¹ᵁ U = ⊤) : complexBase ⟶ U.toScheme :=
  (Scheme.topIso complexBase).inv ≫ p.resLE U ⊤ (le_of_eq hpre.symm)
theorem sectionInto_ι … : sectionInto p U hpre ≫ U.ι = p
```
(rides pin `Scheme.topIso`/`Scheme.Hom.resLE`/`resLE_comp_ι`/`toIso_inv_ι`).

§2 The chart leg + its factorization:
```
noncomputable def chartLeg (M) (j : Fin (2*M)) (p : ComplexPoint (finiteLineWorld M))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (lineGrading M) (lineQuotientMap M (MvPolynomial.X j))) = ⊤) :
    complexBase ⟶ Spec (CommRingCat.of (HomogeneousLocalization.Away (lineGrading M)
      (lineQuotientMap M (MvPolynomial.X j)))) :=
  sectionInto p.1 (Proj.basicOpen …) hpre ≫ (Proj.basicOpenIsoSpec (lineGrading M) …
    (lineCoverHomogeneousOneQ M j) zero_lt_one).hom
theorem chartLeg_awayι … : chartLeg M j p hpre ≫ Proj.awayι (lineGrading M) … (lineCoverHomogeneousOneQ M j) zero_lt_one = p.1
```
`chartLeg_awayι`'s proof shape is the wave-9-I/9-J **rewrite-engine kill**: after two CI-confirmed green steps
(`rw [chartLeg, hassoc]`), NO further `rw` at the iso-triangle seam (the `U.toScheme` spellings are defeq at
default transparency only, and `kabstract`'s implicit-transparency typecheck rolls the rewrite back — "target
expression is not type-correct" class, twice). The kill: (1) `htri` — the iso-triangle `(basicOpenIsoSpec).hom ≫
Proj.awayι = (Proj.basicOpen …).ι` proved on the pure Proj side (`← Proj.basicOpenIsoSpec_inv_ι,
Iso.hom_inv_id_assoc`); (2) `hassoc` — the fully-explicit term-mode `CategoryTheory.Category.assoc _ _ _`; (3) close
by TERM-MODE `Eq.trans (congrArg (fun w => sectionInto … ≫ w) htri) (sectionInto_ι …)`.

§3 The reading:
```
noncomputable def chartReading (M) (j) (p) (hpre) :
    HomogeneousLocalization.Away (lineGrading M) (lineQuotientMap M (MvPolynomial.X j)) →+* ℂ :=
  (Spec.homEquiv (R := …) (S := CommRingCat.of ℂ) (chartLeg M j p hpre)).hom
theorem chartReading_mem … : ∀ c : ℂ, chartReading M j p hpre (chartRingHom M j c) = c
```
(`chartReading_mem` = the green `chartPointHomOf_section` calc run in REVERSE: section property `p.2` +
`chartLeg_awayι` + the green chart square `chart_awayι_comp'` + `Spec.preimage_comp/preimage_map/preimage_id` +
`CommRingCat.hom_ext`). `theorem chartReading_eval … : chartReading M j p hpre = chartEvalRingHom M j (chartReading M j p hpre (chartRatio M j))` — the coordinate identity (green `chartPointSpace_eval` at the constructed chart point).

§4 The six AUTHORED BRIDGES (CoreTransport, all `private`, all designated CI repair points):

1. `specMap_ofHom_base_apply (g : A →+* ℂ) (z : complexBase) : (Spec.map (CommRingCat.ofHom g)) z = PrimeSpectrum.comap g z` — show-`rfl` defeq (green precedent `finiteLineCycle_apply_ideal`).
2. `chartLeg_map (M) (j) (p) (hpre) : chartLeg M j p hpre = Spec.map (CommRingCat.ofHom (chartReading M j p hpre))` — the affine faithfulness: `CommRingCat.hom_ext`+`rfl` then `Spec.map_preimage`.
3. `chartLeg_apply_ideal_comap … : ((chartLeg M j p hpre) x).asIdeal = Ideal.comap (chartReading M j p hpre) x.asIdeal` — bridges 1+2.
4. `psMem_basicOpen (q : Spec (CommRingCat.of R)) (s : R) : q ∈ PrimeSpectrum.basicOpen s ↔ s ∉ q.asIdeal := Iff.rfl` — the affine twin of pin `Proj.mem_basicOpen`.
5. `isLocElem_eq_chartRatio (M) (j) : …isLocalizationElem (lineCoverHomogeneousOneQ M j) (lineCoverHomogeneousOneQ M (linePartner M j)) = chartRatio M j` — `val_injective` + `Away.val_mk` + green `chartRatio_val` + `pow_one`.
6. `away_membership_iff (M) (j) (q₀ : Spec …) : lineQuotientMap M (MvPolynomial.X (linePartner M j)) ∈ (Proj.awayι … q₀).asHomogeneousIdeal.toIdeal ↔ chartRatio M j ∈ q₀.asIdeal` — pin `awayι_preimage_basicOpen` (the named-argument spine `f/f_deg/g_deg/hm/hm'` at `zero_lt_one`) + bridges 4,5 + the pin's TODO'd dance, both directions.

The two §4 public discharges (the branch-decision engines):
```
theorem chartReading_ratio_eq_zero_of_mem (M) (i : Fin M) (p) (x)
    (hmem : lineQuotientMap M (MvPolynomial.X (lineLeftChart M i)) ∈ (finiteLineComplexPointImage M p x)….toIdeal)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen … (X (lineRightChart M i))) = ⊤) :
    chartReading M (lineRightChart M i) p hpre (chartRatio M (lineRightChart M i)) = 0
```
Chain: image point = away-extension of the leg's image point (`chartLeg_awayι` + `Scheme.Hom.comp_apply`) →
partner identification `linePartner_right_eq_left` (`linePartner_val_odd` + `omega`) → bridge 6 transport →
bridge 3 kernel receipt → `Ideal.mem_comap` → `Ideal.eq_bot_or_top`+`isPrime.ne_top`+`Ideal.mem_bot` (the
one-point base's ideal is ⊥).
```
theorem chartPoint_right_zero_mem (M) (i : Fin M) (x) :
    lineQuotientMap M (MvPolynomial.X (lineLeftChart M i)) ∈ (finiteLineComplexPointImage M (chartPoint M (lineRightChart M i) 0) x)….toIdeal
```
The reciprocal direction: `chartPointHomOf`-defeq unfolding + bridge 1 + bridge 6 (←) fed by green
`chartEvalRingHom_chartRatio` at coordinate 0.

### 1.3 FILE 2 §0 — the discharge bridges (Bridges file, public)

1. `complexBase_subsingleton : Subsingleton ↥complexBase := inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ℂ)))` — R6 law: every base-point transport is `Subsingleton.elim`, never bare `rfl`.
2. `basicOpen_of_avoids` — 2-line re-derivation (PointsGate keeps it private; the battle map sanctions the re-derivation).
3. `psMem_basicOpen` (private twin, `Iff.rfl`).
4. `isLocElem_self (M) (j) : …isLocalizationElem (lineCoverHomogeneousOneQ M j) (lineCoverHomogeneousOneQ M j) = 1` — the `f^1/f^1 = 1` value computation (`mk_self_frac` pattern verbatim: `val_injective`, `Away.val_mk`, `val_one`, `Localization.mk_self`).
5. `awayι_mem_basicOpen_self (M) (j) (q₀) : (Proj.awayι … zero_lt_one) q₀ ∈ Proj.basicOpen (lineGrading M) (lineQuotientMap M (MvPolynomial.X j))` — **THE CRUX of the constructive half** (LAW-1's "the point `chartPoint (left, c)` has image in the left chart's basicOpen" seam): `awayι_preimage_basicOpen` at `g := f` → element = 1 (bridge 4) → `psMem_basicOpen` → `Ideal.eq_top_iff_one`+`PrimeSpectrum.isPrime.ne_top` (the pin's `denom_notMem` finisher) → the TODO'd dance.
6. `right_avoids_of_left_mem (y) (hmem : [left chart var] ∈ y's ideal) : [right chart var] ∉ y's ideal` — cover witness + `finiteLinePointLineIndex_of_avoids` + parity trichotomy `omega` (twin of `finiteLinePoint_avoids_chartPair`).
7. `left_preimage_of_avoids (p) (x) (i) (hmem : avoids left) : p.1 ⁻¹ᵁ (Proj.basicOpen … (X (lineLeftChart M i))) = ⊤` — FILE 1 §0 + one-point transport.
(+ `right_preimage_of_left_mem` in InverseA — the none-case preimage through bridge 5.)
(+ `chartPoint_avoids (j) (c) (x) : [chart's own var] ∉ (finiteLineComplexPointImage M (chartPoint M j c) x)….toIdeal` — the `chartPointHomOf`-defeq unfolding + CRUX bridge + `Proj.mem_basicOpen`/`HomogeneousIdeal.mem_iff` read-back.)

### 1.4 FILE 2 §1 — the forward map (InverseA)

```
noncomputable def finiteLinePointsGateForwardIndex (M) (p : ComplexPoint (finiteLineWorld M)) : Fin M :=
  finiteLineComplexPointLineIndex M p (default : complexBase)

noncomputable def finiteLinePointsGateForwardOption (M) (i : Fin M) (p) : Option ℂ :=
  if h : [left chart var of line i] ∉ (image point at default)….toIdeal then
    some (chartReading M (lineLeftChart M i) p (left_preimage_of_avoids M p (default) i h)
      (chartRatio M (lineLeftChart M i)))
  else none

noncomputable def finiteLinePointsGateForward (M) :
    ComplexPoint (finiteLineWorld M) → (Sigma (fun _ : Fin M => Option ℂ)) :=
  fun p => ⟨finiteLinePointsGateForwardIndex M p,
    finiteLinePointsGateForwardOption M (finiteLinePointsGateForwardIndex M p) p⟩
```
Branch discipline: `open Classical in` + `Classical.propDecidable` `dite` — NEVER `split` (the disease
catalog's stale-Decidable law); later laws reduce only through explicit `simp only [dif_pos …] / [dif_neg …]`.
Geometric content: on line `i` (variables `X_{2i}, X_{2i+1}`), `[a:b]` with `a ≠ 0` reads `b/a` through the left
chart; `a = 0` (right-chart only) reads `∞ = none`.

### 1.5 FILE 2 §2 — the inverse laws (InverseA + InverseB)

The mono-counit machinery (InverseA):
```
theorem chartLeg_map (M) (j) (p) (hpre) : chartLeg M j p hpre = Spec.map (CommRingCat.ofHom (chartReading M j p hpre))  -- re-derived for ARBITRARY p
theorem chartLeg_eq_of_chartPointHomOf (M) (j) (h : chartPointSpace M j) (hpre : (chartPointHomOf M j h) ⁻¹ᵁ … = ⊤) :
    chartLeg M j ⟨chartPointHomOf M j h, chartPointHomOf_section M j h⟩ hpre = Spec.map (CommRingCat.ofHom h.val)
```
KEY LEMMA route: `rw [← CategoryTheory.cancel_mono (Proj.awayι …), chartLeg_awayι …]; rfl` — mono-cancellation
on `awayι` (pin's own `cancel_mono` idiom, `Mono` off the pinned `IsOpenImmersion` instance). Corollaries:
`chartLeg_eq_chartPoint` (at `chartPoint M j c`, via `chartPointSpaceEval`-defeq) and
`chartReading_of_chartPoint : chartReading M j (chartPoint M j c) hpre = chartEvalRingHom M j c` (+
`Spec.preimage_map` + `congrArg (·.hom)` finisher).

The two index receipts (InverseB):
```
theorem chartPoint_forwardIndex_lineLeftChart (i) (c) : finiteLinePointsGateForwardIndex M (chartPoint M (lineLeftChart M i) c) = i
theorem chartPoint_forwardIndex_lineRightChart (i) : finiteLinePointsGateForwardIndex M (chartPoint M (lineRightChart M i) 0) = i
```
Route: `chartPoint_avoids` → `finiteLinePointLineIndex_of_avoids` → `(2i)/2 = i` / `(2i+1)/2 = i` by `omega`.

LAW-R (the right-inverse):
```
theorem finiteLinePointsGateForward_coordPoint (M) :
    ∀ z : (Sigma (fun _ : Fin M => Option ℂ)), finiteLinePointsGateForward M (coordPoint M z) = z
```
`some`-case: `rw [show finiteLinePointsGateForward … = ⟨index, option⟩ from rfl]` (full-spelling unfold),
`rw [chartPoint_forwardIndex_lineLeftChart]`, `rw [show finiteLinePointsGateForwardOption … = (dite …) from rfl]`,
`simp only [dif_pos (chartPoint_avoids …)]`, `rw [chartReading_of_chartPoint, chartEvalRingHom_chartRatio]`.
`none`-case: the same at the right chart with `dif_neg` fed by `chartPoint_right_zero_mem`.

LAW-L (the left-inverse):
```
theorem coordPoint_finiteLinePointsGateForward (M) :
    ∀ p : ComplexPoint (finiteLineWorld M), coordPoint M (finiteLinePointsGateForward M p) = p
```
`by_cases` on the branch condition; SOME-CASE: `Subtype.ext`, then the morphism chain
`e1 (rfl : chartPoint.1 = Spec.map (chartEvalRingHom …) ≫ awayι)` ⟶ `chartReading_eval` ⟶ `chartLeg_map`
⟶ `chartLeg_awayι`, assembled by `congrArg`/`Eq.trans` at full spellings (the wave-68 full-spelling discipline:
no `have`-bound locals in matching positions — a `have`-bound local is opaque to defeq). NONE-CASE: same chain at
the right chart with `chartReading_ratio_eq_zero_of_mem` supplying the value 0.

### 1.6 FILE 2 §3–§4 — the gate and the kill shot (Discharge file)

```
noncomputable def finiteLinePointsGate (M) [NeZero M] : FiniteLinePointsGate M :=
  ⟨finiteLinePointsGateForward M, coordPoint M,
    coordPoint_finiteLinePointsGateForward M, finiteLinePointsGateForward_coordPoint M⟩

noncomputable def finiteLineAnalytificationUnconditional (M) [NeZero M] : AnalytificationData (finiteLineWorld M) :=
  finiteLineAnalytificationOfGate M (finiteLinePointsGate M)

theorem finiteLineAnalytificationUnconditional_space (M) :
    (finiteLineAnalytificationUnconditional M).space = TopCat.of (sphereUnionSpace M) :=
  finiteLineAnalytificationOfGate_space M (finiteLinePointsGate M)     -- itself rfl

theorem native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree (M) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2) :
    NativeGSTSingleFoldOrbitLaw (finiteLineWorld M)
      (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M)
        (finiteLineAnalytificationUnconditional_space M) ω) :=
  show NativeGSTSingleFoldOrbitLaw … (finiteLineHodgeDataHonest M
      (finiteLineAnalytificationOfGate M (finiteLinePointsGate M))
      (finiteLineAnalytificationOfGate_space M (finiteLinePointsGate M)) ω) from
    native_GST_single_fold_orbit_law_finiteLine_unconditional M (finiteLinePointsGate M) ω
```
The kill shot is ONE substitution: the gate-free spellings differ from the gate-form spellings only by the two
§4 deltas, and the `show`-bridge states the gate-form spelling explicitly (wave-68 full-spelling discipline).

---

## SECTION 2 — THE IDEAL-EXCHANGE TWIN (the W-gate mirror: `QuadricRulingPointSwap`)

All statements live in namespace `GSTFiniteLineCycleCorrespondence` (Basic → Action → Operators →
Correspondence). The actor is the M-cycle `finiteLineCycle M = Proj.map (lineRotateGraded M)
(lineRotate_irrelevant_le M)`, an iso (`finiteLineCycle_isIso`), with inverse `finiteLineCycleInv M = Proj.map
(lineRotateInvGraded M) …`. The graded rotation is `lineRotateGraded M : lineGrading M →+*ᵍ lineGrading M` —
the descent of `lineRename M = MvPolynomial.renameEquiv ℂ (blockRot M)` (block rotation `a ↦ (a+2) mod 2M`, i.e.
`cyclicSucc` on blocks) along the cross ideal.

### 2.1 §2a — the ideal-level battle (Action file)

```
private theorem blockRot_blockVarLeft (M) (i) : (blockRot M (blockVarLeft M i)).val / 2 = (cyclicSucc M i).val
```
The ONLY new arithmetic in §2a: the no-wrap/wrap case split (`2i+2 < 2M` vs `2M ≤ 2i+2`; in the wrap case
`2i+2 = 2M` exactly since `i < M`, both sides 0), everything else green `blockRot`/`blockVarLeft` lemmas.

```
private theorem lineGenericIdeal_le_comap_rotate (M) (i : Fin M) :
    lineGenericIdeal M i ≤ (lineGenericIdeal M (cyclicSucc M i)).comap (lineRotateGraded M)
```
THE SPAN RECEIPT (+2 SHIFT): `rw [lineGenericIdeal, Ideal.span_le]; rintro _ ⟨b, rfl⟩`; `Ideal.mem_comap`;
`lineRotateHom_mk` (the descent square: `lineRotateHom M (lineQuotientMap M t) = lineQuotientMap M (lineRename M t)`
by `rfl`) + `lineRename_X` (variable action `X_b ↦ X_{blockRot b}`); then `mem_lineGenericIdeal M (cyclicSucc M i)`
by contradiction: `blockRot_sameBlock` (iff!) forces the rotated variable into the `cyclicSucc` block.

```
private theorem lineGenericIdeal_le_comap_rotateInv (M) (i) :
    lineGenericIdeal M i ≤ (lineGenericIdeal M (cyclicPred M i)).comap (lineRotateInvGraded M)
```
The Inv-mirror (−2 SHIFT): same route through `lineRotateInvHom_mk` + `renameEquiv_apply`/`rename_X`, folding the
symmetric pair by `Equiv.symm_apply_apply` before the block comparison.

```
theorem finiteLineCycle_apply_ideal (M) (x : finiteLineScheme M) :
    ((finiteLineCycle M) x).asHomogeneousIdeal = x.asHomogeneousIdeal.comap (lineRotateGraded M)
```
L1: the point-action at the ideal level — the whole equation is DEFINITIONAL: `finiteLineCycle = Proj.map
(lineRotateGraded …)`, whose underlying point function is the pin's `ProjectiveSpectrum.comapFun`, first field
`p.1.comap f`; the coercion chain `coe f := f.base` → `sheafedSpaceMap` → `comap`'s `toFun` → `comapFun` closes by
`rfl` (the pin's own `map_preimage_basicOpen` precedent). Proof: the show-bridge `rfl` at default transparency
(keeps the defeq burden inside the single `rfl` check). Private Inv-mirror: `finiteLineCycleInv_apply_ideal`.

```
theorem lineRotate_commap_genericIdeal →  (exact spelling:) 
theorem lineRotate_comap_genericIdeal (M) (j : Fin M) :
    (lineGenericHomogeneousIdeal M j).comap (lineRotateGraded M) = lineGenericHomogeneousIdeal M (cyclicPred M j)
```
L2: the block-ideal permutation. `HomogeneousIdeal.ext` + `HomogeneousIdeal.toIdeal_comap` + the two
`lineGenericHomogeneousIdeal_toIdeal` `rfl`s; the two inclusions: ≥ is the span receipt re-indexed by
`cyclicSucc (cyclicPred j) = j`; ≤ elementwise via the graded roundtrip `lineRotateInvGraded_comp` +
`GradedRingHom.id_apply`, then the −2 span receipt. Private Inv-mirror: `lineRotateInv_comap_genericIdeal` (j ↦
`cyclicSucc j`).

```
theorem finiteLineCycle_genericPoint (M) (j : Fin M) :
    finiteLineCycle M (lineGenericPoint M j) = lineGenericPoint M (cyclicPred M j)
```
L3: THE POINT-ACTION RECEIPT. Route: `projectiveSpectrum_ext` (ideal equality ⇒ point equality) fed by the
term-mode `Eq.trans` of L1@`lineGenericPoint M j` and L2 — composition in term mode so no re-elaborated `rw`
atom ever touches the `.X`-typed goal. Inv-mirror: `finiteLineCycle_genericPoint_inv` (j ↦ `cyclicSucc j`).

### 2.2 §2b — the order-level lemmas (Action file)

All under `attribute [local instance] specializationOrder`:
- **L4** `finiteLineCycle_mono (M) {x y} (h : x ≤ y) : finiteLineCycle M x ≤ finiteLineCycle M y` — `le_iff_ideal` + L1 + `Ideal.comap_mono`.
- `finiteLineCycle_inj` — Inv roundtrip (`finiteLineCycleInv_apply`).
- `finiteLineCycle_reflect (h : cycle x ≤ cycle y) : x ≤ y` — undo the comap by comapping with the inverse rotation: `Ideal.comap_comap` (rfl) + `lineRotateHom_comp_inv` (quotient-level roundtrip) + `Ideal.comap_id`.
- `finiteLineCycleInv_mono`, `finiteLineCycle_strictMono` (mono+reflect), `finiteLineCycle_strictReflect`.
- **L5** `finiteLineCycle_coheight (M) (x) : Order.coheight (finiteLineCycle M x) = Order.coheight x` — `Order.coheight_eq_of_strictMono (finiteLineCycle M) (finiteLineCycle_strictMono M) ?_ x` with the strict-lift witness `⟨finiteLineCycleInv M b, finiteLineCycle_strictReflect …, finiteLineCycle_apply_inv M b⟩`.
- **L6** `finiteLineCycle_componentIndex (M) (x : CodimensionPoint (finiteLineWorld M).X 1) : lineIndexOfGeneric M (lineComponentOf M ⟨(finiteLineCycle M) x.1, (finiteLineCycle_coheight M x.1).trans x.2⟩) = cyclicPred M (lineIndexOfGeneric M (lineComponentOf M x))` — strict-below receipt: `lineComponentOf_above` ⇒ strict ⇒ `finiteLineCycle_strictMono` ⇒ L3 ⇒ `lineComponentOf_unique` ⇒ `lineIndexOfGeneric_lineGenericPoint`.

### 2.3 §1 — the residue-degree receipt (Basic file)

- `finiteLineCycleEndo M : ComplexSchemeEndomorphism (finiteLineWorld M)` := ⟨hom := finiteLineCycle, over_base := finiteLineCycle_over_base⟩.
- `finiteLineCycleInv_apply / finiteLineCycle_apply_inv (x) : … = x` — `← Proj.map_comp` + `map_id_of_eq (lineRotateGraded_comp_inv M) _` (the `subst`-transport bridge for `Proj.map_id`'s dependent second argument) + `congrArg (fun f => f x)` descent + `Scheme.Hom.comp_apply` (NOTE: `Scheme.Hom.id_apply` does NOT exist in this Mathlib; the id-application closes by `rfl`).
- `finiteLineCycle_residueFieldMap_bijective (x) : Function.Bijective (Scheme.Hom.residueFieldMap (finiteLineCycle M) x)` — `haveI := finiteLineCycle_isIso M; exact ConcreteCategory.bijective_of_isIso _` (the wave-9-Q route: the pre-split hand-rolled `residueFieldCongr` transport chains were RETIRED — their rewrite patterns fire wrongly; the §0 #check sweep makes the pinned residue-field API's true signatures a log receipt).
- `finiteLineCycle_pointResidueWeight (x) : pointResidueWeight (finiteLineCycle M) x = 1` — surjectivity of the residue map ⇒ `finrank_eq_one_iff_of_nonzero'` (the green finrank pattern); the `dsimp only [pointResidueWeight, Scheme.Hom.residueDegree]` surgery replaces the dying `show`+`rw` delta.

### 2.4 §3 — the two letters (Operators + Correspondence files)

Operators (gate-formed; `FiniteLinePointsGate M` stays a parameter — the frozen gate-form discipline):
- `finiteLineGate_cohomology_two_defeq (gate) : RationalSingularCohomology (finiteLineAnalytificationOfGate M gate) 2 = singularCohomologyOf (TopCat.of (sphereUnionSpace M)) 2` — THE delta-chain receipt every §3 unification rides.
- `finiteLineCycleLetterOpOne (gate) : RationalSingularCohomology … 2 →ₗ[ℚ] … := cohomologyPullbackOf (sphereCycle M) 2` — the weight-one operator IS the M-cycle pullback, definitionally.
- `finiteLineCycleLetterOpOne_transport … : OpOne (sphereUnionCoe … u) = sphereUnionCoe … ((cohomologyPullbackOf (sphereCycle M) 2) u)` — the `hRop`-shape transport (definitional at the gate form).
- `finiteLineCycleLetterOpOne_rotate (gate) (ω) (j) : OpOne (spherePointClassWorld … j) = spherePointClassWorld … (cyclicPred M j)` — via transport + green `cycle_pointClass`.
- `finiteLineCyclePrecompSucc (M) : (Fin M → ℚ) →ₗ[ℚ] (Fin M → ℚ)` := `fun v k => v (cyclicSucc M k)`; `finiteLineCyclePrecompSucc_single (j) : … (Pi.single j 1) = Pi.single (cyclicPred M j) 1` — the singleton rotation (two if-conditions are the same equation, closed by `cyclicPred_cyclicSucc`/`cyclicSucc_cyclicPred`).
- `finiteLineCycleLetterOpZero (gate) : … 0 →ₗ[ℚ] … 0` := `(componentCohomologyZeroEquivFinM …).symm ∘ₗ precompSucc ∘ₗ (componentCohomologyZeroEquivFinM …)` — the component-iso conjugate of the index shift (degree-0 rotation as pure linear algebra).
- `finiteLineCycleLetterOpZero_rotate (gate) (ω) (j) : OpZero (sphereComponentClass … j) = sphereComponentClass … (cyclicPred M j)` — `hEq : sphereComponentClass … j = (Equiv …).symm (Pi.single j 1) := rfl` + `LinearEquiv.apply_symm_apply` + the singleton rotation.

Correspondence (the realized letters):
```
noncomputable def finiteLineCycleLetterOne (M) (gate) (ω) :
    RealizedFiniteClosedCorrespondence (finiteLineWorld M) (finiteLineHodgeDataHonest M …) 1 where
  geometry := FiniteClosedCorrespondence.graphCorrespondence (finiteLineCycleEndo M)
  cohomologyOperator := finiteLineCycleLetterOpOne M gate
  realizes_on_points := …
```
The `realizes_on_points` chain (weight one): coheight of image (L5 + `x.2`) → `graphCorrespondence_nativePointImage_eq`
→ `nativePointPushforward_eq` + residue weight 1 → the honest atom formula `honestCycleClassOne_atom` at image and
source → L6 index rotation → the honest world bridges `honest_pointClass_eq_world` at both indices → the
operator's rotation closes the equation (`simp only [himg, hpush, hw, one_smul, hatomImg, hidx, hbridgeImg,
hatom, hbridge, hrot]` + a final `congrArg`/`trans`). `finiteLineCycleLetterZero` mirrors at weight 0 (L3 read
through `lineIndexOfGeneric_spec`, `honestCycleClassZero_atom`, `honest_componentClass_eq_world`,
`finiteLineCycleLetterOpZero_rotate`). Letter-spelled rotations: `finiteLineCycleLetterOne_rotate` /
`finiteLineCycleLetterZero_rotate` (the field projection is definitionally the operator).

**Twin verdict for the quadric W-gate**: the σ-exchange map (swapping the two ruling generic points) must
transpose: L1 (`finiteLineCycle_apply_ideal` — the comap defeq at `Proj.map`), the span receipts (the two
inclusion directions), L2 (the ideal permutation `P_A ↔ P_B`), L3 (the point-action `σ (η_A) = η_B`, `σ (η_B) =
η_A` — a 2-cycle instead of the M-cycle), plus L4/L5 (mono/coheight — σ is an involution iso) and the
residue-weight-one receipt (`pointPair_residueWeight` in the finite-point lane is the 0-dimensional precedent).

---

## SECTION 3 — THE COHEIGHT TEMPLATES (the G5 chain war)

All in `GSTFiniteLinePointAlgebra.lean` (namespace `GSTFiniteLinePointAlgebra`), the honest prime lattice of
`Proj (lineGrading M)`. THE EXPLICIT CHAIN IS NOT (0) ⊂ (X_i) ⊂ … — it is the **block chain**: outside-block-i
variables ⊂ + right-variable, i.e. `lineGenericIdeal M i < lineClosedIdealAt M i`, generic points at coheight 0
(maximal), closed points at coheight 1, nothing between (elementary descent, NO Krull-height machinery).

### 3.1 The retraction engines (§0–§1)

- `blockVarLeft M i = ⟨2*i, _⟩`, `blockVarRight M i = ⟨2*i+1, _⟩`, `mem_block_iff : (a = 2i ∨ a = 2i+1) ↔ a/2 = i` (omega).
- `blockProjAt M i : lineRing M →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval (blockVarFamily M i)` — the two-variable dehomogenization (`X_{2i} ↦ Y`, `X_{2i+1} ↦ Z`, others 0); `blockInclAt M i` its section (`blockProjAt_comp_blockInclAt = AlgHom.id`).
- `projectorIdeal M i := span (X a - blockInclAt (blockProjAt (X a)))`; `sub_projector_mem : q - blockInclAt (blockProjAt q) ∈ projectorIdeal` (the projector-congruence route: two algebra maps agree on variables ⇒ `Ideal.Quotient.eq`).
- **`ker_blockProjAt (i) : RingHom.ker (blockProjAt M i).toRingHom = outsideIdealRing M i`** — kernel law: ⊆ via projector-collapse (kernel element ⇒ projector 0 ⇒ element ∈ projector ideal ≤ outside ideal), ⊇ via `blockProjAt_X_outside`.
- `blockProjQuotAt M i : lineQuotient M →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := Ideal.Quotient.liftₐ (crossIdeal M) (blockProjAt M i) …` — the descended retraction; `blockProjQuotAt_mk : … = blockProjAt M i t := rfl`.
- **`mem_lineGenericIdeal_iff (i) (y) : y ∈ lineGenericIdeal M i ↔ blockProjQuotAt M i y = 0`** — the kernel characterization at the generic ideal (surjectivity `lineQuotientMap_surjective` + `Ideal.map_span` + `← Set.range_comp`).
- **`lineGenericIdeal_isPrime (i) : (lineGenericIdeal M i).IsPrime`** — 1 ∉ (would read 1 = 0 under the retraction) + mul via the `mem_lineGenericIdeal_iff` transport to `MvPolynomial (Fin 2)` (a domain).
- The closed-point twin at every line: `blockProjClosedAt M i : lineRing M →ₐ[ℂ] MvPolynomial (Fin 1) ℂ` (`X_{2i} ↦ X`, else 0), `ker_blockProjClosedAt = closedOutsideIdealRingAt`, `blockProjClosedQuotAt`, `mem_lineClosedIdealAt_iff`, `lineClosedIdealAt_isPrime`.

### 3.2 The points and the order bridge (§2–§3)

- `lineGenericHomogeneousIdeal M i : HomogeneousIdeal (lineGrading M)` (span of degree-one images, `Ideal.homogeneous_span`); `lineGenericPoint M i : finiteLineScheme M` := ⟨asHomogeneousIdeal := …, isPrime := lineGenericIdeal_isPrime, not_irrelevant_le := …⟩; same for `lineClosedPointAt M i` ([1:0] on line i); `lineGenericPoint_asIdeal / lineClosedPointAt_asIdeal : rfl`.
- **`projectiveSpectrum_ext {R σ 𝒜} {x y : ProjectiveSpectrum 𝒜} (h : x.asHomogeneousIdeal = y.asHomogeneousIdeal) : x = y`** — proof-irrelevance on the propositional fields (obtain ⟨I,_,_⟩, ⟨J,_,_⟩, subst, rfl).
- **`le_iff_ideal (x y) : x ≤ y ↔ y.asHomogeneousIdeal.toIdeal ≤ x.asHomogeneousIdeal.toIdeal`** — the ORDER BRIDGE (specialization = reverse ideal inclusion) via `ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure` + `vanishingIdeal_singleton` + `mem_zeroLocus`.
- `homogeneous_pos_mem_span_X`, `irrelevant_le_of_mem_variables`, `exists_variable_not_mem (y) : ∃ a, [X a] ∉ y's ideal` (the cover; by-contra + not_irrelevant_le) — the three substrate lemmas every cover argument rides.
- **`eq_lineGenericPoint_of_le (i) (y) (hy : y's ideal ≤ lineGenericIdeal M i) : y = lineGenericPoint M i`** — maximality of the generic points (cover witness + crossMul + primality; the second branch kills `X_{2i} ∈ y` via `lineQuotientMap_X_pair_not_mem`).

### 3.3 The coheight receipts (§4–§5)

- **`lineGenericPoint_coheight (i) : Order.coheight (lineGenericPoint M i) = 0`** — `Order.coheight_eq_zero.mpr (fun z hle => …)` + `eq_lineGenericPoint_of_le`. USAGE SHAPE: `coheight_eq_zero` + maximality.
- `lineClosedIdealAt_eq_supAt : lineClosedIdealAt M i = lineGenericIdeal M i ⊔ Ideal.span {lineQuotientMap M (X (blockVarRight M i))}` — the explicit chain step (sup decomposition).
- **`no_intermediate_pointAt (i) (y) (hgen : lineGenericIdeal M i < y's ideal) (hstrict : y's ideal < lineClosedIdealAt M i) : False`** — THE NO-INTERMEDIATE LAW. Shape: transport to ℂ[Y,Z] through the SURJECTIVE block-i retraction (`blockProjQuotAt` roundtrip `hsurj`); `ybar := Ideal.map … y's ideal` is prime (`Ideal.mem_map_iff_of_surjective` + primality up and down), nonzero (strictness side), ≤ the principal (Z) (image of the closed ideal IS `(Z)`, computed by the two-block case split), ≠ (Z) (else the closed ideal ⊆ y's, contradicting strictness); then **ELEMENTARY DESCENT**: `hge` (multiplying by Z raises `totalDegree` by 1, via `Finset.exists_mem_eq_sup` support-shift), `hkill` (induction on the degree bound: f ∈ ybar ⇒ f = Z·g with g ∈ ybar by primality, degree drops; base: degree-0 contradiction) ⇒ ybar = ⊥ ⇒ contradiction. NO Krull-height machinery anywhere.
- `lineClosedPointAt_lt : lineClosedPointAt M i < lineGenericPoint M i` — via `le_iff_ideal` + the two non-membership witnesses.
- **`lineClosedPointAt_coheight (i) : Order.coheight (lineClosedPointAt M i) = 1`** — lower bound `Order.coheight_add_one_le (lineClosedPointAt_lt) `+ `lineGenericPoint_coheight`; upper bound `Order.coheight_le_coe_iff` + `no_intermediate_pointAt` (any `w` strictly above must be the generic point); the ℕ∞ ↔ ℕ `ENat` arithmetic closes (`ne_top_iff_exists`, `natCast_le_natCast`).
- `lineGenericPoint_injective`; **`exists_eq_lineGenericPoint (η) (hη : Order.coheight η = 0) : ∃ i, η = lineGenericPoint M i`** (cover + `IsMax` from `coheight_eq_zero`); `lineIndexOfGeneric M (η : CodimensionPoint _ 0) : Fin M := Classical.choose …` + `lineIndexOfGeneric_spec : lineGenericPoint M (lineIndexOfGeneric M η) = η.1` + `lineIndexOfGeneric_lineGenericPoint (i) : … = i`; **`exists_unique_generic_above (x : CodimensionPoint _ 1) : ∃ η₀, x.1 < η₀.1 ∧ ∀ η, x.1 < η.1 → η = η₀`** (the exactly-one-generic law: two generics above ⇒ both containments ⇒ every variable inside ⇒ irrelevant contradiction); `lineComponentOf := Classical.choose …` + `lineComponentOf_above / lineComponentOf_unique`; `lineClosedPointAt_component (i) : lineComponentOf … = ⟨lineGenericPoint M i, _⟩`.
- `codimensionPointCycle_ne_zero {X p} (x) : codimensionPointCycle X p x ≠ 0` (the single-evaluator value receipt); the two honest seeds `lineHonestSeedZero/One M` at index 0 with `_ne` receipts.
- `finiteLineCycle_coheight` (Action file, Section 2.2 above) is the SECOND coheight engine: `Order.coheight_eq_of_strictMono` — the strictly-monotone-iso transport (no explicit chain at all). The finite-point twin `finitePoint_coheight` (FinitePointWorldCarrier:753) is the zero-dimensional engine: `IsArtinianRing.isPrime_iff_isMaximal` + maximal-below-maximal equality.

**Chain-war shape summary for G5**: the dimension engine is (a) an explicit retraction with a computed kernel
(`ker_blockProjAt`, `mem_…_iff`), (b) primality of the two ideals via the retraction's domain-target
(`MvPolynomial (Fin 2)/(Fin 1) ℂ`), (c) the strict chain step via sup decomposition + non-membership witnesses,
(d) the no-intermediate law by elementary degree descent through the surjective retraction, (e) coheight 0 by
maximality (`coheight_eq_zero`), coheight 1 by `coheight_add_one_le` + `coheight_le_coe_iff` + no-intermediate;
the alternative pure-order route (`coheight_eq_of_strictMono`) transports coheight along any strictly monotone
iso.

---

## SECTION 4 — THE X-AT-FINITE-LINE RECEIPTS (the unconditional GST law at every M ≥ 1)

### 4.1 The statement chain (three nested spellings)

1. **Gate-formed, arbitrary V** (GeneralMLaw:962): `native_GST_single_fold_orbit_law_finiteLine (M) (V : SmoothProjectiveComplexScheme) (hWX : V.X = finiteLineScheme M) (hWmap : …) (A) (hspace) (ω) (Z₀) (hZ₀) (Z₁) (hZ₁) (R₁) (hR₁) (R₀) (hR₀) : NativeGSTSingleFoldOrbitLaw V (finiteLineHodgeData M V A hspace ω Z₀ hZ₀ Z₁ hZ₁)` — one exact instantiation of the wave-60 green engine `native_GST_single_fold_orbit_law_of_sphereUnion_gate` (GSTPositiveDimensionalLawLanding:495).
2. **Gate-formed, actual world** (WorldDischarge:78): `native_GST_single_fold_orbit_law_finiteLineWorld (M) (A) (hspace) (ω) (Z₀) (hZ₀) (Z₁) (hZ₁) (R₁) (hR₁) (R₀) (hR₀) : NativeGSTSingleFoldOrbitLaw (finiteLineWorld M) (finiteLineHodgeData M …)` — `V/hWX/hWmap` GONE (the `rfl` world receipts).
3. **Gate-parameter, honest data** (UnconditionalSource:159): `native_GST_single_fold_orbit_law_finiteLine_unconditional (M) (gate : FiniteLinePointsGate M) (ω) : NativeGSTSingleFoldOrbitLaw (finiteLineWorld M) (finiteLineHodgeDataHonest M (finiteLineAnalytificationOfGate M gate) (finiteLineAnalytificationOfGate_space M gate) ω)` — GATE-A at the gate form, GATE-L (the two letters + rotations) and GATE-S (the seeds + equations) discharged unconditionally.
4. **Gate-free** (Discharge:206): `native_GST_single_fold_orbit_law_finiteLine_unconditional_gatefree (M) (ω) : NativeGSTSingleFoldOrbitLaw … (finiteLineHodgeDataHonest M (finiteLineAnalytificationUnconditional M) (finiteLineAnalytificationUnconditional_space M) ω)` — ONE substitution of the constructed gate (Section 1.6).

### 4.2 How the law is discharged (the input map, verbatim from UnconditionalSource:166)

```
native_GST_single_fold_orbit_law_of_sphereUnion_gate
  (M := M) (V := finiteLineWorld M)
  (H := finiteLineHodgeDataHonest M (finiteLineAnalytificationOfGate M gate) … ω)
  (hM := Nat.pos_of_neZero ‹_›)
  (hspace := finiteLineAnalytificationOfGate_space M gate)
  (ω := ω)
  (hone := finiteLineHodgeDataHonest_hone M …)          -- weight-1 slot = spanBigrading (rfl)
  (hstash := finiteLineHodgeDataHonest_hstash M …)      -- weights ≥2 = stashBigrading
  (R₁ := finiteLineCycleLetterOne M gate ω)
  (hR₁ := finiteLineCycleLetterOne_rotate M gate ω)    -- point-class family rotates by cyclicPred
  (Z₁ := lineHonestSeedOne M)
  (hZ₁ := finiteLineHodgeDataHonest_seed_one M …)       -- seed class = 0-th world point class
  (R₀ := finiteLineCycleLetterZero M gate ω)
  (hR₀ := finiteLineCycleLetterZero_rotate M gate ω)
  (Z₀ := lineHonestSeedZero M)
  (hZ₀ := finiteLineHodgeDataHonest_seed_zero M …)
```
Port-note laws: (LAW-A) the `hspace` slot rides the `finiteLineHodgeDataHonest.analytification ≡ A` rfl;
(LAW-S) the seed carriers ride `(finiteLineWorld M).X ≡ finiteLineScheme M` (`finiteLineWorld_hWX`);
(LAW-O) NO local `have A := …` abbreviations — a `have`-bound local is opaque to defeq; every sub-receipt at
FULL spellings `finiteLineAnalytificationOfGate M gate` / `…_space M gate` (the wave-68 full-spelling
discipline); `hspace` is a proof (any proof of the same Prop is defeq), the `A` slot is data (must be spelled in
full).

### 4.3 The engine's weight dispatch (GeneralMLaw §5–§9)

- Weight 0/1: the two SINGLE-LETTER certificates `finiteLineCertificateOne/Zero` (the identity Krylov matrix of
  the M-cycle letter — `span_range_cyclicIterate` closes the span against the designed fiber; `det = 1` never
  appears) + cyclicities (the green `sphereUnionCertificateOne/Zero_isKrylovCyclic` re-instantiated).
- Weights p ≥ 2: the stash engine (`rationalHodgeSubspace_stash_eq_bot` + `subsingleton_hodgeFiber_of_eq_bot`)
  — honestly dead, no cohomology vanishing anywhere.
- ω-DISCLOSURE: `ω` is only the family index; nonvanishing is needed ONLY for liveness (`finiteLinePointClass_ne_zero`/`_indep` at `hω : ω ≠ 0`), never for the law.

### 4.4 The X-source receipts (PrimitiveXSourceFamilies + PrimitiveXSource)

- Carriers: `finiteLineSourceZero M i := codimensionPointCycle _ 0 ⟨lineGenericPoint M i, lineGenericPoint_coheight M i⟩`; `finiteLineSourceOne M i := codimensionPointCycle _ 1 ⟨lineClosedPointAt M i, lineClosedPointAt_coheight M i⟩`.
- Class equations: `finiteLineSourceZero_class … = finiteLineComponentClass M … i` (atom formula + `lineIndexOfGeneric_lineGenericPoint`); `finiteLineSourceOne_class … = finiteLinePointClass M … ω i` (atom formula + `lineClosedPointAt_component` + index receipt).
- Independence: `finiteLineSourceZero_independent` (unconditional; `Pi.basisFun` singles under the H⁰ machine, `LinearMap.ker_eq_bot` + `EquivLike.injective`); `finiteLineSourceOne_independent (hω)` (fenced liveness).
- Source theorems: `finiteLine_universal_primitive_X_source_zero` (E-readout coordinates: `(componentCohomologyZeroEquivFinM A M (sphereUnion_cohomology_zero hspace)) α i`), `_one` (Classical-choice span witness), `_above` (vacuity: α = 0 at p ≥ 2, the stash dead fiber).
- Compilers: `finiteLineSourceCompilerZero` (explicit, computable content) / `finiteLineSourceCompilerOne` (Classical choice; `Classical.choice` the designated honesty marker), with `_correct` theorems for every class.
- Master package `the_universal_primitive_X_source_package` (8 conjuncts, ∀M ∀ω, at the CONSTRUCTED unconditional analytification, with the gate-free law as the last conjunct); fence-flip twins in FenceDischarge: `finiteLineSourceOne_independent_of_exists (hex : ∃ ω ≠ 0) : ∃ ω, ∀ M, …` and `the_unconditional_source_package_of_exists` (FENCE-Ω as the single named hypothesis; designated discharge route: the tetrahedron machine `GSTSphereTetrahedronCycle`+`GSTSphereNonzeroClass`).

---

## SECTION 5 — PER-FILE DIGEST (remaining files)

**GSTFiniteLineRing.lean** (367, CI-green substrate). Imports Mathlib + Homogeneous. Declares `lineRing M :=
MvPolynomial (Fin (2*M)) ℂ` (abbrev), `crossMonomials M` (the set `{X a * X b | a/2 ≠ b/2}`), `crossIdeal M :=
Ideal.span (crossMonomials M)`, `crossIdeal_isHomogeneous`, `lineQuotient M := lineRing M ⧸ crossIdeal M`,
`lineQuotientMap M : lineRing M →ₐ[ℂ] lineQuotient M` (`Ideal.Quotient.mkₐ`), `lineQuotientMap_mk`,
`lineQuotientMap_surjective`, `lineQuotientMap_eq_zero_iff`, **`lineGrading M n := Submodule.map
(lineQuotientMap M).toLinearMap (homogeneousSubmodule … n)`**, `mem_lineGrading`,
`lineQuotientMap_mem_lineGrading`, `lineGrading_gradedMonoid` (instance), `lineQuotient_component_congr`,
`coeAddMonoidHom_eq_lineQuotientMap_sum`, `lineGrading_isInternal : DirectSum.IsInternal (lineGrading M)`
(injective+surjective coeAddMonoidHom — the component machinery descended along the homogeneous ideal),
`lineGrading_gradedAlgebra` (instance, via `DirectSum.IsInternal.gradedAlgebra`). Role: the honest
degree-grading whose Proj is the world.

**GSTFiniteLineWorldCarrier.lean** (682, green). `finiteLineScheme M := Proj (lineGrading M)` (abbrev);
`finiteLineStructureMap M := Proj.toSpecZero ≫ Spec.map (algebraMap ℂ _)`; §2 block rotation:
`blockRotFn/blockRotInvFn/blockRot` (`a ↦ (a+2) mod 2M`), `blockRotFn_iterate_val`, `blockRotFn_pow
((blockRotFn M)^[M] = id)`, `blockRot_val_cases`, **`blockRot_sameBlock` (the IFF — the whole §2a/§5
combinatorics key)**; §3 ring rotation: `lineRename M := MvPolynomial.renameEquiv ℂ (blockRot M)` (a
ℂ-algebra EQUIV), `lineRename_X`, `lineRename_mem_crossIdeal`, `lineRotateHom M` (the descended quotient
automorphism via `Ideal.Quotient.liftₐ`), `lineRotateHom_mk (rfl)`, `lineRotateHom_comp_inv /
lineRotateInvHom_comp` (roundtrips, by `Ideal.Quotient.algHom_ext`), `lineRotateHom_bijective`,
`lineRotateHom_pow ((lineRotateHom M)^[M] = id)`; §4 graded rotation: **`lineRotateGraded M : lineGrading M →+*ᵍ
lineGrading M`** (+ `lineRotateInvGraded`), `lineRotateGraded_comp_inv / lineRotateInvGraded_comp`,
`lineRotateGraded_pow (g ^ M = id)`, `lineRotate_irrelevant_le / lineRotate_inv_irrelevant_le` (the
`Proj.map` hypotheses, via `mem_irrelevant_iff` + surjectivity), **`finiteLineCycle M / finiteLineCycleInv M`**
(`Proj.map` of the graded rotations), `map_id_of_eq` (the `subst`-bridge for `Proj.map_id`'s dependent
argument), **`finiteLineCycle_isIso`**; §5 the closed embedding: `lineFinEquiv (Fin (2M-1+1) ≃ Fin 2M)`,
`ambientQuotientHom`, `lineGradedQuotientHom : ProjectiveGrading (2*M-1) →+*ᵍ lineGrading M`,
`ambientQuotient_surjective`, `line_irrelevant_le`, **`finiteLineEmbedding M : finiteLineScheme M ⟶
projectiveSpace (2*M-1)`** (the `ProjectiveOverC` witness input).

**GSTFiniteLineClosedImmersion.lean** (344, wave 66 CI). The F2 certificate: `lineCoverHomogeneous /
lineCoverSpan` (the two `Proj.iSup_basicOpen_eq_top'` side conditions at the AMBIENT grading — the green
`span_cover`/`variables_homogeneous` twins), `lineCover_iSup`, `awayMap_surjective` (the away extension of a
surjective graded hom is surjective), `chart_closed` (the per-chart `Ideal.map ker` closed-image battle — twelve
corpus-green `Proj.basicOpenIsoSpec` homes), **`finiteLine_closedImmersion M : IsClosedImmersion
(finiteLineEmbedding M)`** (the `IsZariskiLocalAtTarget.of_iSup_eq_top` assembly).

**GSTFiniteLineOverBase.lean** (383, wave "R3/R1" CI). §General: `gradedZeroHom (g : 𝒜 →+*ᵍ ℬ) : (𝒜 0) →+* (ℬ 0)`,
`fromZeroRingHom_comp_awayMap` (the ring square: pushing degree-zero into the away-localization commutes with
the away-map), **`Proj_map_comp_toSpecZero (g) (hg) : Proj.map g hg ≫ Proj.toSpecZero 𝒜 = Proj.toSpecZero ℬ ≫
Spec.map (gradedZeroHom g)`** — THE base-naturality pin lemma (open-cover `hom_ext` on `mapAffineOpenCover`
charts + `awayι_comp_map` + `awayι_toSpecZero` + the ring square); §1 the constants triangles
(`lineGradedQuotientHom_gradedZero_algebraMap`, `lineRotateGraded_gradedZero_algebraMap` — both via
`SetLike.GradeZero.coe_algebraMap` + `.commutes`); §2 **`finiteLineEmbedding_over_base`** (R3) and
**`finiteLineCycle_over_base`** (R1); §3 **`finiteLineWorld M : SmoothProjectiveComplexScheme`** (the
F1+F2+F3 bundle) + `finiteLineWorld_hWX / finiteLineWorld_hWmap` (both rfl) + `finiteLineWorld_smooth /
finitePointWorld_projective`.

**GSTFiniteLineSmoothness.lean** (1120, wave 67). §1 `linePartner M j` (the other element of j's block;
`linePartner_val/val_even/val_odd`, `linePartner_ne`, `linePartner_block`, `linePartner_involution`);
§2 the cover twins `lineCoverHomogeneousOneQ / lineCoverHomogeneousQ / lineCoverAdjoin` (the
`Proj.iSup_basicOpen_eq_top'` inputs at the quotient grading); §3 `blockEval / blockEvalQuot` (the per-block
retraction, `blockEval_X`, cross-monomial kernel); §4-5 **`chart_awayι_comp'`** (the chart square:
`awayι ≫ structureMap = Spec.map (chartRingHom)`, via `Proj.awayι_toSpecZero` + `Spec.map_comp` fusion) and
`chart_awayι_comp` (the plug-facing binder form); §6 **`chartRingHom M j : ℂ →+* Away …`** :=
`fromZeroRingHom ∘ algebraMap`, `chartAlgebra` (instance); §6.5-§7 the away-fraction arithmetic
(`chartRatio M j := Away.mk … 1 (q (X (linePartner M j))) …`, `chartRatio_val`, `chartMap := aeval
(chartRatio)`, `away_mk_mul/add/cast`, `const_eval`, `mk_pow`, `monomial_eval`, `homogeneous_eval`,
`mk_self_frac`, `offblock_*`, `block_identity`, `chartMap_surjective`, `chartRetracts` (the polynomial
retraction), `chartRetracts_mk`, `chart_retract`, `chartMap_injective`, `chartEquiv`); §8 the smoothness
battle: `chart_smooth`, `chart_ringHom_smooth`, **`finiteLine_smoothness M : Smooth (finiteLineStructureMap M)`**
— the locality cascade with the BY-NAME universe-pinned instance kill
`@HasRingHomProperty.instIsZariskiLocalAtTarget.{0}` (the floating-universe disease of runs 44963149127+).

**GSTFiniteLineAnalytification.lean** (573, wave 3-C). §1 `finiteLineSpace M := TopCat.of (sphereUnionSpace M)`
+ `finiteLineSpace_coe (rfl)` + `finiteLineSpace_components`; §2 `sphereUnionCoordEquiv M : sphereUnionSpace M
≃ Σ _ : Fin M, Option ℂ` (slice-wise `riemannSphereEquiv`); §3 the chart arithmetic (`chartMap_C`,
`chartMap_X0`, `chartRetracts_chartRatio`, `polyEval_ext`); §4 `chartEvalRingHom`, `chartEval_chartRingHom`,
**`chartEvalRingHom_chartRatio (… c) : … (chartRatio M j) = c`**, `chartPointSpace` (the ℂ-linear ring-homs
subtype), `chartPointSpaceEval`, `chartPointSpace_comp`, `lineLeftChart / lineRightChart`, **`chartPointHomOf`**
(`Spec.map (ofHom h.val) ≫ Proj.awayι …`), **`chartPointHomOf_section`** (the section-property calc:
assoc-regroup → chart square → `Spec.map_comp` fusion → ℂ-linearity → `Spec.map_id`), `chartPoint`, `coordPoint`
(the constructive direction: `some c ↦ chartPoint (left) c`, `none ↦ chartPoint (right) 0`), **`chartPointSpace_eval`** (the affine classification; POINTWISE `C/add/mul_X` induction — the AlgHom-into-RingHom splice is
the retired draft route), **`chartPointSpaceEquiv M j : chartPointSpace M j ≃ ℂ`**; §5 **`FiniteLinePointsGate M :=
ComplexPoint (finiteLineWorld M) ≃ (Sigma (fun _ : Fin M => Option ℂ))`** (abbrev), **`finiteLineAnalytificationOfGate`**, **`finiteLineAnalytificationOfGate_space (rfl)`**, `finiteLineAnalytificationOfGate_components`.

**GSTFiniteLineHonestHodgeData.lean** (384). Local instance bridges (Module/AddCommGroup through
`singularCohomologyOf`, world compactness); `honestComponentLinear` (Finsupp.linearCombination of component
classes indexed by `lineIndexOfGeneric`), `honestCycleClassZero` (∘ `presentationOfNativeCycleLinear`),
`honestCycleClassZero_atom` (`presentationOfNativeCycle_point` + `Finsupp.linearCombination_single`); the
weight-one twins (`honestPointLinear` indexed by `lineIndexOfGeneric (lineComponentOf x)`,
`honestCycleClassOne`, `honestCycleClassOne_atom`); **`finiteLineHodgeDataHonest M A hspace ω`** (stash@0,
span@1, stash@p+2; the honest cycle-class maps at the CONCRETE world), `finiteLineHodgeDataHonest_analytification
(rfl)`, `_hone (rfl)`, the world bridges `honest_componentClass_eq_world / honest_pointClass_eq_world`, the
seed equations `finiteLineHodgeDataHonest_seed_zero / _seed_one` (atom formula + index receipts + world
bridge), `finiteLineHodgeDataHonest_deadWeights`, `finiteLineHodgeDataHonest_hstash`.

**GSTFiniteLineRiemann.lean** (327, wave 3-A). `sphere_norm_sq`, `mem_sphere_iff_coord`, `northPole`,
`stereoCoord`, `stereoCoord_denom_pos`, `stereoCoord_mem`, `coordToSphere : Option ℂ → unitSphereType`
(stereographic), `sphereToCoord`, `sphere_denom_pos`, `eq_northPole_of_pole`, `sphereToCoord_coordToSphere`,
`coordToSphere_sphereToCoord`, **`riemannSphereEquiv : unitSphereType ≃ Option ℂ`**.

**GSTFiniteLineFenceDischarge.lean** (216, wave 10-A). `finiteLineSourceOne_independent_of_exists (hex : ∃ ω ≠ 0) : ∃ ω, ∀ M, LinearIndependent …` and **`the_unconditional_source_package_of_exists`** — the quantifier
flip of the apex package (FENCE-Ω `∃ ω ≠ 0` as the single named hypothesis; pure restatements, no new
mathematics).

**GSTFiniteLineWorldDischarge.lean** (116). ONE theorem `native_GST_single_fold_orbit_law_finiteLineWorld`
(Section 4.1 item 2).

**GSTFinitePointWorldCarrier.lean** (844). The 0-dimensional template the whole finite-line lane transposes:
`finitePointScheme N := Spec (CommRingCat.of (Fin N → ℂ))` (abbrev), `finitePointStructureMap`,
`finitePoint_smooth`, `nodeValues` (`i ↦ (i : ℂ)`, injective), `evalRingHomN / sectionRingHom` (evaluation at
the node values; `section_hf`), `finitePointEmbedding : finitePointScheme N ⟶ projectiveSpace 1` (via
`Proj.map` of the graded evaluation), `span_cover / variables_homogeneous` (the `iSup_basicOpen_eq_top'`
twins), the interpolation battle (`exists_interpolating`, `homogenize_chart_eval`, `chart_core_one/zero`,
`chartRingMap`, `gammaInv_surjective/injective`, `chartRingMap_surjective`, `chart_closed`),
**`finitePoint_closedImmersion`**, **`finitePoint_over_base`** (the Γ-Spec cancellation route the
line lane's `Proj_map_comp_toSpecZero` replaces), **`finitePointWorld N`** (the bundle),
**`finitePoint_coheight (x) : Order.coheight x = 0`** (artinian route, Section 3 twin),
`finitePointEquiv : Fin N ≃ {x // coheight x = 0}`, `finitePointCompactSpace`.

**GSTFinitePointCohomology.lean** (721). The singular-cohomology engine of the finite-point lane:
`dualChainHom / dualChainIso / homologyIsoOfIso` (functoriality), `finitePointE`, `finitePointChainIso`,
`finitePointDualCochains`, `rationalSingularCochains_eq`, `finitePointDualIso`, the parity differential
analysis `altChain_d_odd/even`, `dualCochains_d_even/odd/zero_one/zero_zero`, `finitePointHomologyZero`,
`finitePointEIso`, `finNDualEquiv`, `homToLinearMap`, `finitePointXZeroIso`, `finitePointCohomologyZeroObj`,
**`finitePointCohomologyIso`**, `dualSc_exact_odd/even`, `parity_split`,
`finitePointDualCochains_exactAt`, `finitePointDualCochomology_isZero`,
**`finitePointCohomology_subsingleton (n ≠ 0) : Subsingleton (… n)`** (H^{2p} = 0 — the honest dead-weight
engine).

**GSTFinitePointHodgeData.lean** (552). `subsingleton_submodules_eq`, `subsingleton_complexification`,
`fin1_subsingleton`, `zeroBigrading`, `deadBigrading`, `zeroCycleClass`, `finitePointPt`,
`zeroCycleClass_point`, `rationalHodgeSubspace_of_top`, `zeroFiber_eq_top`, `deadCycleClass`,
**`finitePointHodgeData N`** (the where-literal Hodge data: single-slot forcing at 0, dead above),
`finitePointHodgeData_bigrading_zero / _cycleClass_zero / _analytification_eq / _bigrading_pos`,
`deadFiber_subsingleton`, **`rationalHodgeSubspace_eq_top_of_degree_zero`** (the generic weight-zero fiber
law — the wave-42 engine the line lane consumes).

**GSTFinitePointAnalytification.lean** (583). `finitePointSpace N := TopCat.of (Fin N)` (discrete),
`finitePointSpace_coe`, `finitePointSpace_totallyDisconnected`, `finitePointEvalRingHom`,
`eval_comp_algebraMap`, `pointSectionHom`, **`pointSection_section`** (the section-calculus template the
chart square discharge transplants), `pointSection`, `pi_decomp`, `sectionRingHom (f : ComplexPoint …)` (the
Spec.homEquiv reading — THE binder-orientation template: named args `R := target's ring`, `S := ℂ`),
`section_h_algebraMap`, `sectionRingHom_comp_algebraMap`, `single_mul_single_self/ne`,
`sum_single_eq_one`, `sectionRingHom_single_one`, **`complexPoint_eq`** (the classification:
every complex point IS a point-section — the finite-point GATE-A), `pointSection_injective`,
`finitePointSectionEquiv`, **`finitePointAnalytification N`**.

**GSTFinitePointLawLanding.lean** (581). The 0-dimensional law twin: `finitePointSeedCycle`,
`finitePointSeed_hodge / _coords / _class_ne_zero`, `finitePointWord_hodge`,
`finitePointCertificate`, `finitePointHodgeOrbit_coords / _symm`, `finitePointSingles_span`,
`finitePoint_orbitUnderlying_span`, `finitePointCertificate_isKrylovCyclic`, **`finitePoint_law :
NativeGSTSingleFoldOrbitLaw (finitePointWorld N) (finitePointHodgeData N)`** (weight 0 by the shift-word
certificate, dead weights by `emptyWordKrylovCertificate` + `isKrylovCyclic_of_subsingleton`),
`finitePoint_FS` (typed FS law via `gst_FS_of_native_law`), `finitePoint_everyHodge`, **`the_finite_point_native_world_package`** (5 conjuncts).

**GSTFinitePointShiftWord.lean** (1445). The 0-dimensional letter/word machinery: `comap_evalRingHom_default`,
`pointPairAlgHom / pointPairMap` (r,c)-matrix-unit maps, `pointPair_left/right` (the two legs),
`pointPair_left_apply / _right_apply` (the comap-point defeq receipts — bridge-1's precedent),
`evalRingHom_surjective`, `isOpenImmersion_spec_map_eval`, `residueDegree_spec_map_eval`,
`pointPair_residueWeight`, `pointPair_leftFiberSet_eq`, `pointPairGeometry` (the realized graph
correspondence), `pointPairGeometry_carrier_inhabited / _subsingleton` (bridge-1's precedent),
`pointPair_leftFiberFinset_eq_singleton/empty`, `pointPair_right_coheight`,
`pointPair_transition_eq`, `pointPair_nativePointImage_eq / _eq_zero`, `matrixUnitIndicator /
matrixUnitOp / matrixUnitOp_apply / matrixUnitOp_pointClass`, `pointPairGeometry_realizes`,
`pointPairLetter`, `lettersOf`, `realizedWordPair_cohomologyOperator_nil/cons`,
`cohomologyIso_sum/smul/zero/add`, `wordOp_pointClass`, `module_decomp`, `shiftLettersDownTo`,
`shiftWordData`, `finitePointShiftMatrix`, `finitePointShiftWord`, `wordOp_cons_apply`,
`matrixUnitOp_ptClass_eq_zero/eq`, `shiftWord_op_ptClass_not`, `shiftWord_op_ptClass`,
`shiftWord_op_single` (the cyclic shift-word rotation certificates).

---

## SECTION 6 — TRANSPOSE VERDICT (the three pending quadric fronts)

### 6.1 The G0 points-gate assembly (template: PointsGate family)

**Verbatim-transposable (proof shapes, structure, and lemma calls):**
- The five-file split topology (cover-strike → restriction machinery → bridges → inverse laws → gate+kill), the `Equiv.mk` assembly, the one-substitution `show`-bridge kill shot.
- §0–§3 of FILE 1 essentially verbatim: `complexBase_preimage_eq_top_of_mem`, `sectionInto/sectionInto_ι`,
  `chartLeg/chartLeg_awayι` (including the wave-9-I rewrite-engine kill: NO `rw` at the `U.toScheme` defeq seam,
  term-mode `congrArg`/`Eq.trans` close), `chartReading` (the `Spec.homEquiv` binder orientation),
  `chartReading_mem`, `chartReading_eval`.
- The six bridge ROUTES (comap-point defeq, affine faithfulness via `Spec.map_preimage`,
  `psMem_basicOpen := Iff.rfl`, localization element identification, the away-transport dance, the kernel
  receipt).
- The branch discipline: `Classical.propDecidable` `dite`, `dif_pos/dif_neg` reductions, never `split`; the
  one-point transport `Subsingleton.elim` (R6 law); the `default : complexBase` base-point spelling.
- LAW-R's shape (index receipts + `chartReading_of_chartPoint` + `chartEvalRingHom_chartRatio`) and LAW-L's shape
  (`Subtype.ext` + the e1/chartReading_eval/chartLeg_map/chartLeg_awayι chain at full spellings).
- The mono-counit key lemma (`cancel_mono` on `awayι`) — verbatim if the quadric's chart immersion is the same
  `Proj.awayι`.

**Genuinely new content (quadric-specific):**
- The point model: `Σ _ : Fin M, Option ℂ` becomes the quadric's ℂ-points (per the strike-129 design:
  `QuadricPointsGate`'s target type — e.g. two-chart coordinates per ruling; the branch structure changes from
  the left/right chart pair of ONE line to the quadric's affine charts).
- The cover/unique-line/`finiteLinePointLineIndex` layer: the quadric's prime lattice is RICHER (two ruling
  generic points + the closed points), so `finiteLinePoint_avoids_crossBlock_mem`/`_same_block`/
  `finiteLinePoint_line_unique` must be replaced by the quadric's own incidence combinatorics (the variables
  no longer split into disjoint 2-blocks; the cross-monomial law `X_a·X_b = 0` has no quadric analogue — the
  cover argument must ride the quadric's own ideal theory, presumably the two-ruling incidence).
- The two-chart consistency arithmetic at the quadric's partner ratio (the reciprocal-coordinate law).
- The value computation `chartReading_ratio_eq_zero_of_mem` at the quadric charts (the ideal transport is
  verbatim; the partner index and the coordinate arithmetic are new).

### 6.2 The W-gate ideal exchange (template: the cycle-correspondence action files)

**Verbatim-transposable:**
- L1 `finiteLineCycle_apply_ideal` — the show-`rfl` comap defeq at `Proj.map` (the coercion chain is
  carrier-independent; works for ANY graded automorphism, in particular the quadric's ruling-swap σ).
- The span-receipt SHAPE (`Ideal.span_le; rintro _ ⟨b, rfl⟩; Ideal.mem_comap; [rotation]_mk; rename_X;
  mem_…_ideal; block-arithmetic contradiction`) and the `HomogeneousIdeal.ext` + `toIdeal_comap` two-inclusion
  assembly of L2.
- L3's route (`projectiveSpectrum_ext` + term-mode `Eq.trans` of L1@η and L2) — verbatim.
- The Inv-mirror discipline (both directions of the permutation proved, `Equiv.symm_apply_apply` folds).
- L4–L6 in full: `le_iff_ideal` + `Ideal.comap_mono` (mono), `Ideal.comap_comap` + quotient-level roundtrip
  (reflect), `Order.coheight_eq_of_strictMono` with the Inv witness (coheight), the strict-below +
  `lineComponentOf_unique` descent (component index) — all purely order-theoretic, carrier-independent once
  L1–L3 land.
- The residue-weight-one receipt (iso ⇒ `ConcreteCategory.bijective_of_isIso` ⇒ finrank-one; the wave-9-Q
  by-instance route, NOT hand-rolled transport chains).
- The whole operator/letter stack (§3a/§3b/§3c-e of Operators + Correspondence): the defeq receipt at the gate
  form, the pullback operator, the transport receipt, the rotation equations, the graph-correspondence
  realization chain (nativePointImage → pushforward → atom formulas → index rotation → world bridges), the
  weight-zero component-iso conjugate + singleton rotation.

**Genuinely new content:**
- The σ itself: a graded involution exchanging the two ruling generic points (the analogue of
  `blockRot`/`lineRename` at the quadric's coordinate ring — the index involution replacing `a ↦ (a+2) mod 2M`,
  with `σ² = id` replacing `g^M = id` — STRICTLY EASIER: an involution, no iterate law needed).
- The block arithmetic of §2a: `blockRot_blockVarLeft` is replaced by the quadric's own variable bookkeeping
  (whatever permutation σ induces on the ambient variables must exchange the two ruling ideals `P_A ↔ P_B`).
- L2's statement becomes the ideal EXCHANGE `(lineGenericHomogeneousIdeal_A).comap σ = P_B` (a transposition
  rather than an M-cycle permutation) — the proof shape is identical but the two inclusions need the quadric's
  ideal generators (the ruling ideals' generator sets under σ).
- The quadric's component machinery feeding L6 (its `lineComponentOf` analogue: the quadric is connected, so the
  component-index action differs — the ruling swap fixes the unique component; only the point-level action
  remains).

### 6.3 The G5 coheight chain (template: PointAlgebra)

**Verbatim-transposable:**
- `projectiveSpectrum_ext`, `le_iff_ideal`, `homogeneous_pos_mem_span_X`,
  `irrelevant_le_of_mem_variables`, `exists_variable_not_mem` — the whole §2–§3 substrate is carrier-generic
  (only `lineQuotientMap`/`lineGrading` are baked in; the quadric restates at its own grading).
- The retraction-and-kernel ENGINE SHAPE: `blockProjAt`-style dehomogenization ↦ `Ideal.span` kernel law via
  the projector-congruence route ↦ `mem_…_iff` kernel characterization ↦ primality via the retraction's
  polynomial target being a domain ↦ homogeneous-ideal packaging ↦ `not_irrelevant_le`.
- The coheight receipts' ENGINE LEMMAS: `Order.coheight_eq_zero`+maximality; `Order.coheight_add_one_le` +
  `Order.coheight_le_coe_iff` + no-intermediate; `Order.coheight_eq_of_strictMono` for the iso transport; the
  ℕ∞ arithmetic skeleton (`ne_top_iff_exists`, `natCast_le_natCast`).
- `codimensionPointCycle_ne_zero`, the seed pattern, `lineIndexOfGeneric`/`lineComponentOf` discipline
  (choose + spec + unique).
- The elementary-descent SHAPE of `no_intermediate_pointAt` (surjective retraction to a polynomial ring,
  prime ⊆ (Z), divisibility descent by primality + bounded degree) — reusable wherever the quadric's
  intermediate-prime question reduces to a principal ideal in ℂ[vars].

**Genuinely new content (the real G5 war):**
- The quadric's prime lattice is taller: the chain is generic points of the two rulings (coheight 1 on a
  surface) above closed points (coheight 2), plus possibly the surface's own generic point (coheight 0). The
  line template's 2-level chain (0/1) must become the quadric's 3-level chain (0/1/2) — `no_intermediate`
  must be proved at TWO levels (between the surface generic and a ruling generic; between a ruling generic and
  a closed point), each with its own retraction (the quadric's block projections are 2-variable or
  3-variable — the descent target polynomial rings change).
- `lineGenericPoint_coheight = 0` becomes the SURFACE generic's coheight (needs the quadric's own
  maximality/`eq_…_of_le` receipt); NEW: the ruling generic points' coheight 1 (the line template has no
  middle layer).
- The closed-point coheight 2: lower bound via two `coheight_add_one_le` steps (closed < ruling generic <
  surface generic), upper bound via the no-intermediate laws at both levels.
- The component machinery `lineComponentOf`/`exists_unique_generic_above` must handle TWO ruling generics
  above each closed point (the quadric's closed points lie on one line of EACH ruling) — a genuinely new
  uniqueness statement (per ruling), or the chain is organized ruling-by-ruling.

### 6.4 The X-at-quadric receipt (Section 4's twin — bonus note)

The law-statement chain (gate-formed → world → gate-parameter honest data → gate-free kill shot) and the
engine-input map of §4.2 transpose VERBATIM (the wave-60 engine is M-generic and V-generic; only the two
letters/seeds/Hodge-data slots change to the quadric's own). The honest-Hodge-data module
(`finiteLineHodgeDataHonest`'s shape: stash@0-or-dead, span@live-weights on the honest point-class family,
the atom formulas through `lineIndexOfGeneric ∘ lineComponentOf`) is the direct template — the quadric's
cycle-class maps must be assembled through ITS component/index machinery (the G5 output), with the same seed
equations and world bridges.

---

## Appendix — key external (pinned Mathlib) names the templates ride

`Proj.basicOpen / mem_basicOpen (Iff.rfl) / basicOpenIsoSpec / basicOpenIsoSpec_inv_ι / awayι /
awayι_preimage_basicOpen / awayι_comp_map / awayι_toSpecZero / toSpecZero / map_comp / map_id /
iSup_basicOpen_eq_top' / fromOfGlobalSections_preimage_basicOpen` (Basic.lean, Functor.lean);
`Scheme.topIso / Hom.resLE / resLE_comp_ι / toIso_inv_ι / Hom.comp_apply / le_iff_specializes`;
`HomogeneousIdeal.mem_iff / toIdeal_comap / toIdeal_irrelevant_le / mem_irrelevant_iff / map /
ext`; `HomogeneousLocalization.Away.mk / val_mk / isLocalizationElem / fromZeroRingHom / val_injective /
val_one`; `Ideal.span_le / mem_comap / comap_mono / comap_comap / eq_bot_or_top / mem_bot / eq_top_iff_one /
map_span / mem_map_iff_of_surjective`; `PrimeSpectrum.basicOpen / comap / isPrime.ne_top / asIdeal`;
`Order.coheight_eq_zero / coheight_add_one_le / coheight_le_coe_iff / coheight_eq_of_strictMono`;
`ConcreteCategory.bijective_of_isIso`; `Spec.homEquiv / preimage / preimage_comp / preimage_map /
preimage_id / map_preimage`; `CommRingCat.hom_ext / ofHom / ofHom_comp`; `IsZariskiLocalAtTarget.of_iSup_eq_top`;
`HasRingHomProperty.instIsZariskiLocalAtTarget` (by-name universe-pinned application);
`MvPolynomial.renameEquiv / rename_X / rename_rename / aeval_C/X / induction_on / eval_C/X / ringHom_ext /
homogeneousComponent_mem_of_mem / homogeneousComponent_of_mem / totalDegree / le_totalDegree`.
