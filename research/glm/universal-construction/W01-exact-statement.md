# W01 (A.1) — The exact canonical universal statement and its evidence at (V, H, p)

Labels: OWNER (quoted, file:line) / GLM-PROVED / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / OPEN.
Pins: Astra `d1aaaedf` (`GSTSWordFusion.lean` is NOT in the HEAD working tree; read via `git show`; the spine files are
byte-identical at the pin and at HEAD `3be37040`, so the line numbers below are stable).
CI honesty: run 53089845049 on `d1aaaedf` (workflow "GST Proof Spine", branch `research/gst-astra-projection`) has ONE job
`proof`, status `in_progress`, conclusion `None` when checked on 2027-01-01. The brief's "module passed" is NOT confirmed by
the run record; Astra's theorems are therefore labelled OWNER-Astra (pinned), not green.

## 0. Verdict in five lines

1. The universal target at one chart is `∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`; it needs
   exactly two pieces of evidence on X: a live seed (`NativeHodgeSeed V H p`) and a licensed operator with no trapped pivot.
2. Astra's dichotomy at a live chart is `Case1 ∨ Case2 ∨ Case3`; `Case2` is LITERALLY `¬ ChartHodgeStatement V H p`.
3. So "Case2 empty for every live seed + every weight has a live seed" is only SUFFICIENT (dead charts), and after
   relativising to live charts it is equivalent only because "Case2 empty" IS the target: the dichotomy has no
   non-circular content outside Cases 1 and 3.
4. None of `every_native_cycle_is_finite_wave`, `permanent_class_range`, `actual_seven_axis_birth`,
   `genuine_centered_branch_birth` supplies a live seed or a lower-grade receipt at (V, H, p).
5. The owner's own live-seed obligation is `positive_cut` for `canonicalApexCutCycle G p` (supplied), plus the supplied
   `ProjectiveDegreeTraceSemantics`; the lower-grade receipt is `∀ j < p, ChartHodgeStatement V H j` (OPEN).

## 1. Target statement (item a)

Notation (as `GSTSWordFusion.lean:205-206`): `E := RationalSingularCohomology H.analytification (2*p)`,
`U := rationalHodgeSubspace (H.hodgeBigrading p)` (OWNER `GSTGeometricRealizationStage2G.lean:103-109`), a submodule of `E`;
`ClassicalHodgeFiber V H p := U` as a type (`GSTClassicalHodgeFiberedCosmology.lean:44-48`).

OWNER, `GSTHodgeProofSpine.lean:13-16`:
```lean
abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V
def GSTHypothesis (data : HodgeDataFamily) : Prop := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)
```
with `HodgeConclusion` (`:18-20`) and `closeFamily : GSTHypothesis data → HodgeConclusion data` (`:28-30`).
The universal target for honest `inp : ClassicalG0Inputs` (`GSTCanonicalGenuineFamily.lean:189-284`; fields G0-B/C/D are
supplied, "classical-unimplemented", ledger `:357-360`; the repo's constructors, e.g. `pureStepG0Inputs D spine`,
`GSTPureStepBigrading.lean:595-601`, via `classicalG0InputsOfFundamentalClassData D hbig spine`,
`GSTG0CArbitraryWorld.lean:460`, take supplied `D`, `hbig`, `spine`) is
```lean
GSTHypothesis (canonicalGenuineFamilyOf inp)      -- canonicalGenuineFamilyOf: GSTCanonicalGenuineFamily.lean:296-299
```
OWNER, `GSTHodgeSingleHypothesisOrbitCore.lean:29-34`:
```lean
def NativeGSTSingleFoldOrbitLaw (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```
Hence at ONE chart `(V, H := canonicalGenuineFamilyOf inp V, p)` the target is the `p`-instance of that:
```lean
∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```
OWNER, `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62` and `:123-125`:
```lean
structure RealizedCorrespondenceKrylovCertificate (V) (H) (p : Nat) where
  word : RealizedCorrespondenceWord V H p
  word_hodge : ∀ alpha : ClassicalHodgeFiber V H p,
    (realizedWordPair word).cohomologyOperator alpha.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  seedCycle : codimensionCycles V.X p
  seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)
def IsKrylovCyclic (C : RealizedCorrespondenceKrylovCertificate V H p) : Prop :=
  Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
```
`RealizedCorrespondenceWord V H p := List (ℚ × RealizedFiniteClosedCorrespondence V H p)`
(`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:204-208`); a `RealizedFiniteClosedCorrespondence` (`:67-76`) is a
genuine `FiniteClosedCorrespondence V` (`GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78`: closed immersion into
`V.X × V.X` with finite left fibres) PLUS a cohomology operator with `RealizesAmbientOnPoints`
(`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-235`: `cl (K.nativePointImage p x) = T (cl (pt x))` on every
codim-p point). `realizedWordPair` (`:256-262`) is the exact cycle-class commuting pair of the word.

OWNER licence, `GSTSOriginalWord.lean:19-22`:
```lean
def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
  (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
  ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p), A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)
```
`licensed_zero` (`:24`), `licensed_join` (`:25-32`); letters `letter v f i = (f i).smulRight (v i)` (`GSTSWordFusion.lean:48`).

Unfolded target at `(V, H, p)` (GLM-INFERENCE, definitional; `(C.hodgeOrbit n).val = T^[n] (cl a)` is `tick`,
`GSTSWordFusion.lean:236-241` / `GSTSOriginalWord.lean:142-149`):
```lean
∃ (T : Module.End ℚ E) (_ : licensed H p T) (a : codimensionCycles V.X p) (_ : H.cycleClass p a ∈ U),
  Submodule.span ℚ (Set.range (fun n : ℕ => T^[n] (H.cycleClass p a))) = ⊤
```
Evidence = (E1) a live seed `a` with `cl a ∈ U`, `cl a ≠ 0`; (E2) a licensed `T` whose Krylov orbit of `cl a` spans `U`.
Dead chart: `DeadStratum V H p := Subsingleton (ClassicalHodgeFiber V H p)` (`GSTStratificationGate.lean:123-125`) makes
the target free (`W := []`, `a := 0`, `span {0} = ⊤` in a subsingleton; GLM-INFERENCE).
What the owner's theorem buys: `exists_cycle` (`KrylovFinale.lean:140-155`) and `exactHodge_of_one_GST_fold_orbit`
(`OrbitCore.lean:40-45`): target ⟹ `EveryHodgeClassIsRationalAlgebraic H` (`GSTClassicalHodgeExactClayStatement.lean:49-54`).

## 2. Astra's dichotomy at (V, H, p) (item b)

OWNER-Astra `word_or_native_trap`, `GSTSWordFusion.lean:480-488` (side condition `[FiniteDimensional ℚ U]`):
```lean
(a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0) :
  (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨
  ∃ (α : U) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
    q α.val ≠ 0 ∧ H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧ q (H.cycleClass p b) = 0 ∧
    ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → q (g.smulRight y (H.cycleClass p b)) = 0
```
and `failure_split`, `:626-643` (same hypotheses plus `fail : ¬ Case1 a`), with `transferPair g c`
(`:557-560`: `cycleOperator := (g.comp (H.cycleClass p)).smulRight c`, `cohomologyOperator := g.smulRight (H.cycleClass p c)`).

The three exhaustive cases as Lean propositions (GLM-PROPOSED names; bodies are verbatim disjuncts):
```lean
def Case1 (a : codimensionCycles V.X p) : Prop :=
  ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic
def Case2 : Prop := ∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p)
def Case3 : Prop :=
  ∃ (b c : codimensionCycles V.X p) (g : E →ₗ[ℚ] ℚ),
    H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧ H.cycleClass p c ∈ U ∧ H.cycleClass p c ≠ 0 ∧
    (transferPair H p g c).cycleOperator b = c ∧
    (∀ x, (transferPair H p g c).cycleOperator ((transferPair H p g c).cycleOperator x) = 0) ∧
    (∀ x, (transferPair H p g c).cohomologyOperator ((transferPair H p g c).cohomologyOperator x) = 0) ∧
    ∀ W : RealizedCorrespondenceWord V H p, ∃ x : CodimensionPoint V.X p,
      (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) ≠
        (transferPair H p g c).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x))
```
Trichotomy (GLM-INFERENCE; five-line proof `by_cases Case1` then `failure_split`): for every live seed `a`
(`ha`, `hz`), `Case1 a ∨ Case2 ∨ Case3`. Facts read off the proofs: the trapped pivot `u = cl b` lies in
`range (cl) ∩ U` (`native : P ≤ range`, `sub : prior ≤ P`, `pin : P ≤ U`, `:497-530`); the detector `q` kills the
orbit span `P` of ONE fused word, not necessarily the whole range (DOT 0953 §1); `g (cl b) = 1`, `g (cl c) = 0` (`:657-662`).

Geometric input on the ORIGINAL X that closes each branch:
* Case 1 — closed by itself: pays `NativeGSTSingleFoldOrbitLaw V H p` at this `p`, hence `ChartHodgeStatement V H p`
  (OWNER `exists_cycle`). Input needed to reach it: a live seed and, at every step of `grow_train` (`:410-415`), a licensed
  letter `g ⊗ b` with `g u ≠ 0` and `g u • b ∉ prior` (the negation of the `stuck` clause). The left leg is the probe, the
  right leg is a fresh Hodge direction (the "bank" of items A.2–A.8).
* Case 2 — the closing input is `∃ Z : codimensionCycles V.X p, H.cycleClass p Z = α.val` for the exhibited `α`: this is the
  January acceptance target at `(α, q)` itself. No weaker input closes it (§3: `Case2 ↔ ¬ ChartHodgeStatement`). The
  dichotomy only LOCALISES the missing class: `α ∈ U \ P`, `P` = orbit span of one word from the seed.
* Case 3 — closed by `licensed H p (g'.smulRight (H.cycleClass p c))` for some `g'` with `g' (H.cycleClass p b) ≠ 0`
  (any `g'`, not necessarily Astra's `g`): the trap gives `q (g' (cl b) • cl c) = 0`, but it equals `g' (cl b) • q α ≠ 0`.
  Geometric form: a `FiniteClosedCorrespondence V` whose operator agrees with `g' ⊗ cl c` on every codim-p point class;
  `point_adjust` (`:572-580`) upgrades point agreement to an exact word, `point_gap` (`:599-619`) is the contrapositive.
  This is DOT's "rank one θ ⊗ v for every actual v" with a complementary probe θ (0953 §1, paper only; no owner Lean name).

## 3. The acceptance statement and its relation to the dichotomy (item c)

Work order (`research/proof-assembly/gst-january-5-closure-work-order.md:5`): "For arbitrary honest original smooth projective
X, positive grade p, prescribed rational Hodge ticket α and independent q with q(α)≠0, return a genuine native codim-p
cycle Z on that very X with q(cl_X Z)≠0." GLM-PROPOSED (`GLMProposed/GLMJanAcceptance.lean`, CI pending):
```lean
def AcceptanceTarget (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=            -- :83-87
  ∀ α : RationalSingularCohomology H.analytification (2 * p), α ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
    ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
      q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0
theorem acceptanceTarget_iff_chartHodgeStatement (H) (p) : AcceptanceTarget V H p ↔ ChartHodgeStatement V H p  -- :94-106
```
OWNER `ChartHodgeStatement V H p := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`
(`GSTStratificationGate.lean:115-117`). OWNER analogue: `QFSL H ↔ BigradedBettiHodgeStatement V H`
(`GSTNativeActualQFSL.lean:42-51`).

Paper proof (GLM-INFERENCE), fixed `(V, H, p)`, `cl := H.cycleClass p`, `CHS := ChartHodgeStatement V H p`:
* (T1) `¬ Case2 ↔ CHS`. (⟸) if `CHS` and `Case2` gives `α`, then `α.property : α.val ∈ range cl`, contradiction.
  (⟹) for `v ∈ U`, `⟨v, hv⟩ : U`; if `v ∉ range cl` then `Case2` holds. So Case2 does not depend on any seed.
* (T2) `LiveSeed ∧ CHS → ∀ live a, Case1 a ∨ Case3` (failure_split; Case2 excluded by T1). `LiveSeed := ∃ a, cl a ∈ U ∧ cl a ≠ 0`.
* (T3) `Case1 a → CHS` (OWNER `exists_cycle`). Hence `¬ CHS → ∀ live a, ¬ Case1 a`.
* (T4) `CHS ∧ U ≠ ⊥ → LiveSeed`: `U ≠ ⊥` gives `α ∈ U`, `α ≠ 0`; `CHS` gives `cl Z = α`, so `cl Z ≠ 0`, `cl Z ∈ U`.
* (T5) `Case2 empty for every live seed` unfolds to `LiveSeed → CHS` (T1). Therefore
  `LiveSeed ∧ (Case2 empty for every live seed) ↔ LiveSeed ∧ CHS`. It implies `CHS`; the converse FAILS exactly on
  `U = ⊥` (T4), where `CHS` holds (OWNER `chartHodgeStatement_of_dead_stratum`, `GSTStratificationGate.lean:299-301`) and
  no live seed exists (`cl a ∈ U` forces `cl a = 0`). So the conjunction is ONLY SUFFICIENT.
* (T6) Relativised form. `LiveChart := ¬ DeadStratum V H p` (owner census: `canonical_fiber_finiteness inp ↔ ∀ V p,
  DeadStratum ∨ RecordLiveChart inp V p`, `GSTChartHCArbitraryLive.lean:121-126`; `RecordLiveChart`, `:111-114`). Then
  `(∀ p, LiveChart p → LiveSeed p) ∧ (∀ p, ¬ Case2 p) ↔ ∀ p, CHS p`: (⟸) T1 and T4; (⟹) T1. On live charts the seed
  clause is REDUNDANT (T4); all content is `¬ Case2`, which is the target by definition.
* (T7) The honest family HAS dead charts: for `p > dim X`, `H^{2p}(X^an, ℚ) = 0`, so `U_p = ⊥` (classical topology, used
  only to authenticate). The owner already records the point: "postulated a nonzero native seed in every natural weight
  ... need not even be inhabitable if the Hodge fiber vanishes" (`GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:146-151`).
  So the literal "every weight has a live native seed" is false for every honest X, and the conjunction of the question
  is false, not merely non-equivalent.
* (T8) Non-circular content of (b) for (c): with the probe obligation `Probe := ∀ u α b c, cl b = u → u ≠ 0 → cl c = α →
  α ≠ 0 → ∃ g', licensed H p (g'.smulRight α) ∧ g' u ≠ 0`, the trap forces `α ∉ range cl`, i.e. `LiveSeed ∧ Probe →
  (∃ live a, Case1 a) ∨ Case2`. Hence under `LiveSeed ∧ Probe`: `CHS ↔ ∃ live a, Case1 a ↔ ∀ live a, Case1 a`.
  The lower-grade receipt (T8's `Probe`) converts "every Hodge class is a cycle class" into "the licensed algebra is cyclic
  on U from every live seed"; it does not weaken the target.

Alternative numbering (if "case 2" means the Lean second disjunct, i.e. Case3): "Case3 empty ∧ LiveSeed" is NOT sufficient.
Counter-model M1 (abstract model of the licence layer only: a set of operators containing 0 and closed under join; no claim
that a scheme realises it): `E = ℚ²`, `U = E`, `C = ℚ` with one atom `x₀`, `cl t = t • e₁`, licensed algebra `{q • id | q ∈ ℚ}`
(its only rank-one member is 0). Seed `a = 1` (`cl a = e₁ ≠ 0`). `CHS` fails (`e₂ ∉ range`).
Case3 fails: it needs `g (cl b) = 1`, `g (cl c) = 0` with `cl b, cl c ∈ ℚ e₁` both nonzero — impossible (proportional).
Case2 holds (`e₂`); `Case1` fails (orbit `{e₁}` spans `ℚ e₁ ≠ ⊤`); the trap holds with `α = e₂`, `q = pr₂`.

## 4. Evidence needed at X, p for a real acquisition (item d)

(E1) Live seed. OWNER type `NativeHodgeSeed` (`GSTClassicalHodgeNativeWordFromArbitrarySeed.lean:47-51`):
```lean
structure NativeHodgeSeed where
  cycle : codimensionCycles V.X p
  class_is_hodge : H.cycleClass p cycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  class_ne_zero : H.cycleClass p cycle ≠ 0
```
Hodge half: OWNER `canonical_algebraic_is_hodge` (`GSTCanonicalGenuineFamily.lean:321-326`) for EVERY native cycle of the
canonical family, conditional on the field `inp.spine V` (`algebraic_is_hodge`,
`GSTClassicalHodgeGeometricCycleClassSpine.lean:62-64`; G0-D, supplied). Nonvanishing half: OWNER supplied structure
`ProjectiveDegreeTraceSemantics V H` (`GSTClassicalHodgeProjectiveDegreeTrace.lean:74-84`: `trace`, `pointDegree`,
`pointDegree_pos : 0 < pointDegree q x`, `trace_point_cycleClass : trace q (cl q (pt x)) = pointDegree q x`). Given it,
`codimensionZeroPoint_cycleClass_ne_zero` (`GSTClassicalHodgeZeroWeightLocalSeed.lean:93-102`) proves `cl 0 (pt x₀) ≠ 0`
for arbitrary `V` with `[Nonempty V.X]` — the weight-zero receipt is PAID (conditional on the supplied `D`). For `p > 0`:
`canonicalApexCutCycle G p` (`GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:420-423`, p principal cuts on the
codim-0 generic point; native for arbitrary V given `G`), `canonicalApexCutCycle_is_hodge` (`:428-433`, arbitrary V),
and `canonicalApexCutCycle_live_ne_zero_of_positive` (`:455-470`) which is CONDITIONAL on the supplied hypothesis
`positive_cut : ∀ p, 0 < p → (∃ α : U, α ≠ 0) → H.cycleClass p (canonicalApexCutCycle G p) ≠ 0` — literally the
nonvanishing of the live seed at every positive live weight. This is the owner's name for the open seed obligation.

The three names proposed in the item, with file:line:
| Name | file:line | What it states | Arbitrary V? | Supplies (E1)? | Supplies lower-grade receipt? |
|---|---|---|---|---|---|
| `GSTPermanentGeometryReserve.every_native_cycle_is_finite_wave` | `GSTPermanentGeometryReserve.lean:116-137` | for any `H` and any GIVEN `Z : codimensionCycles k.1.X k.2`, a schedule with `nativeRun … = Z` | proved for arbitrary `(V, p)` and arbitrary `H`; `Z` is an INPUT | No: regenerates a cycle it is given; no `U`, no nonvanishing (holds for `zeroCycleClassData`) | No (single chart, no grades) |
| `GSTPermanentGeometryReserve.permanent_class_range` | `:159-166` | `range (cl ∘ birth k) = range cl` | proved for arbitrary `(V, p)`, arbitrary `H` (tautology over `:84-86`) | No: an identity of ranges; header `:16-19` "not a surjectivity statement onto arbitrary rational Hodge data" | No |
| `GSTNativeSevenAxisBirth.actual_seven_axis_birth` | `GSTNativeSevenAxisBirth.lean:28-64` | given a point `x` with `0 < p`, `coheight x = p`, and chart data `e, g, hover`: seven pulse cycles with signed sum = the atom `single x 1` | conditional on supplied data (`x`, `e : X ↪ Proj (grade σ K)`, `g`, `hover`, `K` alg. closed uncountable); no `H`, no cohomology | Cycle only (the atom at `x`); `∈ U` via `G.algebraic_is_hodge`; `≠ 0` NOT asserted (`:6-7` "No prescribed Hodge-direction class visibility is assumed or asserted"); needs `D` | No |
| `GSTNativeCenteredPrimePatch.genuine_centered_branch_birth` | `GSTNativeCenteredPrimePatch.lean:84-103` | for a ring `R` and three pairwise incomparable primes `P i`: `T f g` with `Z ∈ (P 0)^m ∧ Z ∈ (P 1)^m ∧ Z − 14 T^(2m²) ∈ (P 2)^m` | proved for arbitrary commutative `R`, conditional on the supplied primes; no scheme, cycle or cohomology | No (a ring element with ideal-power memberships; data for items A.6 / B.14) | No (`:8-9` "No Hodge-class comparison is asserted") |

Synthesis (GLM-INFERENCE): given `D` and a codim-`p` point `x`, the atom `codimensionPointCycle V.X p x` IS a live seed
of the canonical family — Hodge by `inp.spine V |>.algebraic_is_hodge p _`, nonzero because `D.trace_point_cycleClass p x`
and `D.pointDegree_pos p x` give `D.trace p (cl p (pt x)) > 0`. `actual_seven_axis_birth` is the owner's native construction
of exactly that atom from a supplied `x`. So (E1) at `0 < p ≤ dim X` is paid CONDITIONAL on `D`, `x`, `e`, `g`, `hover`;
nothing pays it for arbitrary `V` from free data.

Failed mechanism, exactly: "the permanent reserve supplies the seed". Blocking definition: `every_native_cycle_is_finite_wave`
takes `Z` as an argument (`:116-117`); with `H := zeroCycleClassData H₀` (`GSTClassicalHodgeStage2GSemanticRigidity.lean:42-46`,
`cl := 0`) it and `permanent_class_range` still hold, `range cl = ⊥`, no live seed exists at any weight, and
`noOrbitLawForZeroCycleClass` (`GSTHodgeProofScope.lean:14-21`) refutes the target whenever `U ≠ ⊥`. The NEXT definition that
would have to exist is a nonvanishing receipt for a native class: it exists as the supplied `ProjectiveDegreeTraceSemantics`
and `positive_cut`; what is missing is a CONSTRUCTOR of `ProjectiveDegreeTraceSemantics V H` for the canonical family and a
proof of `positive_cut` for `p > 0` (OPEN).

(E2) Lower-grade receipt. Lean form (GLM-PROPOSED name):
```lean
def LowerGradeReceipt (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ j : ℕ, j < p → ChartHodgeStatement V H j
```
(the target at all lower weights; by `acceptanceTarget_iff_chartHodgeStatement`, the January target there). DOT's use (0953
§1, paper): with lower grades actual, write a pivot `u = Σ_j L^j u_j` with `u_j` primitive of grade `p − j`; all `u_j` are
actual, the probe `θ = Σ_j ± L^j u_j` has `⟨u, θ⟩ ≠ 0` by Hodge–Riemann, and a "strict compiler" gives a licensed
`θ ⊗ v` for every actual `v`. This yields `Probe` of (T8) and closes Case 3. Status: `LowerGradeReceipt` is the induction
hypothesis (the target below `p`), OPEN for arbitrary V; the grade transport is OWNER field `principalCutPair` /
`principalCut_hodge` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:76-92`, supplied with `inp.spine`); the Hodge–Riemann
nondegeneracy and the strict compiler are not owner Lean names (OPEN; classical input may only authenticate). None of the
three names of the table supplies any part of (E2). The weight-zero base of the induction is PAID given `D` (above).

## 5. Paid / assumed / open

* PAID (OWNER): the implication target ⟹ Hodge (`closeAt`, `exists_cycle`); `licensed_zero/join`; Astra's trichotomy
  (pinned; CI not confirmed); dead charts are free (`chartHodgeStatement_of_dead_stratum`); weight-zero nonvanishing given `D`.
* PAID (GLM-PROPOSED, CI pending): `AcceptanceTarget V H p ↔ ChartHodgeStatement V H p`.
* ASSUMED (supplied, no constructor for the honest family): `inp` fields G0-B/C/D; `ProjectiveDegreeTraceSemantics`;
  `positive_cut`; `[FiniteDimensional ℚ U]` (a typeclass argument in every Astra/owner statement, never an instance for
  arbitrary V: `GSTSOriginalWord.lean:126,172,187,202`, `GSTClassicalHodgeGeometricMatrixRankLanding.lean:291` uses `F.finite`).
* OPEN: `LowerGradeReceipt` at `p > 0`; `Probe`; the fresh-direction half of Case 1 (the bank); Case 2 (the target itself).

## 6. Counter-models

* M0 (dead chart; smallest for §3): `E = ℚ`, `U = ⊥`, `cl = 0` (or any), no points, licensed algebra `{0}`. `CHS` holds,
  `Case2` is empty, no live seed exists. Realised by `zeroCycleClassData` at any weight and by the honest family at `p > dim X`.
* M1 (§3, alternative numbering): `E = ℚ²`, `cl t = t • e₁`, licensed `{q • id}`: `Case3` empty, live seed present, `CHS` false.
* M2 (target is strictly stronger than `CHS`; GLM-PROVED `GLMSingleWord.lean:246` `witness_not_cyclic`): the ℚ³ witness world
  where every basis target has an honest word and seed but no single word is cyclic — so `CHS` does not imply the target, and
  (T8)'s `Probe` cannot be dropped from "every live seed is cyclic".

## 7. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)

Import Astra's `GSTSWordFusion` at `d1aaaedf`, `GSTStratificationGate`, `GSTClassicalHodgeNativeWordFromArbitrarySeed`.
Names `Case1/2/3` as in §2; `Case2 ↔ ¬ ChartHodgeStatement V H p` and the trichotomy as in §2/§3 (T1). The geometric
evidence at `(V, H, p)`, isolated:
```lean
/-- No trapped pivot: every nonzero class of a proper subspace W of U is moved out of W by a
licensed rank-one letter.  The left leg is the probe (lower-grade receipt), the right leg a fresh direction. -/
def NoTrappedPivot (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ (W : Submodule ℚ (RationalSingularCohomology H.analytification (2 * p))) (u : RationalSingularCohomology H.analytification (2 * p)),
    u ∈ W → W ≤ rationalHodgeSubspace (H.hodgeBigrading p) → W ≠ ⊤ → u ≠ 0 →
      ∃ (g : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (y : RationalSingularCohomology H.analytification (2 * p)),
        licensed H p (g.smulRight y) ∧ g u ≠ 0 ∧ g u • y ∉ W

theorem chartTarget_of_seed_noTrap [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (S : NativeHodgeSeed (V := V) (H := H) (p := p)) (B : NoTrappedPivot V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = S.cycle ∧ C.IsKrylovCyclic

theorem gstHypothesis_of_evidence (inp : ClassicalG0Inputs)
    (hfin : ∀ V p, FiniteDimensional ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
        (∃ α : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p, α ≠ 0) →
        ∃ S : NativeHodgeSeed (V := V) (H := canonicalGenuineFamilyOf inp V) (p := p),
          NoTrappedPivot V (canonicalGenuineFamilyOf inp V) p) :
    GSTHypothesis (canonicalGenuineFamilyOf inp)
```
Proof of `chartTarget_of_seed_noTrap` on paper (copy of `word_or_native_trap:489-525`): run `grow_train S.class
(licensed H p) S.class_ne_zero (finrank ℚ U + 1)` and `recover_on_X` to get `C` with seed `S.cycle`; suppose
`¬ C.IsKrylovCyclic`; `cap`/`bound` give `n ≤ finrank ℚ U`, so `stop` is the trapped pivot `u ∈ prior (n+1)`; `prior (n+1) ≤ P ≤ U`
(`:497-507`) and `prior (n+1) ≠ ⊤` (else `P = ⊤` and `C` is cyclic); `B` applied to `W := prior (n+1)` gives a licensed
`g ⊗ y` with `g u • y ∉ prior`, contradicting `stuck g y`. For `gstHypothesis_of_evidence`, dead charts use the trivial
certificate (`[]`, seed `0`); live charts use the theorem above.
