# W20 — C.20: The radical case — exact obstruction and separate probe (GLM, 2027-01-01)

Branch `glm53/universal-gst-word` @ `58c25b32`. Read first: BRIEF, W02, W17 (both sessions). W18 is absent.
Notation (owner): `E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace
(H.hodgeBigrading p)` (`GSTGeometricRealizationStage2G.lean:103`), `cl := H.cycleClass p`, `L := licensed H p`.
Labels: OWNER (file:line) / GLM-PROPOSED (Lean, UNCHECKED) / GLM-INFERENCE (paper) / OPEN. Checks: `python3 -I`.

## 0. Verdict
1. The radical must be defined with NONZERO outputs: `licensed H p 0` (`GSTSOriginalWord.lean:24`) makes
   `licensed H p (g.smulRight 0)` true for every `g`, so the naive family is all of `E*` and its radical is `0`.
2. Exact theorem: `GRadical` is precisely the locus of algebraic classes on which the rank-one trap holds for
   EVERY detector and EVERY prior (`radical_iff_trap_for_all_detectors`, §6). Outside it a licensed rank-one letter
   MOVES the pivot, and the trap then forces every licensed output of a seeing functional into `ker q` (output side).
3. The claim "in the radical case the orbit under ALL licensed words stays in `ker q`" is FALSE for general licensed
   words (§5, Model 1: a radical pivot with a licensed cyclic word). It is true for rank-one letters unconditionally and
   for all licensed words under an OPEN decomposition hypothesis (§3.3).
4. Raising the grade does not preserve the licensed radical (Model 2). The successor gives a probe at grade `p+1`
   of the RAISED class only; nothing owner-native pulls it back to grade `p`.

## 1. (a) The radical in the owner's names
OWNER `GSTSOriginalWord.lean:19-22`: `licensed A := (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair
W).cohomologyOperator = A) ∧ ∀ y ∈ U, A y ∈ U`; `:24` `licensed_zero`; `:25-26` `licensed_join`.
A word is a LIST fold of `add`/`smul` (`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:256-262`) and
append is ADDITIVE (`GSTHodgeOrbitFrontier.lean:346-357`): a licensed operator is `Σ qᵢ • Rᵢ.cohomologyOperator`,
a linear combination of correspondence operators, not a product of rank-one letters.
```lean
/-- Detector sides of the NONDEGENERATE rank-one letters of a licence. -/
def DetectorSide (L : Module.End ℚ E → Prop) : Set (E →ₗ[ℚ] ℚ) := {g | ∃ y : E, y ≠ 0 ∧ L (g.smulRight y)}
/-- Radical of the range of `cl` for the licence `L`. -/
def GRadical (cl : C →ₗ[ℚ] E) (L : Module.End ℚ E → Prop) : Submodule ℚ E :=
  LinearMap.range cl ⊓ (Submodule.span ℚ (DetectorSide L)).dualCoannihilator
```
Owner instance: `GRadical (H.cycleClass p) (licensed H p)`; `Submodule.dualCoannihilator` /
`mem_dualCoannihilator : x ∈ Φ.dualCoannihilator ↔ ∀ φ ∈ Φ, φ x = 0` (Mathlib `LinearAlgebra/Dual/Defs.lean:349-353`).
`mem_GRadical_iff` (§6): `u ∈ GRadical cl L ↔ u ∈ range cl ∧ ∀ g ∈ DetectorSide L, g u = 0`. Equivalent reading
(§6 `radical_iff_killed`): `u ∈ GRadical ↔ u ∈ range cl ∧ ∀ g y, L (g.smulRight y) → g.smulRight y u = 0` — "every
licensed rank-one letter kills `u`". This is the task's `Radical V H p` with the only pairing the record offers
(the record `HodgeBigradedBettiData`, `GSTGeometricRealizationStage2G.lean:126-137`, has no cup product).

## 2. (b) The dichotomy at a nonzero pivot (GLM-INFERENCE, abstract lemmas in §6)
Setting of the OWNER trap (`GSTSWordFusion.lean:480-488`, `:526-530`, `:545-549`): `b` with `u := cl b ∈ U`,
`u ≠ 0`, `q u = 0`, `q α ≠ 0` for `α ∉ P`, and `trap : ∀ g y, licensed H p (g.smulRight y) → q (g.smulRight y u) = 0`.
**Dichotomy.** `u ∈ range cl` gives exactly one of
* (R) `u ∈ GRadical`: no licensed functional sees `u`. Then for EVERY `q' : E →ₗ[ℚ] ℚ`, every licensed `g ⊗ y`
  (any `y`, also `0`) and every `n ≥ 1`: `(g ⊗ y)ⁿ u = 0` (`radical_orbit_vanishes`). The orbit of `u` under any
  rank-one letter is `{u, 0, 0, …}` — a statement in `E`, independent of `q'` and of `prior`.
* (NR) `∃ g y, y ≠ 0 ∧ licensed H p (g.smulRight y) ∧ g u ≠ 0` (`nonradical_moving_letter`): the letter MOVES `u`,
  `(g ⊗ y) u = g u • y ≠ 0`. Then the trap is an OUTPUT-side obstruction: `trap_output_invisible : q (g ⊗ y u) = 0 →
  g u ≠ 0 → q y = 0`, i.e. every licensed output of a seeing functional is `q`-invisible. The escape operators
  `transferPair H p g c` (OWNER `:557-565`, `cohomologyOperator := g.smulRight (cl c)`) with `q (cl c) ≠ 0` satisfy
  `q ((g ⊗ cl c) u) = g u • q (cl c) ≠ 0` and are therefore NOT licensed (`escape_letter_unlicensed`).
Check requested by the task: the escape needs ONE letter `g ⊗ cl c` that is licensed; `licensed H p (g.smulRight y)`
is a property of the PAIR, not of `g` and `y` separately (`licensed_join :25-26` joins operators, never outputs).
"Seeing `g`" (with output `y`) and "visible output `cl c`" (with another functional) do not compose. OWNER's
`failure_split` (`:647-677`) is exactly this: a hand-built `g` with `g (cl b) = 1`, `g (cl c) = 0` (`:653-662`) whose
transfer pair matches no word on all native points (`point_gap :599-619`). The radical is the complementary locus
where not even the seeing `g` exists inside the licence.
**Exact obstruction (owner-typed).** For `u ∈ range cl`:
`u ∈ GRadical (H.cycleClass p) (licensed H p) ↔ ∀ q : E →ₗ[ℚ] ℚ, ∀ g y, y ≠ 0 → licensed H p (g.smulRight y) →
q (g.smulRight y u) = 0` (§6 `radical_iff_trap_for_all_detectors`). So `GRadical` is the precise locus where
Astra's trap holds structurally; outside it the trap is relative to `prior` (it holds because outputs lie in `prior`).

### 2.1 What the radical does NOT control
Words are sums of correspondence operators (`RealizedFiniteClosedCorrespondence`, algebra `:67-76`; e.g.
`graphRealized` `:162-173` gives `cohomologyPushforward` of an endomorphism). Nothing relates such an operator to
`DetectorSide`. Model 1 (§5): `E = ℚ²`, `licensed = span {swap}`, `DetectorSide = {0}`, `GRadical = E`; the pivot
`u = e₂` is radical, `q = e₁*` is a valid trap detector, yet the licensed word `swap` has `q (swap u) = 1` and a
CYCLIC orbit from `u`. Both disjuncts of `word_or_native_trap` hold at that chart: the trap disjunct is vacuous
there. Consequence: in case (R) the trap certifies nothing about general licensed words.

### 2.2 When the radical DOES control all licensed words (GLM-INFERENCE, hypothesis OPEN)
(H1) `RankOneGenerated H p : ∀ W, licensed H p W → W ∈ span ℚ {g.smulRight y | y ≠ 0 ∧ licensed H p (g.smulRight y)}`
(every licensed operator is a combination of licensed nondegenerate rank-one letters; this is 037/W17's open
"decompose words into rank-one letters"). Under (H1), `u ∈ GRadical → ∀ W licensed, W u = 0` (span induction on
`radical_kills`), hence `Wⁿ u = 0` for `n ≥ 1`, hence the Krylov span of `u` under `W` is `ℚ • u`, which is `≠ ⊤`
on `U` whenever `finrank U ≥ 2` — always so in the trap branch (`P ⊊ U`, `:494-496`). Without (H1) the only
owner-paid statement for general `W` is W17's law (b), which needs `W u ∈ ker q` and `W (ker q) ⊆ ker q`.

## 3. (c) Separate probe by raising the grade
### 3.1 Owner names for "codimension `p` → `p+1`"
| object | owner name | file:line | kind |
|---|---|---|---|
| cycle-level successor `Z ↦ S Z` | `successorNativeOperator V p : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X (p+1)` | `GSTClassicalHodgePrincipalCutSuccessorOperator.lean:177-184` | OWNER, constructed, total |
| its caveat | "the exact-stratum filter really captures the projective principal-cut successors required for Lefschetz propagation; it is not assumed here" | `:24-27` | OWNER doc |
| point formula | `successorNativeOperator_point` | `:187-198` | OWNER |
| kernel stability | `GradedKernelStable A : ∀ Z, H.cycleClass p Z = 0 → H.cycleClass q (A Z) = 0` | `GSTClassicalHodgeGradedNativeCohomologyRealization.lean:53-56` | OWNER def |
| descended lift `L̄` | `gradedRangeOperatorIntoAmbient A hA : range (H.cycleClass p) →ₗ[ℚ] E_{q}`, `x ↦ H.cycleClass q (A (sourceRangeRepresentative x))` | `:84-105` | OWNER def |
| lift exists iff stable | `principalCutPair_nonempty_iff_kernelStable` | `GSTClassicalHodgeGeometricSpineKernelReduction.lean:216-225` | OWNER |
| Hodge preservation of lift | `PrincipalCutKernelRealization.hodge` | `:229-239` | FIELD, no instance |
| complementary pairing | `ProjectiveDegreeTraceSemantics.trace : ∀ q, E_q →ₗ[ℚ] ℚ`, "cup product with a complementary power of the hyperplane class … integration" | `GSTClassicalHodgeProjectiveDegreeTrace.lean:72-85` | FIELD, no instance |
| successor-equivariant read | `SpineTowerConservedCharge.successor_read : nativeRead (p+1) (successorNativeOperator V p Z) = successorScalar p * nativeRead p Z` | `GSTClassicalHodgeLimitlessSpinePropagation.lean:202-216` | FIELD, no instance |
| hyperplane intersection | `HyperplaneDivisorHardLefschetz.nativeHyperplaneIntersect : codim 1 →ₗ codim (d-1)`, `.intersection_cycleClass` | `GSTUniversalLefschetzCurveCycles.lean:55-72` | FIELD, no instance |
| cup with `H`, codim 1 → 2 | `GeometricHigherLefschetzData.nativeCupH`, `.nativeNaturality` | `GSTUniversalCodimensionTwoPrimitiveExtraction.lean:54-68` | FIELD, no instance |
| hyperplane as a subscheme | `hyperplaneSection V i`, `hyperplaneSectionι V i : hyperplaneSection V i ⟶ V.X` | `GSTClassicalHodgeProjectiveHyperplaneSection.lean:109-126` | OWNER, closed immersion only |
No file defines `Z ↦ Z · H` on `codimensionCycles V.X p` for general `p`; the only total grade-raising map on
cycles is the principal-cut successor, which is not identified with `Z · H` anywhere.

### 3.2 Does the radical map into the radical? (GLM-INFERENCE; abstract lemma §6)
Let `S := successorNativeOperator V p`, `hK : GradedKernelStable S`, `L̄ := gradedRangeOperatorIntoAmbient S hK`.
For `u ∈ range cl_p`: `L̄ u ∈ range cl_{p+1}` (by definition of `L̄`). For `g' ∈ DetectorSide (licensed H (p+1))`:
`g' (L̄ u) = (g' ∘L̄) u`. The inclusion `L̄ '' GRadical_p ⊆ GRadical_{p+1}` holds for a given `u` iff every
`g'` at grade `p+1` is matched at `u` by a licensed functional at grade `p`:
(Pullback) `∀ g' ∈ DetectorSide (licensed H (p+1)), ∃ g ∈ DetectorSide (licensed H p), g u = g' (L̄ u)`.
`radical_map_of_pullback` (§6) proves the implication. The uniform form (agreement on all of `range cl_p`) gives
the inclusion for all `u`. Nothing in the owner's files implies (Pullback): `licensed H p` is realised by words at
grade `p` (`RealizedCorrespondenceWord V H p`), and no statement relates words at `p+1` to words at `p` through `S`.
Model 2 (§5) refutes the inclusion: `GRadical_p = ℚ`, `GRadical_{p+1} = {0}`, `L̄ = id`.
Geometric contrast (standard topology, authenticating only): with the Poincaré pairing and `L u = u ∪ h`,
`∫ (u ∪ h) ∪ θ' = ∫ u ∪ (h ∪ θ')` and `h ∪ θ'` is an algebraic class of codimension `d − p` whenever `θ'` is one of
codimension `d − p − 1`; so the GEOMETRIC radical `A_p ∩ A_{d−p}^⊥` is preserved by `L`. Its probes pull back inside
the algebraic range. The licensed radical fails only because licence is not functorial in the grade.
Also: detection at `p+1` never implies detection at `p` (the converse of (Pullback) would need every licensed `g` at
`p` to factor through `L̄`; nothing gives that).

### 3.3 The separate probe, and the conclusion
The probe value `g' (H.cycleClass (p+1) (successorNativeOperator V p b))`, for `g' ∈ DetectorSide (licensed H (p+1))`
and the pivot cycle `b` (`cl b = u`), is a well-defined rational number in owner names with NO interface. Nonvanishing
means the RAISED class is seen at grade `p+1`. Related owner facts: `successor_cycleClass_nonzero_iff_native_nonzero`
(`GSTClassicalHodgePrincipalCutNonzeroForcesExactSuccessor.lean:222`, under `ProjectiveDegreeTraceSemantics`) and
`separator_successor_cycleClass_ne_zero` (`GSTClassicalHodgeProjectiveDegreeTrace.lean:271`).
Conclusion (GLM-INFERENCE): the radical case at grade `p` can be probed at grade `p+1` only through the raised class
`cl_{p+1} (S b)`, and only when (Pullback) fails for some `g'`. That is a non-radical pivot at the chart `(V, H, p+1)`,
not a licensed functional at grade `p`. Bringing it back to `p` needs (i) `GradedKernelStable S` and the `hodge`
field (so that `cl_{p+1} (S b)` is a Hodge class depending only on `cl_p b`), and (ii) a left inverse of `L̄` on its
image (hard Lefschetz / primitive decomposition), of which the owner has only the grade-`1 → d−1` fields
`cupH2`, `hardLefschetz : Surjective cupH2` and no cup product on `E`. Under (Pullback) the radical is preserved and
raising the grade yields nothing. So the radical case at grade `p` is NOT escaped by raising the grade.

### 3.4 Geometric reading of the radical (GLM-INFERENCE, authenticating only)
`∫_X (· ∪ ·)` pairs the Hodge summands `H^{p,p} × H^{d−p,d−p}` perfectly. Hence if the complementary grade is
Hodge-proved the geometric radical `A_p ∩ A_{d−p}^⊥` is zero (the task's parenthetical). Conversely a nonzero
geometric radical at `p` forces Hodge failure at `d − p`: the Hodge–Riemann dual `θ` of `u` is Hodge, pairs nontrivially
with `u`, so is not algebraic. If `p ≤ d/2`, hard Lefschetz transfers Hodge from `p` to `d − p`, so failure at `d − p`
forces failure at `p` itself. The LICENSED radical can be nonzero for a second, non-geometric reason: too few
licensed rank-one letters (Model 1). If every algebraic pairing `x ↦ ∫ x ∪ θ`, `θ ∈ A_{d−p}`, were licensed, then
`GRadical ⊆ A_p ∩ A_{d−p}^⊥`, and Hodge at `d − p` would give `GRadical = ⊥`.

## 4. Counter-models (smallest; arithmetic checked with `python3 -I`, checks not proofs)
**Model 1** (radical does not control general licensed words; both disjuncts of the theorem hold). `E = U = ℚ²`,
`C = ℚ²`, `cl = id`, licence `L A := ∃ c, A = c • swap` with `swap (x₁,x₂) = (x₂,x₁)`. `c • swap` has rank 2 for
`c ≠ 0` and rank 0 for `c = 0`; a rank-one `g ⊗ y` is never of this form except `0`. So `DetectorSide L = {0}`,
`GRadical = ℚ²`. Seed `z = u = e₂`: `grow_train` is stuck at `n = 0` (`:433-435`), `P = ℚ e₂`, `α = e₁`,
`q = e₁*`: `q u = 0`, `q α = 1`. Trap disjunct: vacuous, true. First disjunct: the word `swap` has orbit
`e₂, e₁, e₂, …`, which spans `U`, so `IsKrylovCyclic` holds. And `q (swap u) = 1 ≠ 0`. Abstract witness: no
`SmoothProjectiveComplexScheme` is claimed to carry it (same caveat as W02 §4).
**Model 1'** (`ℚ³`, letters `W₀ = (x₁,x₂,x₃) ↦ (x₂,x₃,0)`, `W₁ = (x₁,x₂,x₃) ↦ (x₃,0,x₁)`): the only rank-one element
of `span {W₀,W₁}` is `0`; the orbit of `e₂` under `W₀ + W₁` is `e₂, e₁, e₃, e₂ + e₁, …` and spans `ℚ³`.
**Model 2** (grade raising). Grade `p`: `E_p = C_p = ℚ`, `cl_p = id`, licence `{0}`; grade `p+1`: `E_{p+1} = C_{p+1} = ℚ`,
`cl_{p+1} = id`, licence `span {id}` (rank one in dimension 1); `S = id`, kernel-stable. Then `DetectorSide_p = {0}`,
`GRadical_p = ℚ`, `DetectorSide_{p+1} = ℚ*`, `GRadical_{p+1} = {0}`, `L̄ '' GRadical_p = ℚ ⊄ {0}`; (Pullback) fails
for `g' = id`: `g' ∘L̄ = id ∉ DetectorSide_p`.

## 5. Paid / assumed / open
* OWNER (paid): `licensed` (`GSTSOriginalWord.lean:19-22`), `licensed_zero/join` (`:24-26`); words are sums
  (`…Algebra.lean:256-262`, `GSTHodgeOrbitFrontier.lean:346-357`); `grow_train`/`stuck` (`GSTSWordFusion.lean:410-438`);
  `word_or_native_trap` (`:480-488`), `P ≤ range cl` (`:526-530`), separator (`GSTClassicalHodgeAtomicAnnihilator.lean:36-42`);
  `transferPair` (`:557-565`), `point_gap` (`:599-619`), `failure_split` (`:626-678`); `successorNativeOperator`
  (`…SuccessorOperator.lean:177-184`); `GradedKernelStable`, `gradedRangeOperatorIntoAmbient`
  (`…GradedNativeCohomologyRealization.lean:53-56, 84-105`).
* GLM-INFERENCE (this item): §2 dichotomy, exact obstruction, §2.2 under (H1), §3.2 pullback lemma and its converse
  failing, §3.3 conclusion, §3.4 geometric reading. Lean forms §6 are GLM-PROPOSED (unchecked).
* ASSUMED (authenticating only): Poincaré/Hodge–Riemann perfection, hard Lefschetz, `L u = u ∪ h`.
* OPEN: (H1) for `licensed H p`; whether `DetectorSide (licensed H p)` spans `E*` at any owner chart; an instance of
  `GradedKernelStable (successorNativeOperator V p)`, of `PrincipalCutKernelRealization`, of
  `ProjectiveDegreeTraceSemantics`; whether `successorNativeOperator` is `Z · H`; whether (Pullback) holds anywhere;
  the general-word orbit statement in case (R) without (H1).

## 6. Candidate Lean for the integrator (Mathlib only, GLM-PROPOSED, unchecked; no Lean file written)
```lean
import Mathlib
namespace GLMUA20
variable {E C : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup C] [Module ℚ C]

def DetectorSide (L : Module.End ℚ E → Prop) : Set (E →ₗ[ℚ] ℚ) := {g | ∃ y : E, y ≠ 0 ∧ L (g.smulRight y)}
def GRadical (cl : C →ₗ[ℚ] E) (L : Module.End ℚ E → Prop) : Submodule ℚ E :=
  LinearMap.range cl ⊓ (Submodule.span ℚ (DetectorSide L)).dualCoannihilator

theorem mem_GRadical_iff {L : Module.End ℚ E → Prop} {cl : C →ₗ[ℚ] E} {u : E} :
    u ∈ GRadical cl L ↔ u ∈ LinearMap.range cl ∧ ∀ g ∈ DetectorSide L, g u = 0 := by
  rw [GRadical, Submodule.mem_inf, Submodule.mem_dualCoannihilator]
  constructor
  · rintro ⟨hr, hall⟩ g hg; exact hall _ (Submodule.subset_span hg)
  · rintro ⟨hr, hall⟩ g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hall x hx
    | zero => simp
    | add x y _ _ hx hy => simp [LinearMap.add_apply, hx, hy]
    | smul c x _ hx => simp [LinearMap.smul_apply, hx]

/-- Exact locus: the radical is where the rank-one trap holds for every detector. -/
theorem radical_iff_trap_for_all_detectors {L : Module.End ℚ E → Prop} {cl : C →ₗ[ℚ] E} {u : E}
    (hu : u ∈ LinearMap.range cl) :
    u ∈ GRadical cl L ↔ ∀ q : E →ₗ[ℚ] ℚ, ∀ (g : E →ₗ[ℚ] ℚ) (y : E), y ≠ 0 → L (g.smulRight y) →
      q (g.smulRight y u) = 0 := by
  constructor
  · intro h q g y hy auth
    rw [LinearMap.smulRight_apply, ((mem_GRadical_iff).mp h).2 g ⟨y, hy, auth⟩, zero_smul, map_zero]
  · intro h
    rw [mem_GRadical_iff]; refine ⟨hu, fun g ⟨y, hy, auth⟩ => ?_⟩
    by_contra hgu
    have hnz : g.smulRight y u ≠ 0 := by
      rw [LinearMap.smulRight_apply]; exact fun e => hgu ((smul_eq_zero.mp e).resolve_right hy)
    obtain ⟨q, hq, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := ⊥) (by simpa using hnz) inferInstance
    exact hq (h q g y hy auth)

theorem radical_dichotomy {L : Module.End ℚ E → Prop} {cl : C →ₗ[ℚ] E} {u : E} (hu : u ∈ LinearMap.range cl) :
    u ∈ GRadical cl L ∨ ∃ g : E →ₗ[ℚ] ℚ, g ∈ DetectorSide L ∧ g u ≠ 0 := by
  by_cases h : ∀ g ∈ DetectorSide L, g u = 0
  · exact Or.inl ((mem_GRadical_iff).mpr ⟨hu, h⟩)
  · push_neg at h; exact Or.inr h

/-- (R): every licensed rank-one letter kills the pivot, for every detector and every prior. -/
theorem radical_orbit_vanishes {L : Module.End ℚ E → Prop} {cl : C →ₗ[ℚ] E} {u : E} (hu : u ∈ GRadical cl L)
    (g : E →ₗ[ℚ] ℚ) (y : E) (hy : y ≠ 0) (auth : L (g.smulRight y)) (n : ℕ) :
    (g.smulRight y) ^ (n + 1) u = 0 := by
  induction n with
  | zero => rw [pow_one, LinearMap.smulRight_apply, ((mem_GRadical_iff).mp hu).2 g ⟨y, hy, auth⟩, zero_smul]
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_zero]

/-- (NR): a licensed letter that moves the pivot. -/
theorem nonradical_moving_letter {L : Module.End ℚ E → Prop} {cl : C →ₗ[ℚ] E} {u : E}
    (hu : u ∈ LinearMap.range cl) (h : u ∉ GRadical cl L) :
    ∃ g : E →ₗ[ℚ] ℚ, ∃ y : E, y ≠ 0 ∧ L (g.smulRight y) ∧ g.smulRight y u ≠ 0 := by
  obtain ⟨g, hg, hgu⟩ := (radical_dichotomy hu).resolve_left h
  obtain ⟨y, hy, auth⟩ := hg
  exact ⟨g, y, hy, auth, by rw [LinearMap.smulRight_apply]; exact smul_ne_zero hgu hy⟩

/-- Output-side obstruction of the OWNER trap (`GSTSWordFusion.lean:487-488`). -/
theorem trap_output_invisible {q : E →ₗ[ℚ] ℚ} {g : E →ₗ[ℚ] ℚ} {y u : E}
    (trap : q (g.smulRight y u) = 0) (hgu : g u ≠ 0) : q y = 0 := by
  rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_eq_zero] at trap
  exact trap.resolve_left hgu

/-- At a trapped pivot no seeing functional can be paired with a `q`-visible cycle class. -/
theorem escape_letter_unlicensed {L : Module.End ℚ E → Prop} {q : E →ₗ[ℚ] ℚ} {cl : C →ₗ[ℚ] E} {u : E} {c : C}
    (trap : ∀ g y, L (g.smulRight y) → q (g.smulRight y u) = 0) (g : E →ₗ[ℚ] ℚ) (hgu : g u ≠ 0)
    (hc : q (cl c) ≠ 0) : ¬ L (g.smulRight (cl c)) := fun auth =>
  hc (trap_output_invisible (trap g (cl c) auth) hgu)

variable {E' C' : Type*} [AddCommGroup E'] [Module ℚ E'] [AddCommGroup C'] [Module ℚ C']

/-- Grade raising preserves the radical exactly along pulled-back probes. -/
theorem radical_map_of_pullback {L : Module.End ℚ E → Prop} {L' : Module.End ℚ E' → Prop}
    {cl : C →ₗ[ℚ] E} {cl' : C' →ₗ[ℚ] E'} {Lbar : E →ₗ[ℚ] E'} {u : E}
    (hrange : ∀ x ∈ LinearMap.range cl, Lbar x ∈ LinearMap.range cl')
    (hpb : ∀ g' ∈ DetectorSide L', ∃ g ∈ DetectorSide L, g u = g' (Lbar u)) (hu : u ∈ GRadical cl L) :
    Lbar u ∈ GRadical cl' L' := by
  rw [mem_GRadical_iff]; refine ⟨hrange _ ((mem_GRadical_iff).mp hu).1, fun g' hg' => ?_⟩
  obtain ⟨g, hg, hgu⟩ := hpb g' hg'
  rw [hgu, ((mem_GRadical_iff).mp hu).2 g hg, map_zero]

end GLMUA20
```
Repo-typed corollary (owner names; `U`, `E` as above), consequence of OWNER `word_or_native_trap`:
```lean
theorem trap_pivot_dichotomy [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0)
    (fail : ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) :
    ∃ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
      q α.val ≠ 0 ∧ H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧ q (H.cycleClass p b) = 0 ∧
      (H.cycleClass p b ∈ GRadical (H.cycleClass p) (licensed H p) ∨
       ∃ (g : E →ₗ[ℚ] ℚ) (y : E), y ≠ 0 ∧ licensed H p (g.smulRight y) ∧
         g (H.cycleClass p b) ≠ 0 ∧ q y = 0)
```
Proof: `resolve_left fail`, then `by_cases` on `GRadical`; in the second branch `nonradical_moving_letter` and
`trap_output_invisible`. Mathlib names used: `Submodule.dualCoannihilator`, `mem_dualCoannihilator`
(`LinearAlgebra/Dual/Defs.lean:349-353`), `Submodule.exists_dual_map_eq_bot_of_notMem` (`LinearAlgebra/Dual/Lemmas.lean:319-322`),
`Submodule.span_induction` (`LinearAlgebra/Span/Defs.lean:138-143`), `LinearMap.smulRight_apply`
(`Algebra/Module/LinearMap/End.lean:325`), `Module.End` (`:32`), `pow_succ'`, `pow_one`, `map_smul`, `mul_eq_zero`.
The cancellation step `smul_eq_zero` / `smul_ne_zero` for a ℚ-module uses `NoZeroSMulDivisors` /
`IsRegular` (`Algebra/NoZeroSMulDivisors/Defs.lean:40`, `Algebra/Module/Torsion/Free.lean:111,116`); the
integrator should pick the instance form. `Lbar` is the owner's `gradedRangeOperatorIntoAmbient
(successorNativeOperator V p) hK` (`hrange` is its typing); `DetectorSide L'` is `DetectorSide (licensed H (p+1))`.
