# W17 (independent audit + extension) — the native pivot `u` and its primitive pieces

Branch `glm53/universal-gst-word` @ `58c25b32` (Astra's `GSTSWordFusion.lean`, 683 lines, in the working tree). Audited object:
`research/glm/session-037/W17-native-pivot-trap.md` and `GLMProposed/GLMS37W17.lean`. Only this file was written.
Labels: OWNER (file:line) / GLM-PROPOSED (Lean, UNCHECKED) / GLM-INFERENCE (paper) / OPEN. Notation: `E := RationalSingularCohomology
H.analytification (2*p)`, `U := rationalHodgeSubspace (H.hodgeBigrading p)`, `cl := H.cycleClass p`, `A := LinearMap.range cl`.

## 1. Target statements
(a) Verify every owner statement quoted by session-037; decide "every licensed (rank-one) letter preserves the prior range".
(b) The trap pivot `u ∈ A ∩ U` as `u = Σ_j L^j u_j` (`u_j` primitive of grade `p − j`); owner names for `L`, primitivity, decomposition.
(c) Mathlib-only abstract lemma behind DOT's 0953 §1 claim, plus the counter-models.
(d) Line audit of `GLMS37W17.lean`.

## 2. (a) Verification of session-037's quotations — all verbatim in the working tree (OWNER)
| item | quoted | working tree (verbatim core) |
|---|---|---|
| `pivot` | `GSTSWordFusion.lean:295-304` | `theorem pivot {n : ℕ} (h : controls z v f n) (fresh : raw z v n ∉ prior z v n) : ∃ u ∈ prior z v (n+1), u ≠ 0 ∧ ∀ i < n, f i u = 0`; witness `raw z v n - y` (`:298`) |
| `Train` | `:342-345` | `letters : ∀ i < n, L (letter v f i)`, `ready : ∀ m ≤ n, controls z v f m`, `fresh : ∀ i ≤ n, raw z v i ∉ prior z v i` |
| licence predicate | `:340` | `variable (L : Module.End ℚ H → Prop)` — arbitrary, no invariance field |
| trap output | `:413-415` | `∃ u ∈ prior z v (n+1), u ≠ 0 ∧ ∀ (g : H →ₗ[ℚ] ℚ) (b : H), L (g.smulRight b) → g.smulRight b u ∈ prior z v (n+1)` |
| `stuck` | `:433-438` | `by_cases stuck : ∀ (g) (b), L (g.smulRight b) → g.smulRight b u ∈ prior z V (n+1)`; the other branch is `hit : g.smulRight b u ∉ prior` + `append_fold` |
| theorem | `:480-488` | `word_or_native_trap`; second disjunct: `∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → q (g.smulRight y (H.cycleClass p b)) = 0` |
| `sub`, `pin` | `:498-503`, `:504-507` | `P := Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).val))` (`:497`); `sub : prior z v (n+1) ≤ P`; `pin : P ≤ U` |
| `native` | `:526-529` | `native : P ≤ LinearMap.range (H.cycleClass p)` via `⟨C.nativeOrbit j, C.nativeOrbit_cycleClass j⟩` |
| budget, pivot extraction | `:491`, `:521-525` | `grow_train z (licensed H p) hz (Module.finrank ℚ U + 1)`; `bound : n ≤ Module.finrank ℚ U`; `obtain ⟨u,hu,nonzero,stuck⟩ := stop.resolve_left …` |
| final step | `:548-549` | `⟨pin (sub hu), nonzero, blind _ (sub hu), fun g y auth => blind _ (sub (stuck g y auth))⟩` |
| `licensed` | `GSTSOriginalWord.lean:19-22` | `(∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧ ∀ y ∈ U, A y ∈ U` |
| word algebra | `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:256-262`, `:265-271` | `realizedWordPair ((q,R) :: W) = .add (.smul q R.operatorPair) (realizedWordPair W)`; `realizedWord_range_stable : ∀ alpha ∈ range cl, (realizedWordPair W).cohomologyOperator alpha ∈ range cl` |

Verdict on 037's two claims: (i) "trap disjunct = `n = 1` instance of the trap law for RANK-ONE letters": CORRECT (`:487-488` quantifies only
`g.smulRight y`; `:549` is `blind _ (sub (stuck g y auth))`). (ii) "'every licensed word preserves the prior range' is not expressed in
Astra's file": CORRECT (`:340`, `:342-345`). (iii) 037's further sentence "the disjunct already implies orbit-completed blindness" is right
but its stated reason (theorem (e), which needs `W u ∈ prior`) does not apply to the *stated* theorem, which exposes only `q (W u) = 0`;
a `q`-level argument repairs it (§5, item 4).

### Decision: is the hypothesis true for rank-one letters? ("prior range" has two readings)
**Claim A — image of `P` inside `A` (GLM-INFERENCE, owner-native).** For every licensed letter `W` (rank-one or not) and `x ∈ P`:
`W x ∈ A` and `W x ∈ U`. Proof: `licensed H p W` gives a word `Word` with `(realizedWordPair Word).cohomologyOperator = W`
(`GSTSOriginalWord.lean:20`); `realizedWord_range_stable Word` gives `W α ∈ A` for `α ∈ A`; `native` gives `x ∈ A`; conjunct 2 of
`licensed` (`:21-22`) with `pin` gives `W x ∈ U`. Hence `W '' P ⊆ A ∩ U`, and for the pivot (`hu : u ∈ prior`, `sub hu : u ∈ P`):
`W u ∈ A ∩ U`. In the concrete shape the task names, `g ∘ cl ⊗ c` on cycles = `transferPair H p g c` (`GSTSWordFusion.lean:557-565`,
`cohomologyOperator := g.smulRight (H.cycleClass p c)`), the image of all of `E` lies in `span {cl c} ⊆ A`; but `transferPair` need not be
licensed (`failure_split`, `:639-643`, exhibits a case where no word agrees with it on all points), so Claim A rests on
`realizedWord_range_stable`, not on that shape. Consequence for a licensed rank-one letter `g ⊗ y`: since `P ≠ 0` (`u ≠ 0`), either
`g|_P = 0` or `y ∈ A`; in both cases `(g ⊗ y) '' P ⊆ A`. **Answer: yes, `W '' P ⊆ range cl` — for every licensed letter.**
**Reading 1 (`K := A`, DOT's "prior actual range A", 0953:9): hypothesis TRUE and OWNER-paid** (`realizedWord_range_stable`). Abstract law
(b) then gives `(W ^ n) u ∈ A ∩ U` for all licensed `W`, all `n`. It yields NO blindness: `q` is blind on `P` only (`blind`, `:545`), and
`P ⊊ U` in the trap branch (`¬ ok`, `:494-496`).
**Reading 2 (`K := prior z v (n+1)` or `P`, the "prior span"): hypothesis NOT provable and false in general.** `hit` (`:350`, `:437-438`) is
exactly a licensed rank-one letter with `(g ⊗ b) u ∉ prior`; `Train.fresh` at index `n` is its recorded consequence (`:392-406`). Smallest
counter-model inside `grow_train` (arbitrary `L`): `F = ℚ²`, `z = e₁`, `v 0 = e₂`, `f 0 = e₁*`, `letter 0 = e₁* ⊗ e₂`,
`letter 0 e₁ = e₂ ∉ span {e₁} = prior z v 1`. For `L = licensed H p` the concrete status is OPEN (it is the negation of the `hit` case;
when `prior = P = A ∩ U` every licensed letter does preserve it). For rank-one letters the hypothesis is not needed: 037's theorem (e)
upgrades `W u ∈ prior` to `(W ^ n) u ∈ prior`.

## 3. (b) The primitive pieces of `u`
### 3.1 Standard topology (GLM-INFERENCE, authenticating only)
`X = V.X` smooth projective over ℂ, `d = dim_ℂ X`, hyperplane class `h ∈ U_1 ⊂ E_1`. `L_p : E_p →ₗ[ℚ] E_{p+1}`, `L_p x = x ∪ h`; it carries
`U_p` into `U_{p+1}` (type (1,1)). Primitive subspace `Prm_p := ker (L^{d-2p+1} : E_p → E_{d-p+1})` for `2p ≤ d`, `Prm_p := 0` for `2p > d`.
Hard Lefschetz gives the direct-sum decomposition `E_p = ⊕_{j=0}^{p} L^j Prm_{p-j}` (summands with `2(p-j) > d` vanish), by Hodge
sub-structures, hence for the pivot — which by `:530` is `u = cl b` with `b` genuine, `u ∈ P ⊆ A ∩ U`, `u ≠ 0` (`:548`):
`u = Σ_{j=0}^{p} L^j u_j`, unique, with `u_j ∈ Prm_{p-j} ∩ U_{p-j}` a rational primitive Hodge class of grade `p − j` (DOT 0953:15 "u = Σ H^j u_j").
The `u_j` are rational Hodge classes but need NOT be genuine: the owner's own p = 2 extraction file says so
(`GSTUniversalCodimensionTwoPrimitiveExtraction.lean:173-176`). DOT's "lower `u_j` actual, `u_0` actual by subtraction" is an induction on
grade (item 19), not a consequence of the trap.

### 3.2 Owner names (grep over owner `.lean`, excluding `GLMProposed/`, `research/`)
| concept | owner name | file:line | kind |
|---|---|---|---|
| cup with `h`, grade 1 → 2 | `GeometricHigherLefschetzData.cupH : ClassicalHodgeFiber V H 1 →ₗ[ℚ] ClassicalHodgeFiber V H 2` | `GSTUniversalCodimensionTwoPrimitiveExtraction.lean:56` | structure FIELD |
| primitive test, grade 2 | `.primitiveTest : Fiber 2 →ₗ[ℚ] Fiber (d-1)` | `:57` | FIELD |
| two-step L, hard Lefschetz | `.cupH2 : Fiber 1 →ₗ[ℚ] Fiber (d-1)`, `.hardLefschetz : Function.Surjective cupH2`, `.twoStepCompatibility` | `:58-62` | FIELD |
| native cup | `.nativeCupH : codimensionCycles V.X 1 →ₗ[ℚ] codimensionCycles V.X 2`, `.nativeNaturality` | `:63-68` | FIELD |
| primitive remainder, p = 2 | `primitiveHodgeRemainder`, `primitiveHodgeRemainder_primitive : primitiveTest (remainder α) = 0`, `Hodge_class_eq_primitive_plus_native_cycle : α = remainder α + nativeToHodgeFiberLinear G (correction α)` | `:113-120`, `:124-133`, `:137-146` | theorems under the interface |
| hyperplane L, 1 → d−1 | `HyperplaneDivisorHardLefschetz` (`.hodgeLefschetz`, `.hardLefschetz`, `.nativeHyperplaneIntersect`, `.intersection_cycleClass`) | `GSTUniversalLefschetzCurveCycles.lean:55-71` | structure, no instance |
| Lefschetz (1,1) | `DivisorsRepresentHodge11 H : ∀ beta : Fiber 1, ∃ D, H.cycleClass 1 D = beta.1` | `GSTUniversalLefschetzCurveCycles.lean:77-80` | Prop interface |
| hard Lefschetz iso | `bettiHardLefschetz : WL ≃ₗ[ℚ] WH` | `GSTCardinalLowHalfLefschetzTransfer.lean:42` | hypothesis parameter |
| "Lefschetz" on digit models | `lefschetzOp (g : WaveCoef) : WaveCoef` (`WaveCoef := WaveCell → ℤ`, `waves/GSTWaveCohomology.lean:108`), `lefschetz_injective_below_middle`, `lefschetz_surjective_3/4/5`, `lefschetz_respects_kunneth`, `the_lefschetz_crown`; `cosmicLefschetz : Module.End ℤ CompletedCosmos` (`CompletedCosmos := CosmicCell → ℤ`) | `GSTLefschetzCrown.lean:255, 624, 700, 1074, 1335`; `GSTUniversalLefschetzCosmology.lean:368`; `GSTWorldCosmology.lean:50` | combinatorial, not `E` |
| "Lefschetz moment" | `lefschetzTomography`, `nonzero_hodgeClass_has_nonzero_lefschetzMoment` (kernel `Nat.choose (2*(j-i)) (j-i)`) | `GSTClassicalHodgeLefschetzTomography.lean:45-49, 84, 241` | finite multiplicity chart |
| GST "two-step Lefschetz" | `ambientTwoStepLefschetz i j := extendHodgeEndomorphism (twoSlotHodgeOperator i j (diagonalLefschetzQ 2 2))` | `GSTClassicalHodgeUniversalTwoSlotNativeClosure.lean:98-101` | lifted matrix unit |
| cup product on `E`; `L_p : E_p → E_{p+1}`; hyperplane class `h`; `Prm_p` for general `p`; decomposition for general `p`; Hodge–Riemann form / `∫_X` on `E`; `dim V.X` | — | — | ABSENT (only the ambient `ProjectiveOverC.n`, `GSTProjectiveOverC.lean:75-80`; `PolarizedMiddle`, `GSTLawStackRound32.lean:61-66`, is a ℤ placeholder shape) |

`GeometricHigherLefschetzData` has no constructed instance anywhere (every occurrence is a parameter; grep). `HodgeBigradedBettiData`
(`GSTGeometricRealizationStage2G.lean:126-137`) has only `analytification`, `hodgeBigrading`, `cycleClass`.
**Missing to say "primitive pieces of `u`" in owner Lean:** (1) a cup/Lefschetz map between the grades of `E` with `L (U_p) ⊆ U_{p+1}`;
(2) the class `h ∈ U_1` of a hyperplane divisor of `V`; (3) `d = dim V.X`; (4) `Prm_p = ker (L^{d-2p+1})` for general `p` (only `primitiveTest`
for `p = 2` exists, as a field); (5) hard Lefschetz as a theorem on `E` (only fields / hypotheses); (6) the decomposition beyond the p = 2
two-piece form; (7) the pairing of §4 and its definiteness. The only paid instance of "u ∈ A ∩ U" is `:526-530`.

## 4. (c) Abstract Hodge–Riemann lemma (Mathlib-only, GLM-PROPOSED, unchecked)
DOT 0953:15 verbatim: "Trapped arbitrary u may have f_H(u)=0. If primitive u genuine, self pairing nonzero by honest primitive definiteness →
actual probe." Convention chosen: on grade `p` the pairing is `B_p (x, u) = ∫_X x ∪ u ∪ h^{d-2p}` (degree `2p + 2p + 2(d-2p) = 2d`), and the
Hodge–Riemann bilinear relation says `σ_p • B_p` is positive definite on the real primitive space with `σ_p = (-1)^{k(k-1)/2}|_{k=2p} = (-1)^p`.
(The sign `(-1)^{p(p-1)/2}` is the degree-`p` sign; it differs from `(-1)^p` at `p = 1, 2` — checked.) The lemma ASSUMES the sign rule.
`h^p` (the `θ = H^p` probe of W04:171) is `B (·, h^p)`; it is not a primitive class.
```lean
import Mathlib
namespace GLMUA17
variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- The probe "pair against `u`": `x ↦ B x u`. -/
def probe (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (u : E) : E →ₗ[ℚ] ℚ := LinearMap.flip B u
theorem probe_apply (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (u x : E) : probe B u x = B x u := rfl

/-- ABSTRACT HODGE–RIEMANN DEFINITENESS.  Sign rule ASSUMED (`hsign`, `hdef`). -/
theorem primitive_definite (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (Prm : Submodule ℚ E) (σ : ℚ)
    (hsign : σ = 1 ∨ σ = -1) (hdef : ∀ u ∈ Prm, u ≠ 0 → 0 < σ * B u u) :
    ∀ u ∈ Prm, u ≠ 0 → B u u ≠ 0 ∧ probe B u u ≠ 0 := by
  intro u hu hne
  have hpos := hdef u hu hne
  have hB : B u u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  exact ⟨hB, by simpa [probe_apply] using hB⟩

/-- Counter-model, `X = E × E`, `p = 1`, `d = 2` (W04:171).  Basis `F₁ = ![1,0]`, `F₂ = ![0,1]`,
`∫ Fᵢ² = 0`, `∫ F₁F₂ = 1`; `exB x y = ∫ x ∪ y`; `h = ![1,1]`; `exT x = ∫ x ∪ h` is the
primitive test on a surface (`ker exT` = primitive subspace). -/
def exB : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂' (fun x y => x 0 * y 1 + x 1 * y 0)
    (by intro a b c; simp only [Pi.add_apply]; ring)
    (by intro r a c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro a b c; simp only [Pi.add_apply]; ring)
    (by intro r a c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
theorem exB_apply (x y : Fin 2 → ℚ) : exB x y = x 0 * y 1 + x 1 * y 0 := rfl
def exT : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0 + LinearMap.proj 1
theorem exT_apply (x : Fin 2 → ℚ) : exT x = x 0 + x 1 := by
  simp only [exT, LinearMap.add_apply, LinearMap.proj_apply]

/-- The sign rule holds here with `σ = -1 = (-1)^p`. -/
theorem exE_hodgeRiemann : ∀ u ∈ LinearMap.ker exT, u ≠ 0 → 0 < (-1 : ℚ) * exB u u := by
  intro u hu hne
  have h1 : u 1 = -u 0 := by
    have h := LinearMap.mem_ker.mp hu; rw [exT_apply] at h; linarith
  have h0 : u 0 ≠ 0 := by
    intro h0; apply hne; funext i; fin_cases i <;> simp [h0, h1]
  rw [exB_apply, h1]
  nlinarith [mul_self_pos.mpr h0]

/-- FAILURE FOR NON-PRIMITIVE `u`: `F₁` is not primitive (`exT F₁ = 1`), yet `B F₁ F₁ = 0`: the probe
"pair against `F₁`" kills `F₁`. -/
theorem exE_F1 : exT (![1, 0] : Fin 2 → ℚ) ≠ 0 ∧ exB (![1, 0]) (![1, 0]) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [exT_apply]; norm_num
  · rw [exB_apply]; norm_num

/-- W04:171: the pivot `F₁ − F₂` IS primitive (`exT = 0`), its self-pairing is `-2 ≠ 0`, and the fixed
probe `θ = h` ("pair against `h^p`") kills it — so the probe must be `u` itself, not `h^p`. -/
theorem exE_pivot :
    exT (![1, -1] : Fin 2 → ℚ) = 0 ∧ exB (![1, -1]) (![1, -1]) = -2 ∧ exB (![1, -1]) (![1, 1]) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [exT_apply]; norm_num
  · rw [exB_apply]; norm_num
  · rw [exB_apply]; norm_num
end GLMUA17
```
Reading. `primitive_definite` is exactly "self pairing nonzero ⟹ the functional `x ↦ B x u` does not kill `u`"; "genuine" plays no role in it
(it only makes the probe "actual": pairing against `cl b`). Outside `Prm` nothing holds: `exE_F1`. The task's parenthetical "failure for
non-primitive `u` with `u = F₁ − F₂`" conflates two facts (checked with `python3 -I`): `F₁ − F₂` is primitive with self-pairing `-2`; what it
shows is that the FIXED probe `h^p` fails (`B (F₁ − F₂, h) = 0`); the non-primitive failure is `F₁` (`B (F₁,F₁) = 0`). Also "deg u = 0 ⟹
primitive" (W04:153) is valid only for `p = 1`: on `(P¹)⁴` (`d = 4`, `p = 2`) `u = ab − cd` has `∫ u h² = 0` but `∫ u h a = -1 ≠ 0`.
Checks run (`python3 -I`, not proofs): all identities above, and the sign table for `p ≤ 4`.

## 5. (d) Line audit of `GLMProposed/GLMS37W17.lean` (148 lines, `import Mathlib` only)
Forbidden tokens: none (`sorry`, `admit`, `native_decide`, `axiom` declarations, `set_option` absent; the only "axiom" text is `#print axioms`).
Mathlib names, each confirmed in `/tmp/mathlib-src/mathlib4-4.33.0-rc2`: `Module.End` (`Mathlib/Algebra/Module/LinearMap/End.lean:32`, abbrev,
`instMonoid` `:69`), `Module.End.one_apply` (`:56`), `Module.End.mul_apply` (`:59`), `pow_succ'` (`Mathlib/Algebra/Group/Defs.lean:702`),
`pow_zero`/`pow_one` (core), `Submodule.span_le` (`Mathlib/LinearAlgebra/Span/Defs.lean:82`, stated `span R s ≤ p ↔ s ⊆ p`),
`Submodule.subset_span` (`:77`), `Submodule.zero_mem` (`Mathlib/Algebra/Module/Submodule/Defs.lean:208`), `Submodule.add_mem`,
`Submodule.smul_mem`, `LinearMap.add_apply` (`Mathlib/Algebra/Module/LinearMap/Defs.lean:835`), `LinearMap.smul_apply` (`:751`),
`LinearMap.smulRight`/`smulRight_apply` (`Mathlib/Algebra/Module/LinearMap/End.lean:316`, `:325`), `inv_smul_smul₀`
(`Mathlib/Algebra/GroupWithZero/Action/Units.lean:59`), `map_zero`. Names used in §4: `LinearMap.flip`/`flip_apply`
(`Mathlib/LinearAlgebra/BilinearMap.lean:113`, `:122`), `LinearMap.mk₂'` (`:86`), `LinearMap.proj`/`proj_apply`
(`Mathlib/LinearAlgebra/Pi.lean:87`, `:100`), `LinearMap.ker`/`mem_ker` (`Mathlib/Algebra/Module/Submodule/Ker.lean:60`, `:64`),
`mul_self_pos` (`Mathlib/Algebra/Order/Ring/Unbundled/Basic.lean:565`), `Vector.cons_val_zero`/`cons_val_one`
(`Mathlib/Data/Fin/VecNotation.lean:126`, `:269`), `lt_irrefl` (core).
| line | step | finding |
|---|---|---|
| 32-36, 79-85 | `simpa [pow_zero, Module.End.one_apply]`, `rw [pow_succ', Module.End.mul_apply]` | same shape as CI-green `GLMSingleWord.lean:97-102`; OK |
| 40-44, 49-54 | `W : Module.End ℚ F` vs `S : Set (F →ₗ[ℚ] F)` | OK by defeq (abbrev) |
| 59-66 | `linear_closure_invariant` | OK; trivial and says nothing about licence or about `prior` |
| 76 | RHS `¬ (∀ x ∈ span ℚ (range fun n => (W ^ n) u), W x ∈ K)` | statement TRUE (⇐: `W (Σ c_n W^n u) = Σ c_n W^{n+1} u`). Docstring `:68-73` "fails to preserve K on the Krylov span" and 037 §5 "preservation restricted to the Krylov span" are AMBIGUOUS: read as `W x ∈ span` it is always true (`W (span {W^n u}) ⊆ span {W^{n+1} u}`) and the iff would be false; the Lean text is the correct reading |
| 91 | `apply Submodule.span_le.mpr` with goal `∀ x ∈ span ℚ (range …), W x ∈ K` | SUSPICIOUS: `span_le.mpr` concludes `span R ?s ≤ ?p`, i.e. `∀ x, x ∈ ?s → x ∈ ?p`; unifying `x ∈ ?p` with `W x ∈ K` fails (would need `?p := K.comap W`, which the unifier cannot invent). Fix: insert `show Submodule.span ℚ (Set.range (fun n : ℕ => (W ^ n) u)) ≤ K.comap W` before line 91 (defeq by `Submodule.mem_comap`, `Mathlib/Algebra/Module/Submodule/Map.lean:189`, `Iff.rfl`) |
| 113-137 | `rank_one_trap_of_stuck` | statement and proof OK: `g u = 0` branch gives `((g ⊗ y)^(m+1)) u = 0`; otherwise `y = (g u)⁻¹ • (g u • y) ∈ K`, so `W x = g x • y ∈ K` for all `x` |
| 117, 128 | `by_cases`, `inv_smul_smul₀ hgu` | axioms `propext, Classical.choice, Quot.sound` expected (037's expectation; not verifiable here) |
Fidelity: (a'),(a),(b),(c),(d),(d'),(e) match their descriptions except the wording at line 76. (e) is NOT the statement "the trap disjunct
implies orbit blindness": (e) needs `W u ∈ prior`, the disjunct exposes `q (W u) = 0` only.

## 6. Paid / assumed / open
* PAID (OWNER): the trap pivot `u ∈ prior ⊆ P ⊆ A ∩ U`, `u ≠ 0`, `u = cl b` (`:498-530`, `:548`); `W '' P ⊆ A ∩ U` for every licensed `W` (§2,
Claim A, by `realizedWord_range_stable` + `licensed`); the `n = 1` blindness for licensed rank-one letters (`:487-488`, `:549`).
* ASSUMED: the Hodge–Riemann sign rule (`hdef`) — standard topology, authenticating only; the Lefschetz decomposition (§3.1).
* GLM-PROPOSED (unchecked): `GLMS37W17.lean` (one repair at line 91), the §4 and §7 code.
* OPEN: orbit blindness for general licensed words (`∀ W licensed, ∀ n, q (W^n u) = 0`) — Claim A only gives `W^n u ∈ A ∩ U`; preservation of
`prior` by licensed letters for `L = licensed H p`; every §3.2 item marked ABSENT; genuineness of the pieces `u_j` (DOT's lower-grade descent).

## 7. Candidate Lean for the integrator (GLM-PROPOSED, unchecked)
1. Abstract lemma and counter-models: §4.
2. Repair of `GLMS37W17.lean:91`: the `show … ≤ K.comap W` line above.
3. `q`-level rank-one law (repairs 037's implication; abstract, Mathlib-only; `variable {F : Type*} [AddCommGroup F] [Module ℚ F]`):
```lean
theorem rank_one_orbit_blind (q : F →ₗ[ℚ] ℚ) (u : F) (g : F →ₗ[ℚ] ℚ) (y : F)
    (hu : q u = 0) (h1 : q (g.smulRight y u) = 0) (n : ℕ) :
    q ((g.smulRight y ^ n) u) = 0 := by
  by_cases hgu : g u = 0
  · have kill : ∀ m : ℕ, ((g.smulRight y) ^ (m + 1)) u = 0 := by
      intro m; induction m with
      | zero => simp [pow_one, LinearMap.smulRight_apply, hgu, zero_smul]
      | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, map_zero]
    cases n with
    | zero => simpa [pow_zero, Module.End.one_apply] using hu
    | succ m => rw [kill m]; exact map_zero _
  · have hy : q y = 0 := by
      rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left hgu
    have mult : ∀ m : ℕ, ∃ c : ℚ, ((g.smulRight y) ^ (m + 1)) u = c • y := by
      intro m; induction m with
      | zero => exact ⟨g u, by rw [pow_one, LinearMap.smulRight_apply]⟩
      | succ m ih =>
          obtain ⟨c, hc⟩ := ih
          refine ⟨c * g y, ?_⟩
          rw [pow_succ', Module.End.mul_apply, hc, LinearMap.smulRight_apply, map_smul, smul_eq_mul]
    cases n with
    | zero => simpa [pow_zero, Module.End.one_apply] using hu
    | succ m =>
        obtain ⟨c, hc⟩ := mult m
        rw [hc, map_smul, hy, smul_zero]
```
4. Repo-typed corollary of the OWNER theorem (orbit-completed trap for rank-one letters), in `GSTSConstructionField.QuantaFlux.Fusion`:
```lean
theorem word_or_native_trap_orbit [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ U) (hz : H.cycleClass p a ≠ 0) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨
    ∃ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
      q α.val ≠ 0 ∧ H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧ q (H.cycleClass p b) = 0 ∧
      ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) →
        ∀ n : ℕ, q ((g.smulRight y) ^ n (H.cycleClass p b)) = 0 := by
  obtain ⟨C, hC⟩ | ⟨α, q, b, see, hb, nz, blind, trap⟩ := word_or_native_trap H p a ha hz
  · exact Or.inl ⟨C, hC⟩
  · exact Or.inr ⟨α, q, b, see, hb, nz, blind,
      fun g y auth n => rank_one_orbit_blind q (H.cycleClass p b) g y blind (trap g y auth) n⟩
```
5. Repo-typed target once a cup/Lefschetz interface exists (§3.2 items 1,2,4,7): with `B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ`, `Prm : Submodule ℚ E`, `σ`
satisfying `hsign`, `hdef`, for every genuine `b` with `H.cycleClass p b ∈ Prm`, `H.cycleClass p b ≠ 0`:
`probe B (H.cycleClass p b) (H.cycleClass p b) ≠ 0` — an instance of `primitive_definite`; its use for DOT's descent additionally needs the
genuine decomposition of `u` and the licence of `probe B u ⊗ cl v`, neither of which is in owner Lean.
