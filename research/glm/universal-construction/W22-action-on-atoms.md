# W22 (C.22) — Compiled action of the candidate escaping letters on actual atoms (GLM worker 22, 2027-01-01)

Pins: repo `58c25b32` (`glm53/universal-gst-word`); Astra `GSTSWordFusion.lean` (= WF) as in the working tree (682 lines; `d1aaaedf`
block 480-682 identical); Mathlib `/tmp/mathlib-src/mathlib4-4.33.0-rc2` (paths under `Mathlib/`). Siblings read: W15 (full), W17,
W01 §2-3, W02 §0-1, W08 §1-3; **W21 and W18 are ABSENT** in this directory (no `W18-*`, `W2*` files at write time), so (a)(iii) and
the independent probe of (d) are stated from the owner's names only. Checks (not proofs): `python3 -I /tmp/w22_check/check_w22.py`
(exact rationals; 2000 random banks per rank law). No Lean was run. Labels: OWNER / GLM-PROVED / GLM-PROPOSED (unchecked) /
GLM-INFERENCE / OPEN. Notation: `E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace (H.hodgeBigrading p)`,
`cl := H.cycleClass p`, `at x := codimensionPointCycle V.X p x` (atom), `π Z := presentationOfNativeCycle V.X p Z`, `w f x := (Scheme.Hom.residueDegree f x : ℚ)`.

## 0. Verdict

1. **Atom compilation is lossless.** `π Z x = Z.1 x.1` and `Z = realize (π Z)` (OWNER); a linear map or operator on
   `codimensionCycles V.X p` that vanishes on all atoms is `0` (OWNER `nativeLinearMap_eq_zero_of_points`,
   `nativeOperator_eq_zero_of_points`); `range cl = span ℚ {cl (at x)}` (OWNER atomic range theorem). So "the matrix IS the operator".
2. **(a)(i) transfer pair** on an atom: `(transferPair H p g c).cycleOperator (at x) = g (cl (at x)) • c = realize (g (cl (at x)) • π c)`
   (GLM-PROPOSED, 3 rewrites of OWNER lemmas). Atom matrix `M = g_B · γ_Bᵀ` (outer product), **rank ≤ 1**, `M² = g (cl c) · M`.
3. **(a)(ii) finite closed correspondence** `K`: image of `at x` is `Σ_{z ∈ leftFiber x} w (K.right) z • at (K.right z)` over the
   fiber points whose right image has coheight `p` (OWNER `nativeOperator_point` + `transition_eq_fiber_sum`). Graph of `f`: one term,
   `w f x • at (f x)` or `0`. Graph matrix: one nonzero per row, **rank = number of distinct images with nonzero residue degree**
   (GLM-INFERENCE, proof §3). For a general `K` only **rank ≤ min(#live sources, #hit images)** holds — the equality FAILS (CM1).
4. **(c)** Transfer pair: two-line computation from the definitions (OWNER `transferPair … cycleClass_natural`, WF:561-564). Correspondence:
   OWNER `cycleClass_nativeOperator` — but it is a theorem UNDER the supplied point spec `RealizesAmbientOnPoints T`; for graphs that spec is
   the SUPPLIED spine field `pushforward_naturality` (the only constructed spine instance is the zero-data one, §4).
5. **(d)** Detector read of Astra's letter on the trap pivot: `q (cl (letter b)) = g (cl b) · q α`. With Astra's `g` this is `q α ≠ 0`
   identically (`g (cl b) = 1` is the matched column WF:653-659): zero information beyond `see`. With an independent `g'` the read is
   `g' (cl b) · q α`, nonzero iff `g' (cl b) ≠ 0`; and then `g' ⊗ cl c` is **not licensed** — the exact dichotomy T4 (§5), a 3-line
   consequence of the OWNER trap clause. The trap pivot can never be escaped by a licensed rank-one letter; the remaining condition is
   W01's `Probe` at a pivot that is not the trap pivot, or a word matching `g' ⊗ α` on all atoms (§5.4).
6. W21's "intersect with `D`, push by `f`" carriers: ABSENT; no owner same-grade intersection operator on `codimensionCycles V.X p`
   exists at the pin (grep; the only graded operator is `GradedCycleClassOperatorPair V H p (p+1)`, grade-raising).

## 1. Target statements (exact Lean types; `E`, `U` as in WF:474-475, `V : SmoothProjectiveComplexScheme`, `H : HodgeBigradedBettiData V`)

```lean
-- T1 transfer-pair atom law (GLM-PROPOSED)
theorem transferPair_atom (g : E →ₗ[ℚ] ℚ) (c : codimensionCycles V.X p) (x : CodimensionPoint V.X p) :
    (GSTSConstructionField.QuantaFlux.Fusion.transferPair H p g c).cycleOperator (at x) =
      realizeFiniteCodimensionPresentation V.X p (g (H.cycleClass p (at x)) • π c)
-- T2 correspondence atom law (coefficient form; GLM-PROPOSED; RHS is OWNER by `transition_eq_fiber_sum`)
theorem nativeOperator_atom_coeff (K : FiniteClosedCorrespondence V) (x : CodimensionPoint V.X p) :
    π (K.nativeOperator p (at x)) = K.transition p x
-- T3 graph atom law (GLM-PROPOSED from OWNER `smoothProjectiveNativePushforward_point`, `nativePointPushforward_eq`)
theorem graph_atom (f : V.X ⟶ V.X) (x : CodimensionPoint V.X p) :
    smoothProjectiveNativePushforward V f p (at x) =
      if h : Order.coheight (f x.1) = p then (Scheme.Hom.residueDegree f x.1 : ℚ) • at ⟨f x.1, h⟩ else 0
-- T4a detector read on a trap pivot (GLM-PROPOSED); T4b: under `hq : q (cl c) ≠ 0`, `licensed H p (g.smulRight (cl c)) → g (cl b) = 0` (§8)
theorem trap_dichotomy (b c : codimensionCycles V.X p) (q g : E →ₗ[ℚ] ℚ)
    (trap : ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → q (g.smulRight y (H.cycleClass p b)) = 0) :
    q (H.cycleClass p ((transferPair H p g c).cycleOperator b)) = g (H.cycleClass p b) * q (H.cycleClass p c)
-- T5 probe expansion (GLM-PROPOSED): the probe read is the coefficient-weighted sum of atom reads
theorem probe_of_presentation (g : E →ₗ[ℚ] ℚ) (Z : codimensionCycles V.X p) :
    g (H.cycleClass p Z) = ∑ x ∈ (π Z).support, (π Z) x * g (H.cycleClass p (at x))
```

## 2. (a) Compiled action on atoms

**Atoms (OWNER).** `CodimensionPoint X p := {x : X // Order.coheight x = p}` (GSTNativeCodimensionCyclePresentation.lean:33-34;
`Order.coheight : α → ℕ∞` is `height` in the order dual, Mathlib/Order/KrullDimension.lean:100). `at x := ⟨Function.locallyFinsuppWithin.single x.1 1, _⟩`
(:37-48), so `(at x).1 y = if y = x.1 then 1 else 0` (`Function.locallyFinsuppWithin.single_apply`, Mathlib/Topology/LocallyFinsupp.lean:170-171).
`realize φ = φ.sum fun x q => q • at x` (:57-61); `realize (single x q) = q • at x` (:108-118, proof: `q = 0` by `simp`, else the support is `{x}`);
`realize (q • φ) = q • realize φ` (:83-106); `cl (realize φ) = φ.sum fun x q => q • cl (at x)` (:135-145, proof: `map_finsuppSum cl`);
`cl (realize (single x q)) = q • cl (at x)` (:149-158). `codimensionCycles X p` is the submodule of `AlgebraicCycle X ℚ` supported on the
coheight-`p` locus (GSTGeometricRealizationStage2D.lean:42-59). `cl` is a bare field (GSTGeometricRealizationStage2G.lean:126-137).

**Normal form (OWNER).** `V.X` is compact (GSTCompactNativeCyclePresentation.lean:115-130), every native cycle has finite support
(:25-31), `π Z := Finsupp.ofSupportFinite (fun x => Z.1 x.1) _` (:35-48) with `π Z x = Z.1 x.1` (:51-56), `π (at x) = single x 1`
(:61-78), `Z = realize (π Z)` (GSTClassicalHodgePointNormalForm.lean:80-120, proof by `realizeFiniteCodimensionPresentation_apply` :42-76,
which is `linearMap_realizeFiniteCodimensionPresentation` applied to the evaluation functional), `π (realize φ) = φ`
(GSTClassicalHodgePointKernelOperatorLift.lean:101-134, proof: `Finset.sum_eq_single` at `x`, off-diagonal terms vanish since `x.1 ≠ y.1`
for `x ≠ y`). Losslessness: `F (at x) = 0 ∀x → F = 0` (PointNormalForm:295-306; operators :312-327).

### (i) Transfer pair `transferPair H p g c` (OWNER, WF:557-564)
Defining equations (the structure literal, verified): `cycleOperator := (g.comp (H.cycleClass p)).smulRight c`, i.e.
`cycleOperator Z = g (cl Z) • c` (`LinearMap.smulRight_apply : smulRight f x c = f c • x`, Mathlib/Algebra/Module/LinearMap/End.lean:316, :325);
`cohomologyOperator := g.smulRight (H.cycleClass p c)`, i.e. `y ↦ g y • cl c`. It is Astra's letter `letter v f i = (f i).smulRight (v i)`
(WF:48) with `f i = g`, `v i = cl c`. **Value on an atom (T1):**
`cycleOperator (at x) = g (cl (at x)) • c = realize (g (cl (at x)) • π c) = Σ_{y ∈ (π c).support} g (cl (at x)) • (π c) y • at y`.
Proof of the middle equality: `← realize_presentationOfNativeCycle` on the left, `← realizeFiniteCodimensionPresentation_smul`; the last is the
definition of `realize`. Coefficients: `π (cycleOperator (at x)) = g (cl (at x)) • π c` (`presentation_realizeFiniteCodimensionPresentation`).
Extension to a cycle `Z`: `cycleOperator Z = Σ_{x ∈ (π Z).support} (π Z) x * g (cl (at x)) • c` — consistency of (T1) with linearity via
`cl Z = Σ_x (π Z) x • cl (at x)` (:135-145) and linearity of `g`. Level sets: the image of every atom is a rational multiple of the ONE cycle `c`
(support ⊆ `supp c`).

### (ii) Finite closed correspondence `K` and its graph special case (OWNER)
`FiniteClosedCorrespondence V` (GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78): `carrier`, `intoProduct : carrier ⟶ selfProduct V`
a closed immersion, finite left fibers. `left`, `right` (:83-88), `leftFiberFinset x = (leftFiber x).toFinset` with
`z ∈ leftFiberFinset x ↔ K.left z = x` (:102-111). `targetAtomPresentation p z := if coheight (K.right z) = p then single ⟨K.right z, _⟩ (w (K.right) z) else 0`
(:120-130; `_eq_single` :152-165, `_eq_zero` :169-179, both by `split`). `transition p x := (K.leftFiberFinset x.1).sum (targetAtomPresentation p)`
(:134-139; `transition_eq_fiber_sum` :183-189 is `rfl`). `nativePointImage p x := realize (transition p x)` (:143-148).
`K.presentationOperator p := Finsupp.linearCombination ℚ (K.transition p)` (Operator:95-100; on `single x 1` it is `transition p x`, :102-108).
`K.nativeOperator p := e ∘ presentationOperator ∘ e⁻¹` with `e := compactCyclePresentationLinearEquiv V.X p` (:113-120).
**Value on an atom (OWNER `nativeOperator_point`, Operator:124-137):** `K.nativeOperator p (at x) = K.nativePointImage p x = realize (K.transition p x)`,
i.e. `= Σ_{z ∈ K.leftFiberFinset x.1} targetAtomPresentation p z`; in words, `Σ z ∈ fiber(x), coheight (K.right z) = p · w (K.right) z • at (K.right z)`.
The proof is one `simp` with `presentationOfNativeCycle_point`, `Finsupp.linearCombination_apply` (Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean:59)
and `compactCyclePresentationLinearEquiv_apply` — read: it is the conjugation definition on `π (at x) = single x 1`.
Coefficient form (T2): `π (K.nativeOperator p (at x)) = K.transition p x` (`presentation_realizeFiniteCodimensionPresentation`).
The weight `w f z` is `Module.finrank (κ (f z)) (κ z)` cast to `ℚ` (Mathlib/AlgebraicGeometry/ResidueField.lean:147-149; `0` when infinite).
The docstring (:31-34) records that left fibers carry set-theoretic multiplicity one — the place where W21's point multiplicities would enter.
**Graph of `f` (OWNER).** `graphCorrespondence f` (:231-244): carrier `V.X`, `left = 𝟙`, `right = f.hom` (:247-258); the left fiber of `x` is
`{x}` (Operator:143-156); `transition p x = pointPushforwardPresentation f.hom p x` (Operator:172-187, proof: `transition_eq_fiber_sum`,
singleton sum, `graphCorrespondence_targetAtom_eq_pointPushforward` :160-168 — the two `by_cases` definitions become syntactically equal after
`graphCorrespondence_right`); `pointPushforwardPresentation f p x = if coheight (f x.1) = p then single ⟨f x.1, _⟩ (w f x.1) else 0`
(PointTransport:60-67; `_eq_single` :71-78, `_eq_zero` :81-87); `nativePointPushforward f p x = w f x.1 • at ⟨f x.1, h⟩` (:141-151);
`smoothProjectiveNativePushforward V f p (at x) = nativePointPushforward f p x` (:221-231, via `presentationOfNativeCycle_point` and
`realizePushforwardPresentation_single` :177-183); `(graphCorrespondence f).nativeOperator p = smoothProjectiveNativePushforward V f.hom p`
(Operator:202-224, one `simp` over the names above). Hence **(T3)**: `f_* (at x) = w f x • at (f x)` if `coheight (f x) = p`, else `0`.
Paper meaning (GLM-INFERENCE, authenticates only): `X` integral of dimension `n`, `W = closure {x}`, `f (closure {x}) ⊆ closure {f x} ⊆ f (W)`
so `f x` is the generic point of `f (W)`; `coheight (f x) = p ⟺ dim f (W) = n − p ⟺ f|_W` generically finite, and then `w f x = [κ (W) : κ (f (W))]`
(Fulton 1.4); `coheight (f x) > p` (contracted) gives `0`; `coheight (f x) < p` cannot occur (`dim f (W) ≤ dim W`).

### (iii) W21 carriers — ABSENT
`W21-finite-left-geometry.md` is not in the directory. No owner definition maps `codimensionCycles V.X p × codimensionCycles V.X p → codimensionCycles V.X p`
(intersection at the same grade); the graded pair `GradedCycleClassOperatorPair V H p (p+1)` (GSTClassicalHodgeCrossWeightNativePropagation.lean:46-57)
raises the grade. A composite "intersect with `D`, then push by `f`" therefore has no owner-native atom law to compile; the finite-left
geometry it would rest on is (ii), whose atom law and rank bound are complete above.

## 3. (b) Atom matrices

Bank `B = {x_1, …, x_N}`: any finite set of atoms containing `supp` of the input cycles and of their images under the family (exists by
`native_cycle_support_finite`). `M_{ij} := π (D (at x_i)) x_j` (coefficient of `at x_j` in the image of `at x_i`). By §2 a linear map on
cycles is determined by `M` (all atoms), and the class-level action is the vector `(Σ_j M_{ij} cl (at x_j))_i`, NOT a matrix: the family
`(cl (at x_j))_j` is neither independent nor free in general.

| family | `M_{ij}` | rank | nilpotency |
|---|---|---|---|
| transfer `(g, c)`, `γ_j := π c x_j`, `g_i := g (cl (at x_i))` | `g_i · γ_j` | `≤ 1`; `= 1` iff `g_B ≠ 0` and `γ ≠ 0` | `M² = g (cl c) · M`; Astra's `g (cl c) = 0` gives `M² = 0` |
| graph `f` | `w f x_i` if `f x_i.1 = x_j.1 ∧ coheight (f x_i) = p`, else `0` | `= #{j : column j ≠ 0}` = number of distinct images (in `B`) with nonzero residue degree | — |
| general `K` | `Σ_{z ∈ fiber (x_i), K.right z = x_j.1, coheight = p} w (K.right) z` | `≤ min (#{i : row i ≠ 0}, #{j : column j ≠ 0})`; equality can fail (CM1) | — |
| word `W = [(q_1, R_1), …, (q_k, R_k)]` | `Σ_i q_i M^{K_i}` (`realizedWordPair` is `add`/`smul` only, no `comp`; Algebra:256-262) | `≤ Σ_i rank M^{K_i}` | — |

**Rank proofs (GLM-INFERENCE).** *Transfer:* `M = g_B γᵀ` is a product `N×1 · 1×N`, so `rank M ≤ 1`; if `g_{i_0} ≠ 0` and `γ_{j_0} ≠ 0`
the minor `M_{i_0 j_0} ≠ 0`. `M²_{ij} = Σ_k g_i γ_k g_k γ_j = g_i (Σ_k γ_k g_k) γ_j = g (cl c) · M_{ij}`. *Graph:* row `i` has at most one
nonzero entry, in column `j(i)` with `x_{j(i)} = f (x_i)`; so column `j` is `Σ_{i ∈ S_j} w_i e_i` with `S_j = {i : j (i) = j}`, and
`S_j ∩ S_{j'} = ∅` for `j ≠ j'` (an atom has one image). A combination `Σ_j λ_j col_j = 0` read on a row of `S_j` gives `λ_j w_i = 0`, so
the nonzero columns are independent and `rank M = #{j : S_j ≠ 0}`. *General `K`:* `M = B A` where `B_{i,z} = w_z` for `z ∈ fiber (x_i)`
(rows with disjoint support: `rank B` = number of live rows) and `A_{z,j} = [K.right z = x_j]` (rows are `0` or `e_j`: `rank A` = number of
hit images); `rank (BA) ≤ min (rank B, rank A)`. Check: 2000 random banks per law, 0 violations (`check_w22.py`).

**3-atom examples** (exact rationals, `check_w22.py`). *Transfer:* `g = (1, −2, 1)`, `c = 2 x_1 + x_2` (`γ = (2, 1, 0)`): `g (cl c) = 0`,
`M = [[2,1,0], [−4,−2,0], [2,1,0]]`, rank 1, `M² = 0`; with `b = x_1`, `q = (0, 1, 0)`: `g (cl b) = 1`, `q (cl b) = 0`, `q α = 1`, read 1.
*Graph:* `f (x_1) = x_1` (deg 1), `f (x_2) = x_1` (deg 3), `f (x_3) = x_2` (deg 2): `M = [[1,0,0], [3,0,0], [0,2,0]]`, rank 2 = #{x_1, x_2};
contracting `x_3` instead gives row 3 `= 0` and rank 1. *General `K`:* `fiber (x_1) = {→ x_1 (1), → x_2 (3)}`, `fiber (x_2) = {→ x_1 (1)}`,
`fiber (x_3) = {wrong coheight}`: `M = [[1,3,0], [1,0,0], [0,0,0]]`, rank 2.

## 4. (c) Compatibility with the cycle class

**(i) Transfer pair — from the definitions (OWNER WF:561-564; proof read).** For all `Z`:
`cl (cycleOperator Z) = cl (g (cl Z) • c) = g (cl Z) • cl c` [`map_smul`] `= (g.smulRight (cl c)) (cl Z) = cohomologyOperator (cl Z)`
[`LinearMap.smulRight_apply`]. The owner's proof is `apply LinearMap.ext; intro x; simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul]`
— exactly these two steps. On the bank: `Σ_j M_{ij} cl (at x_j) = g_i · cl c = cohomologyOperator (cl (at x_i))`. Detector form: for
`q : E →ₗ[ℚ] ℚ`, `q (cl (cycleOperator Z)) = g (cl Z) · q (cl c)` (T4, first half).

**(ii) Correspondences — OWNER theorem under a SUPPLIED point spec (quote, Operator:277-288):**
```lean
theorem cycleClass_nativeOperator (K : FiniteClosedCorrespondence V) (T : E →ₗ[ℚ] E)
    (hKT : K.RealizesAmbientOnPoints (H := H) T) (Z : codimensionCycles V.X p) :
    H.cycleClass p (K.nativeOperator p Z) = T (H.cycleClass p Z) := by
  have h := LinearMap.congr_fun (K.toCycleClassOperatorPair T hKT).cycleClass_natural Z
  have hcoe : (K.toCycleClassOperatorPair T hKT).cohomologyOperator = T := rfl
  rw [hcoe, toCycleClassOperatorPair_cycleOperator] at h; exact h
```
`RealizesAmbientOnPoints K T := ∀ x, cl (K.nativePointImage p x) = T (cl (at x))` (:231-237) — the atom-level identity is the HYPOTHESIS.
Proof chain, each read: `pointTransitionKernel` (:242-252, `transition_spec` is `finitePointCycleClassMap_eq_cycleClass_realize` + `hKT`);
`finitePointClass_natural` (PointKernelOperatorLift:182-194, `Finsupp.lhom_ext`, on `single x q` both sides are `q • T (cl (at x))`);
`nativeCycleOperator_natural` (:211-228, writes `Z = realize (π Z)` and applies the previous line to `π Z`). So the theorem is linearity of
the conjugated operator plus the atom spec; it constructs nothing on `T`. *Graphs:* `hKT` is supplied by `graphRealized G f`
(GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra:162-173) from `G.pushforward_naturality p f.hom` — a FIELD of the structure
`GeometricCycleClassSpine V H` (GSTClassicalHodgeGeometricCycleClassSpine.lean:60-71; `GeometricPushforwardNaturality`, PrimitivePushforwardNaturality:47-58).
The only constructed spine is `zeroCycleClassSpine` for the zero cycle-class datum (Spine:162-181); for the honest `cl` the field is SUPPLIED.
On the bank: `Σ_j M_{ij} cl (at x_j) = T (cl (at x_i))` — the graph identity `cl (f_* Z) = f_* (cl Z)` restricted to atoms. When does some `T`
exist at all? OWNER `geometricPushforward_has_ambientAction_iff` (PointTransport:261-273): `(∃ T, cl ∘ f_* = T ∘ cl) ↔ PreservesFiniteClassRelations cl
(pointPushforwardPresentation f p)` (GSTClassicalHodgeNativePointRelationDescent.lean:333-338).

## 5. (d) Astra's escaping letter on the trap

**Data (OWNER `failure_split`, WF:626-678).** Trap branch of `word_or_native_trap` (:480-549): `α`, `q`, `b` with `see : q α ≠ 0`, `cl b ∈ U`,
`cl b ≠ 0`, `q (cl b) = 0`, and `trap : ∀ g y, licensed H p (g.smulRight y) → q ((g ⊗ y) (cl b)) = 0` (:487-488). If `α ∈ range cl` (:647-664):
`c` with `cl c = α`, `q (cl c) ≠ 0`, `r` with `r (cl b) ≠ 0` (:653-654), `g := (r (cl b))⁻¹ • (r − (r (cl c) / q (cl c)) • q)` (:655-656),
`g (cl b) = 1` (:657-659), `g (cl c) = 0` (:660-662). The escaping letter is `D := (transferPair H p g c).cohomologyOperator = g ⊗ α`
(:673-677 shows it is licensed for no word: otherwise `trap g (cl c)` gives `q (g (cl b) • α) = 0`, but it is `q α ≠ 0`).

**Compiled action.** Write `b = Σ_i β_i x_i` (`β = π b`) and `c = Σ_j γ_j y_j` (`γ = π c`). By (T1) and (T5):
`letter b := cycleOperator b = g (cl b) • c = (Σ_i β_i g (cl x_i)) • (Σ_j γ_j y_j) = Σ_j (Σ_i β_i g (cl x_i)) γ_j • y_j`, supported on `supp c`;
`g (cl b) = Σ_i β_i g (cl (at x_i))` (the probe read is the coefficient-weighted sum of atom reads). Atom matrix (§3): `M_{ij} = g (cl x_i) γ_j`,
`M² = 0`. **Detector read:** `q (cl (letter b)) = q (g (cl b) • α) = g (cl b) · q α = (Σ_i β_i g (cl x_i)) · q α`, nonzero iff
`g (cl b) ≠ 0 ∧ q α ≠ 0`.

**Circularity of the owner's `g` (matched column, W08 T2).** `r` comes from `exists_linearFunctional_separating_submodule ⊥ (cl b)`
(GSTClassicalHodgeAtomicAnnihilator.lean:36-71): its proof picks `Module.Free.chooseBasis ℚ (E ⧸ ⊥)`, a basis vector `i` in which `cl b` has a
nonzero coordinate, and returns that coordinate functional. So `r` (hence `g`) is a function of `cl b`, chosen to be nonzero on it;
`g (cl b) = 1` is a tautology and the read is `q α ≠ 0` — literally the hypothesis `see`. The letter is a correct OBSTRUCTION (it is not
licensed), not an acquisition; `q` is likewise a function of `(P, α)` (W02 §0.3).

**Non-circular version (W18 absent; stated as a hypothesis).** Let `g' : E →ₗ[ℚ] ℚ` be fixed independently of `(b, c)` (a probe from the
Hodge–Riemann pairing against a primitive piece of `u`, W17 §4, or any functional fixed before the seed is chosen). Then
`read (g') := q (cl ((g' ⊗ α) b)) = g' (cl b) · q α`, nonzero iff `g' (cl b) ≠ 0`.

**Exact dichotomy on the trap pivot (T4; GLM-PROPOSED from the OWNER trap clause).** For EVERY `g'`:
`licensed H p (g'.smulRight α) → q ((g' ⊗ α) (cl b)) = 0` [trap] `→ g' (cl b) · q α = 0` [`smulRight_apply`, `map_smul`] `→ g' (cl b) = 0` [`q α ≠ 0`].
Hence, on the trap pivot `u = cl b`, for every functional `g'`: **`read (g') ≠ 0 ⟺ g' (cl b) ≠ 0 ⟹ ¬ licensed (g' ⊗ α)`.** A licensed
probe is blind on `u`; a probe that sees `u` has no licensed letter with output `α` (indeed with any `q`-visible output `y`, since the trap
clause quantifies over all `y`). The nonzero read is a licence detector, not an escape.

**Remaining condition, exactly.** A licensed fold escaping the prior span needs a genuine pivot `u' = cl b' ∈ U`, `u' ≠ 0`, and a licensed
rank-one letter `g' ⊗ y` with `q (y) ≠ 0` and `g' (u') ≠ 0` — W01's `Probe` (W01:171-172). For `u' = cl b` (the trap pivot) this is impossible
by T4; so the condition is: `Probe` at a pivot that is not the trap pivot (W19's lower-grade pieces `u_j`, W17 §3), OR a word `W` whose
cohomological atom action equals `x ↦ g' (cl (at x)) α` on all atoms — then `point_adjust` (WF:572-595: `S := ⟨R.geometry, R.cohomologyOperator + (D − A), _⟩`,
`W' := (1, S) :: (−1, R) :: W`, needs ONE realized correspondence `R`) makes `g' ⊗ α` licensed, and T4 then forces `g' (cl b) = 0`. In atom
terms: `∃ W, ∀ i, Σ_k M^W_{ik} cl (at x_k) = g' (cl (at x_i)) α` — a word matrix equal, after `cl`, to the rank-one matrix of §3.
`point_gap` (WF:599-619; read: `nil` case via `smoothProjective_cycleClass_range_eq_atomic_span`, `cons` case via `point_adjust`) is the
contrapositive: no such word for Astra's `g`.

## 6. Paid / assumed / open
* PAID (OWNER, proofs read): atoms and normal form (§2); `nativeOperator_point`, `transition_eq_fiber_sum`, graph identities (§2(ii));
  `transferPair` and its naturality (WF:557-564); `cycleClass_nativeOperator` under a point spec (§4(ii)); `point_adjust`, `point_gap`,
  `failure_split` data `α, q, b, c, g` (WF:480-678); `exists_linearFunctional_separating_submodule`.
* ASSUMED: the spine field `pushforward_naturality` for the honest `cl` (graph compatibility, §4(ii)); compactness of `V.X` (proved, OWNER);
  standard push-forward of cycles on paper (authenticates `w f x` only).
* GLM-PROPOSED (unchecked): T1-T5, the extension formulas of §2(i), the bank identities of §3-4.
* OPEN: a licensed probe `g'` with `g' (u') ≠ 0` at some genuine `u'` (W01 `Probe`); a word matching a rank-one letter on atoms; W21's
  multiplicities for the left fiber (the owner's `transition` uses multiplicity one, :31-34).

## 7. Counter-models and failed identities
* **CM1 "rank of a general correspondence matrix = number of distinct right images" — FALSE.** Two atoms, `fiber (x_1) = {→ x_1 (1), → x_2 (1)}`,
  `fiber (x_2) = {→ x_1 (2), → x_2 (2)}`: `M = [[1,1],[2,2]]`, rank 1, two distinct right images. Rows are proportional because both fibers see
  the same images with proportional weights. The equality is special to functional transitions (graphs); the general law is the bound of §3.
  Next definition: the factor `A` (right-image indicator) must have independent columns ON THE LIVE ROWS, i.e. no two live sources may have
  proportional image distributions.
* **CM2 the trap with the Hodge statement true (ℚ³ atom world; W02 §3, not repeated in detail).** `E = ℚ³`, three atoms with independent
  classes `e_1, e_2, e_3` (`range cl = E ⊇ U`), licence `{λ · id}` (no rank-one letter licensed), `b = x_1`, `c = x_3`, `q = e₃^*`.
  Astra: `r = e₁^*`, `g = e₁^*`, read `= 1`. Any independent `g'` with `g' (e₁) ≠ 0` has read ≠ 0 and no licence; `e₂^*`, `e₃^*` read 0.
  The letter exists for every visible `α`; nothing is acquired.
* **F1 "Astra's read is a detection of `b`" — FALSE as information.** With `g (cl b) = 1` the read `g (cl b) · q α` is `see`; the model of
  CM2 shows a read of 1 for a pivot that no licensed letter can move.
* **F2 "the transfer pair needs a rank-one atom matrix to be matched by a word" — not an obstruction.** A word matrix `Σ_i q_i M^{K_i}` pushed
  through `cl` may equal `g' ⊗ α` although each `M^{K_i}` has rank > 1 (the image vectors `cl (at x_j)` are dependent in general). No
  matrix-rank obstruction to licensing exists; only T4 does.

## 8. Candidate Lean for the integrator (GLM-PROPOSED, unchecked; no Lean file written)
```lean
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation GSTClassicalHodgePointKernelOperatorLift
  GSTClassicalHodgeProjectivePointTransport GSTClassicalHodgeFiniteClosedCorrespondence
variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)

/-- T1. -/
theorem transferPair_atom (g : E →ₗ[ℚ] ℚ) (c : codimensionCycles V.X p) (x : CodimensionPoint V.X p) :
    (transferPair H p g c).cycleOperator (codimensionPointCycle V.X p x) =
      realizeFiniteCodimensionPresentation V.X p
        (g (H.cycleClass p (codimensionPointCycle V.X p x)) • presentationOfNativeCycle V.X p c) := by
  have h1 : (transferPair H p g c).cycleOperator (codimensionPointCycle V.X p x) =
      g (H.cycleClass p (codimensionPointCycle V.X p x)) • c := by
    simp only [transferPair, LinearMap.smulRight_apply, LinearMap.comp_apply]
  rw [h1]
  conv_lhs => rw [← realize_presentationOfNativeCycle V.X p c]
  exact (realizeFiniteCodimensionPresentation_smul V.X p _ _).symm

/-- T2. -/
theorem nativeOperator_atom_coeff (K : FiniteClosedCorrespondence V) (x : CodimensionPoint V.X p) :
    presentationOfNativeCycle V.X p (K.nativeOperator p (codimensionPointCycle V.X p x)) = K.transition p x := by
  rw [K.nativeOperator_point, nativePointImage, presentation_realizeFiniteCodimensionPresentation]

/-- T4 (second half; the first half is `(transferPair H p g c).cycleClass_cycleOperator b` + `map_smul`). -/
theorem trap_forces_blind_probe (b c : codimensionCycles V.X p) (q g : E →ₗ[ℚ] ℚ)
    (hq : q (H.cycleClass p c) ≠ 0)
    (trap : ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → q (g.smulRight y (H.cycleClass p b)) = 0)
    (hlic : licensed H p (g.smulRight (H.cycleClass p c))) : g (H.cycleClass p b) = 0 := by
  have h := trap g (H.cycleClass p c) hlic
  rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hq

/-- T5. -/
theorem probe_of_presentation (g : E →ₗ[ℚ] ℚ) (Z : codimensionCycles V.X p) :
    g (H.cycleClass p Z) = ∑ x ∈ (presentationOfNativeCycle V.X p Z).support,
      (presentationOfNativeCycle V.X p Z) x * g (H.cycleClass p (codimensionPointCycle V.X p x)) := by
  rw [← realize_presentationOfNativeCycle V.X p Z, linearMap_realizeFiniteCodimensionPresentation]
  simp [Finsupp.sum, map_smul, smul_eq_mul]
```
Integrator notes: T1's `conv_lhs` is needed because `c` also occurs inside `presentationOfNativeCycle V.X p c`; T2's `rw` uses the
equation lemmas of `nativePointImage` and `transition` (both plain definitions); T3 is `smoothProjectiveNativePushforward_point` followed by
`nativePointPushforward_eq` / `pointPushforwardPresentation_eq_zero` + `realizeFiniteCodimensionPresentation_zero`; T4 is W01 Case 3's closing
input in atom form and needs nothing beyond WF:480-678. Checks: `python3 -I /tmp/w22_check/check_w22.py` (transfer/graph/general-K rank laws,
`M² = g (cl c) M`, CM1).
