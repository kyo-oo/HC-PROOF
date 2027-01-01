# W19 — Mixed u by lower-grade descent: INDEPENDENT AUDIT of session-037 + the center route (2027-01-01)

Pin `58c25b32` (branch glm53/universal-gst-word). Owner file:line quoted at that pin. Mathlib names read from
`/tmp/mathlib-src/mathlib4-4.33.0-rc2`. Counter-model arithmetic: `python3 -I /tmp/w19_audit/check_w19.py` (a check,
not a proof). No lake/lean was run; every Lean line below is GLM-PROPOSED (unchecked). Nothing outside this file was
modified. Labels: OWNER / GLM-PROVED / GLM-PROPOSED / GLM-INFERENCE / OPEN.

## 0. Verdict
Session-037's abstract law is correct and its counterexample is correct (line-by-line, §6). Its GEOMETRIC reading is
incomplete in two ways. (i) The law "actual class times c_1(H)^j is actual" is not an owner theorem: it is the SUPPLIED
field `ArbitraryLefschetzData.lefschetz` (classical-unimplemented), and the owner proves this field is satisfied by
`cup := 0` on the zero datum, so the field alone has no nonvanishing content. (ii) "Lower grades actual" is NOT
sufficient: the smallest graded model (total dimension 2, one map) fails BOTH directions of the equivalence with
grade 0 free and every lower component actual, because `L` does not carry actual to actual. The multiplicative law is an
independent hypothesis. Net: no grade p >= 1 is acquired. The center route (d) is a true implication whose premise is
HC-strength; it terminates at a free grade only vacuously.

## 1. Target statements (exact types)
* Record OWNER `GSTGeometricRealizationStage2G.lean:126-137`: `structure HodgeBigradedBettiData (V) where
  analytification : AnalytificationData V | hodgeBigrading : ∀ p, HodgeBigrading (RationalSingularCohomology
  analytification (2*p)) (2*p) | cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology
  analytification (2*p)`. THREE fields. No cup product, no hyperplane class, no push-forward, no relation between grades.
* Target OWNER `GSTStratificationGate.lean:115-118`: `ChartHodgeStatement V H p := rationalHodgeSubspace
  (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* Notation: `F_q := RationalSingularCohomology H.analytification (2*q)`, `A_q := LinearMap.range (H.cycleClass q)`,
  `L_q : F_q →ₗ[ℚ] F_{q+1}` cup with ω, `L^{(j)} := L_{p-1} ∘ … ∘ L_{p-j} : F_{p-j} → F_p`.

## 2. (a) Re-derivation on paper
Convention. `d = dim X`, `ω = c_1(H) ∈ F_1`, `L_q(x) = ω ⌣ x`. A class `w` of degree `2k` is PRIMITIVE iff
`L^{d-2k+1} w = 0`. Lefschetz decomposition of a rational Hodge class `u` of degree `2p` (p <= d/2; for p > d/2 replace p by
d-p via hard Lefschetz, see §4): `u = Σ_{j=0}^{p} L^{(j)} u_j`, `u_j ∈ P_{p-j}` primitive of degree `2(p-j)`, each `u_j`
a rational Hodge class (the decomposition is by Hodge projectors, GLM-INFERENCE). GLM-INFERENCE check of exponents
(`/tmp/w19_audit/check_w19.py`, d=6): p=3 gives primitivity exponents L^1, L^3, L^5, L^7 for j=3,2,1,0.
Decision per j (question: "u_j actual at grade p-j" + "L^j actual" ⟹ "L^{(j)} u_j actual"?):
* j = 0: identity, nothing to decide.
* j >= 1, reading "L^j actual" = the OPERATOR carries `A_{p-j}` into `A_p` (law R3): YES, tautologically.
* j >= 1, reading "L^j actual" = the CLASS ω^j is actual (it is: `cl_j(X∩H_1∩…∩H_j)`): NO. "u_j ∈ A_{p-j}" and
  "ω^j ∈ A_j" do not give "ω^j · u_j ∈ A_p" by linear algebra: `A_p` is a subspace, not an ideal, and nothing in
  the record makes the product of two actual classes actual. This needs multiplicativity of the cycle class.
Where the multiplicativity law lives in owner Lean (searched `cycleClass` + intersect/hyperplane/cup/Chern/Gysin):
* NOT a theorem. It is the SUPPLIED field OWNER `GSTG0DArbitraryWorld.lean:203-217`
  `structure ArbitraryLefschetzData (D : ArbitraryBCInputs) where cup : ∀ V A p, F_p →ₗ[ℚ] F_{p+1} |
  lefschetz : ∀ V A p (Z : codimensionCycles V.X p), D.cycleClass V A (p+1) (successorNativeOperator V p Z) =
  cup V A p (D.cycleClass V A p Z)`. Same square as spine field `principalCutPair`
  `GSTClassicalHodgeGeometricCycleClassSpine.lean:75-77`; ledger grade classical-unimplemented
  `GSTCanonicalGenuineFamily.lean:256-281` ("cup product with the hyperplane class realizes the graded principal-cut
  successor").
* The native side `successorNativeOperator V p : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X (p+1)` OWNER
  `GSTClassicalHodgePrincipalCutSuccessorOperator.lean:177-184` is a geometry-built cut whose header says
  (`:21-25`): "The later nonvanishing/exhaustion theorem must prove that the exact-stratum filter really captures the
  projective principal-cut successors required for Lefschetz propagation; it is not assumed here."
* The cohomological side `cup` is not constructed: `ArbitraryLefschetzData.ofKernelStable` (`:470-476`) builds it as
  `gradedAmbientOperator` = `Classical.choose (LinearMap.exists_extend …)` (`GSTClassicalHodgeGradedNativeCohomology
  Realization.lean:109-113`): an arbitrary linear extension off `A_p`.
* OWNER `zeroCycleClassSpine` (`GSTClassicalHodgeGeometricCycleClassSpine.lean:162-181`) satisfies EVERY spine field,
  including `principalCutPair` with `cohomologyOperator := 0`, on the datum with `cycleClass := 0`. So the supplied
  square does not even force `cup (cl_0 [X]) ≠ 0`. `spine_laws_do_not_force_hodge` (`:186`) is the owner's own verdict.
* No cycle-level intersection product with a hyperplane exists in owner Lean (0 declarations named `*intersect*`
  with `AlgebraicCycle`/`codimensionCycles` in the signature; no `ω^j`; `GSTLefschetzCrown.lean:351-423` iterates
  `cupCarry` only on the fixed rank-12 lattice `WaveCoef`). Mathlib: no cup product on singular cohomology, no
  `ChernClass`, no Gysin, no Hodge theory ("Lefschetz" = first-order principle only, "Hodge" = p-adic period rings).
Consequence GLM-INFERENCE (one induction, not in Lean): from the field `lefschetz`, for all k, j, Z:
`cupIterate k j (D.cycleClass V A k Z) = D.cycleClass V A (k+j) (S^{(j)} Z)` with `S := successorNativeOperator`,
hence `cupIterate k j (A_k) ⊆ A_{k+j}` — the operator-level law (R3) is PAID by the supplied field. What is NOT paid
is the identification of this `cup` with the `L` of the decomposition (§3, field `cup_is_lefschetz`).

## 3. (b) The exact equivalence
Hypotheses at (V, H, p, u): (R2) `∀ j ∈ {1..p}, u_j ∈ A_{p-j}`; (R3) `∀ j, L^{(j)} A_{p-j} ⊆ A_p`; (R4) the
decomposition `u = u_0 + Σ_{j=1}^p L^{(j)} u_j` with `u_0` primitive of grade p.
Claim GLM-INFERENCE: (R2) ∧ (R3) ∧ (R4) ⟹ `[u ∈ A_p ↔ u_0 ∈ A_p]`.
Proof. Put `g_j := L^{(j)} u_j`. By (R2) `u_j = cl_{p-j} Z_j`; by (R3) `g_j ∈ A_p`. (→) `u_0 = u − Σ g_j ∈ A_p`
(subtraction). (←) `u = u_0 + Σ g_j ∈ A_p` (addition). This is session-037's `descent_iff` applied to the single
submodule `A_p ⊆ F_p`. Both directions need every `g_j ∈ A_p`; neither (R2) alone nor (R3) alone suffices.
Audit of `descent_needs_lower_grades` (`GLMProposed/GLMS37W19.lean:77-94`) line by line:
* :78-79 statement `∃ A s g u₀, mixed u₀ s g ∈ A ∧ u₀ ∉ A ∧ ¬ (∀ j ∈ s, g j ∈ A)` — the negation of the premise-free
  implication `mixed ∈ A → u₀ ∈ A`. Correct shape for "the hypothesis is not removable".
* :80-81 witnesses `A = span ℚ {(1,0)}`, `s = univ (Fin 1)`, `g = fun _ => -(0,1)`, `u₀ = (0,1)`. :81 `?_` goals in
  the order of the ∧-conjunction; `not_mem_span_e0 (one_ne_zero)` unifies `(c,d) := (0,1)`. OK.
* :82-84 `h1 : ∑ j ∈ univ, g j = -(0,1)` by `rw [Fin.sum_univ_one]` (`Mathlib/Algebra/BigOperators/Fin.lean:107`,
  `@[to_additive]` of `prod_univ_one`). OK. :85-86 `show` unfolds `mixed` (a def, defeq). OK.
* :87 `rw [h1, add_neg_cancel]` gives `(0:ℚ×ℚ) ∈ A`; :88 `Submodule.zero_mem` (`Submodule/Defs.lean:208`). OK.
* :89-94 from `hall` derive `-(0,1) ∈ A`, `Submodule.neg_mem` (`Defs.lean:321`), `rw [neg_neg]`, contradiction with
  `not_mem_span_e0`. OK. :62-71 `not_mem_span_e0`: `mem_span_singleton` (`LinearAlgebra/Span/Defs.lean:449`),
  `congrArg Prod.snd`, `Prod.smul_mk`, then `a • 0 = d`. OK.
Arithmetic (`check_w19.py`): mixed = (0,0) ∈ A, u₀ = (0,1) ∉ A, g₀ = (0,−1) ∉ A. VERIFIED.
It is not minimal: `F = ℚ`, `A = 0`, `u₀ = 1`, `g₀ = −1` (dimension 1) also refutes the premise-free implication.
Smallest abstract GRADED model (ℚ-spaces with maps `L_q`), total dimension 2, one map:
`F_0 = ℚ, A_0 = ℚ` (grade 0 FREE), `F_1 = ℚ, A_1 = 0` (grade 1 dead), `L_0 = id`. Grade-p=1 class `u = u_0 + L_0 u_1`.
* (→) fails: `u_0 = 1, u_1 = −1`: `u = 0 ∈ A_1`, `u_0 = 1 ∉ A_1`, although `u_1 = −1 ∈ A_0` IS actual (R2 holds).
* (←) fails: `u_0 = 0, u_1 = 1`: `u_0 = 0 ∈ A_1`, `u = 1 ∉ A_1`, again with `u_1 ∈ A_0`.
So (R2) — even with a free lower grade — does not suffice; (R3) fails here (`L_0 A_0 = ℚ ⊄ 0`). Realisable in the
record GLM-INFERENCE: `H' := { H with cycleClass := fun q => if q = 0 then H.cycleClass 0 else 0 }` is a valid
`HodgeBigradedBettiData V` for connected nonempty X (grade 0 true, every grade >= 1 dead), and it carries a full
`GeometricCycleClassSpine` with `cup := 0` (same witness as `zeroCycleClassSpine`; at grade 0 the square for a self-map
f on irreducible X is `cl_0(f_* [ξ]) = w • cl_0 [ξ]`, `w` the residue degree at the generic point ξ or 0 if f is not
dominant — so `cohomologyPushforward := w • id`). The spine does not exclude it. Missing field, name it `cup_is_lefschetz : ∀ q, cup V A q = L_q`,
plus (R4) itself: OPEN, not in owner Lean (hard Lefschetz / primitive decomposition on arbitrary V is absent).

## 4. (c) "Without assuming grade p": which grades are free
Question: is there q < p on the same X with `ChartHodgeStatement V H q` unconditional for arbitrary smooth projective X?
* q = 0. The fibre is free: OWNER `mem_weight_zero_fiber` (`GSTWeightZeroGateDischarge.lean:90-95`): every degree-0
  class is in `rationalHodgeSubspace (H.hodgeBigrading 0)` (= ⊤, from `rationalHodgeSubspace_eq_top_of_degree_zero`,
  `GSTFinitePointHodgeData.lean:460`). So `ChartHodgeStatement V H 0` reduces to `Function.Surjective (H.cycleClass 0)`.
  NOT unconditional for the record: `cycleClass := 0` refutes it (`zeroCycleClassData`,
  `GSTClassicalHodgeStage2GSemanticRigidity.lean:42-47`; `not_bigradedBettiHodge_zeroCycleClass :73`). OWNER proves the
  leaf is independent of the spine: `zero_spine_datum_refutes_weight_zero_generator` (`GSTWeightZeroGateDischarge.lean:392`).
  True GLM-INFERENCE (3 lines, unwritten) under: `Subsingleton (ZerothHomotopy ↥space)` (connected), `Nonempty space`,
  and the leaf `H.cycleClass 0 (codimensionZeroFundamentalCycle V) ≠ 0` — this is OWNER
  `h0_monogenic_of_nonvanishing` chain (`:176-181`, `:265-269`); the leaf is implied by OWNER `ProjectiveDegreeTraceSemantics
  V H` (`GSTClassicalHodgeProjectiveDegreeTrace.lean:74-85`, itself a SUPPLIED structure) via
  `codimensionZeroPoint_cycleClass_ne_zero` (`GSTClassicalHodgeZeroWeightLocalSeed.lean:93-101`). For the genuine cycle
  class the leaf is classical (a point evaluates to 1). Grade 0 is FREE modulo this leaf, on connected carriers only.
* q = 1 (Lefschetz (1,1)). Classically true for genuine data (exponential sequence + regular rings are UFDs, so every
  line bundle is `O(D)`, and `cl_1(D) = c_1 O(D)`). In Lean: NOT in Mathlib (no `H^1(O_X)`, no exponential sequence, no
  `c_1`; `PicardGroup.lean` is the Picard group of a ring; `AlgebraicCycle X R := locallyFinsupp X R` with only `map`).
  NOT in owner Lean: 0 declarations; `GSTLefschetzCrown.lean:17-18, :50-53` is the rank-12 lattice `WaveCoef` with two
  divisor letters H, V and `divisor_generation` on it — the header itself says "the universe owned none of the Lefschetz
  theorems (only the name of a pairing)". For the record, grade 1 is refuted by the zero datum. Grade 1 is NOT free.
* q >= 2: the Hodge conjecture; refuted for the record by the zero datum. NOT free.
* Top grade q = d (classically free, `H^{2d} = H^{d,d}`, a point has nonzero class) is not below p <= d/2.
Conclusion. Only grade 0 is free (under the leaf). The descent with only grade 0 free buys exactly the lowest piece
`L^{(p)} u_p` with `u_p ∈ F_0 = ℚ·1`, i.e. the line `ℚ·ω^p` — already the class of `X∩H_1∩…∩H_p`. It buys nothing at
grade p >= 1. Exact remaining statement:
  (R1) ∀ u_0 ∈ rationalHodgeSubspace (H.hodgeBigrading p) primitive: u_0 ∈ range (H.cycleClass p), AND
  (R2') ∀ q ∈ {1,…,p−1}: ChartHodgeStatement V H q restricted to primitive classes of grade q
   (equivalently, with (R3)+(R4): ChartHodgeStatement V H q for all q ∈ {1,…,p}), AND (R3), (R4).
(R1) is the grade-p Hodge statement on the primitive summand. The descent reduces `HC(p)` to `HC_prim(p) ∧ HC(<p)` and
removes no Hodge-strength. DOT's pairing half (`2027-01-01-0953-ist.md:18-20`, θ = Σ ± H^j u_j, "rank one θ⊗v")
additionally needs Hodge–Riemann primitive definiteness: OPEN, absent from Mathlib and owner Lean.

## 5. (d) The one new thing: descent through the CENTER
Proposition GLM-INFERENCE (CENTER DESCENT). Let `i : C.X ⟶ V.X` be a closed immersion of a smooth projective `C` of pure
codimension c, 1 <= c <= p, with data `H` on V and `HC` on C. Suppose a GRADED push-forward datum: a ℚ-linear
`i_* : codimensionCycles C.X (p−c) →ₗ[ℚ] codimensionCycles V.X p`, a linear `i_! : F_{p−c}(C) →ₗ[ℚ] F_p(V)`, and
naturality `∀ γ, H.cycleClass p (i_* γ) = i_! (HC.cycleClass (p−c) γ)`. Then for every `v ∈ F_{p−c}(C)`:
if `v ∈ range (HC.cycleClass (p−c))` then `i_! v ∈ range (H.cycleClass p)`.
Proof. `v = HC.cycleClass (p−c) γ`; then `i_! v = H.cycleClass p (i_* γ)`. (The Hodge hypothesis on v is not needed for
the implication; `ChartHodgeStatement C HC (p−c)` is what supplies it.) Two lines.
The owner's push-forward field again. It is SUPPLIED, and it has the WRONG SHAPE for a center:
* OWNER `GeometricPushforwardNaturality V H p f` (`GSTClassicalHodgePrimitivePushforwardNaturality.lean:47-58`):
  `cohomologyPushforward : F_p →ₗ F_p` and `naturality : ∀ Z, H.cycleClass p (smoothProjectiveNativePushforward V f p Z)
  = cohomologyPushforward (H.cycleClass p Z)` — a SELF-map `f : V.X ⟶ V.X`, the SAME grade p on both sides.
* OWNER `smoothProjectiveNativePushforward` (`GSTClassicalHodgeProjectivePointTransport.lean:188-194`) keeps a point
  only "when the target point still has coheight p" (`:15-17`): codimension-preserving.
* OWNER `shiftedPushforward f d p` (`GSTClassicalHodgeShiftedCyclePushforward.lean:112-116`) = `AlgebraicCycle.map f
  (relativeCodimensionWeight d) (fun y => (coheight y).toNat)` with `relativeCodimensionWeight d x = (coheight x).toNat − d`
  (`:52-53`). For a closed immersion of PURE codimension c >= 1 (the proposition's hypothesis; on smooth V every point
  of C has `coheight_X = coheight_C + c`) a source point of coheight `p−c` maps to coheight `p`, and
  `(p−c) − d = p` has no solution in ℕ: the shifted push of such a center is IDENTICALLY ZERO. (For a non-pure C it is
  nonzero only at points where coheight is preserved, i.e. off the stratum of codimension c.) W15's `transport`
  (`research/glm/universal-construction/W15-transport-exceptional.md:50-55`) is this map at `d = 0`, and W15's
  `pushforward_cycleClass` (`:277-281`) keeps grade p on both sides. Neither is the center push.
* A cycle-level center push exists on paper: Mathlib `AlgebraicCycle.map i (fun x => (coheight x).toNat + c) (fun y =>
  (coheight y).toNat)` (`Mathlib/AlgebraicGeometry/AlgebraicCycle/Basic.lean:66-70`, `mapCoeff :55-56`); that it lands in
  `codimensionCycles V.X p` needs coheight additivity along a closed immersion on a smooth V: OPEN glue (not found).
So the graded `CenterPushforward` structure of §7 must be a NEW hypothesis (GLM-PROPOSED, never an axiom).
Induction on the codimension (GLM-INFERENCE). Apply the proposition along a chain `V ⊃ C_1 ⊃ … ⊃ C_r`, `C_k` a center of
codimension c_k in `C_{k−1}`, `u = i_* v` descending to `v_r` of grade `q := p − Σ c_k` on `C_r` of dimension
`n − Σ c_k`, actual there. Then u is actual on V. The difference (dimension − grade) = n − p is invariant; the process
moves DOWN the diagonal (n,p) → (n−Σc_k, q). It reaches a free grade only if:
  (T1) q = 0, i.e. Σ c_k = p: then `v_r ∈ A_0(C_r)` means `v_r = λ [C_r]` and `u = λ · cl_p([C_r])` — the premise IS
       the conclusion (u was already the class of a codimension-p cycle);
  (T2) q = dim C_r, i.e. p = n: the original grade was already the free top grade.
Otherwise `1 <= q <= dim C_r − 1`, a non-free grade on a smaller variety — in the record refuted at every such grade by
the zero datum, classically free only at q = 1 (Lefschetz (1,1), §4). Conclusion: inside the owner's record no grade
>= 1 is free, so the center induction never terminates at a free grade except in the vacuous cases (T1)/(T2); the premise
"u is carried by a proper center with an actual descent" is itself HC-strength (it implies `u ∈ A_p`). Classically one
gets the standard corollary "a Hodge class of grade p supported on a center of codimension >= p−1, with Hodge descent
to a grade <= 1 class, is algebraic" — true, and it acquires no class not already supported that way.

## 6. (e) Audit of `GLMProposed/GLMS37W19.lean` (109 lines, committed in 58c25b32)
* Forbidden tokens: NONE (`sorry|admit|native_decide|axiom|opaque|set_option|maxHeartbeats|maxRecDepth|unsafe`:
  the only hit is the prose word "axiom" in the header, :8). `import Mathlib` only (:27). `#print axioms` x4 (:104-107).
* Mathlib names, all present at the pin: `Submodule.sum_mem` (`Algebra/Module/Submodule/Basic.lean:73`),
  `Submodule.zero_mem/add_mem` (`Submodule/Defs.lean:208/211`), `neg_mem/sub_mem` (`:321/342`),
  `mem_span_singleton` (`LinearAlgebra/Span/Defs.lean:449`; `R ∙ y` is notation for `span R {y}`, `:322`),
  `Prod.smul_mk` (generated `@[to_additive … smul_mk]` from `pow_mk`, `Algebra/Notation/Prod.lean:145-146`, simp; it is
  NOT in `Algebra/Group/Prod.lean`), `Fin.sum_univ_one` (`Algebra/BigOperators/Fin.lean:107`),
  `Finset.mem_univ` (`Data/Fintype/Defs.lean:96`, namespace Finset), `one_ne_zero` (`Algebra/NeZero.lean:32`),
  `abel` (`Tactic/Abel.lean`), `add_neg_cancel`, `neg_neg`, `smul_eq_mul`, `mul_zero` (standard).
* Suspicious steps (none fatal): :47 `abel` on a `Finset.sum` atom (fine); :68-69 `rw [Prod.smul_mk] at h2` then the
  definitional `have h3 : a • (0:ℚ) = d := h2` (projection of a constructor: defeq, fine; session-037's fallback
  `simp only [Prod.smul_mk, smul_eq_mul, mul_zero] at h2` is the safer form); :87 `rw [add_neg_cancel]` at the product
  `AddCommGroup (ℚ × ℚ)` (instance unification: low risk).
* Statement fidelity: (1) :96 docstring names `descent_is_hodge_at_lower_grades`; the declaration (:102) is
  `lowerGradesActual`. (2) :97-101 the docstring calls `lowerGradesActual A s g` "the chart Hodge statement for the lower
  grades p − j on the SAME chart X". FALSE as Lean: `g j ∈ A` lives in ONE space `F` with ONE submodule `A`; the chart
  statement at grade p−j lives in `F_{p−j}` with `A_{p−j}`; the identification needs (R3) and the field
  `cup_is_lefschetz`, neither modelled. (3) The header's "descent" is the submodule-closure law; no grade, no L, no
  decomposition occurs in the file. (4) The md's "hidden hypothesis (c)" is the (R2)-failure only; the (R3)-failure
  (§3 model M, grade 0 free) is missing. (5) The md cites `GSTUniversalGenuineClosure.lean:499` correctly (G0-D row).
* Verdict: ABSTRACT-LEAN-UNCHECKED stands; correct as algebra; its geometric annotation overclaims.

## 7. Candidate Lean for the integrator (GLM-PROPOSED, unchecked; owner vocabulary)
```lean
open GSTG0DArbitraryWorld GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G

/-- Iterated supplied cup: j steps up from grade k (no ℕ-subtraction in the types). -/
def cupIterate (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D) (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) : (k j : ℕ) → RationalSingularCohomology A (2 * k) →ₗ[ℚ]
      RationalSingularCohomology A (2 * (k + j))
  | _, 0 => LinearMap.id
  | k, j + 1 => (cupIterate D L V A (k + 1) j).comp (L.cup V A k)

/-- (R3), PAID from the SUPPLIED square `lefschetz`: the iterate carries actual classes to actual classes. -/
theorem cupIterate_mem_range (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) :
    ∀ (k j : ℕ) (x : LinearMap.range (D.cycleClass V A k)),
      cupIterate D L V A k j (x : RationalSingularCohomology A (2 * k)) ∈
        LinearMap.range (D.cycleClass V A (k + j))
  | _, 0, x => by simpa using x.2
  | k, j + 1, x => by
      obtain ⟨Z, rfl⟩ := LinearMap.mem_range.mp x.2
      rw [cupIterate, LinearMap.comp_apply, ← L.lefschetz V A k Z]
      have h := cupIterate_mem_range D L V A (k + 1) j
        ((D.cycleClass V A (k + 1)).rangeRestrict (successorNativeOperator V k Z))
      rwa [LinearMap.codRestrict_apply, Nat.add_right_comm k 1 j] at h

/-- THE DESCENT, graded form. Pieces `g j` of `u` that are already actual in grade p: `u ∈ A_p ↔ u₀ ∈ A_p`. -/
theorem descent_iff (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ)
    (u₀ : RationalSingularCohomology A (2 * p)) (g : ℕ → RationalSingularCohomology A (2 * p))
    (hg : ∀ j ∈ Finset.Icc 1 p, g j ∈ LinearMap.range (D.cycleClass V A p)) :
    (u₀ + ∑ j ∈ Finset.Icc 1 p, g j) ∈ LinearMap.range (D.cycleClass V A p) ↔
      u₀ ∈ LinearMap.range (D.cycleClass V A p) := by
  have hsum : (∑ j ∈ Finset.Icc 1 p, g j) ∈ LinearMap.range (D.cycleClass V A p) :=
    (LinearMap.range (D.cycleClass V A p)).sum_mem hg
  constructor
  · intro h
    have h0 : u₀ = (u₀ + ∑ j ∈ Finset.Icc 1 p, g j) - ∑ j ∈ Finset.Icc 1 p, g j := by abel
    rw [h0]; exact (LinearMap.range (D.cycleClass V A p)).sub_mem h hsum
  · intro h; exact (LinearMap.range (D.cycleClass V A p)).add_mem h hsum

/-- (R2) ∧ (R3) ⟹ (hg): a piece `cupIterate (p−j) j u_j` of an ACTUAL class `u_j` of grade p−j is actual in grade p.
    The grade bookkeeping `(p − j) + j = p` is `Nat.sub_add_cancel hj.2`; the integrator transports with it. -/
theorem piece_mem_range (D : ArbitraryBCInputs) (L : ArbitraryLefschetzData D)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p j : ℕ) (hj : j ∈ Finset.Icc 1 p)
    (x : LinearMap.range (D.cycleClass V A (p - j))) :
    cupIterate D L V A (p - j) j (x : RationalSingularCohomology A (2 * (p - j))) ∈
      LinearMap.range (D.cycleClass V A ((p - j) + j)) :=
  cupIterate_mem_range D L V A (p - j) j x

/-- (d) NEW hypothesis: the GRADED center push (owner's `GeometricPushforwardNaturality` has the wrong shape). -/
structure CenterPushforward (V C : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (HC : HodgeBigradedBettiData C) (i : C.X ⟶ V.X) (c p : ℕ) where
  cyclePush : codimensionCycles C.X (p - c) →ₗ[ℚ] codimensionCycles V.X p
  cohomologyPushforward : RationalSingularCohomology HC.analytification (2 * (p - c)) →ₗ[ℚ]
    RationalSingularCohomology H.analytification (2 * p)
  naturality : ∀ γ : codimensionCycles C.X (p - c),
    H.cycleClass p (cyclePush γ) = cohomologyPushforward (HC.cycleClass (p - c) γ)

/-- CENTER DESCENT: an actual class on the center pushes to an actual class on X. -/
theorem center_descent (V C : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (HC : HodgeBigradedBettiData C) (i : C.X ⟶ V.X) (c p : ℕ) (N : CenterPushforward V C H HC i c p)
    (v : RationalSingularCohomology HC.analytification (2 * (p - c)))
    (hv : v ∈ LinearMap.range (HC.cycleClass (p - c))) :
    N.cohomologyPushforward v ∈ LinearMap.range (H.cycleClass p) := by
  obtain ⟨γ, rfl⟩ := LinearMap.mem_range.mp hv
  exact LinearMap.mem_range.mpr ⟨N.cyclePush γ, (N.naturality γ).symm⟩
```
Names beyond §6: `LinearMap.mem_range` (`Mathlib/Algebra/Module/Submodule/Range.lean:68`, needs `RingHomSurjective (RingHom.id ℚ)`),
`LinearMap.rangeRestrict` (`:155`, abbrev of `codRestrict`; coe lemma `LinearMap.codRestrict_apply`), `Nat.add_right_comm`.
The recursive `cupIterate_mem_range` uses the equation lemmas of the `def cupIterate` pattern match.

## 8. Paid / assumed / open
* PAID (OWNER): weight-0 fibre is ⊤; monogenicity of H⁰ from nonvanishing on connected carriers; the spine's zero model
  (both functoriality gates are satisfiable by zero operators); `successorNativeOperator`, `smoothProjectiveNativePushforward`,
  `shiftedPushforward` as definitions; Mathlib `AlgebraicCycle.map`.
* ASSUMED (SUPPLIED fields / hypotheses): `cycleClass`, `hodgeBigrading` (G0-B/G0-C); `ArbitraryLefschetzData.cup/lefschetz`
  (G0-D, classical-unimplemented); the identification `cup = L` (new field `cup_is_lefschetz`, not in owner Lean); the
  primitive decomposition (R4); the grade-0 leaf `cl_0 [X] ≠ 0` (C-0); the graded `CenterPushforward` (new).
* OPEN: hard Lefschetz and the primitive decomposition on arbitrary V; Lefschetz (1,1) in Lean (nothing in Mathlib or
  owner); Hodge–Riemann definiteness for DOT's pairing; coheight additivity along closed immersions (glue for the
  cycle-level center push); and (R1) itself — the grade-p primitive statement, unchanged by every descent here.
