# W23 — Commutator escape: a detected native output and a licensed fold escaping the prior span (GLM session 037)

## Assignment
Task C.23: connect a detected native output to a licensed fold escaping the prior span.
Files: `GSTQuantaFluxEscape.lean` (whole, 104 lines), `GSTSWordFusion.lean:540-600`, slice S11.

## Answer in one sentence
Conditional on a live commutator at the old seed, the escape is honest linear algebra: a commutator
output outside the prior span forces one of the two folds' native outputs outside the prior span (e),
that output is detected by a functional blind on the prior span (c) and is exactly a licensed fold that
is not invariant on the prior span (d, f), which the owner's licence turns into a genuine cycle class —
but the live commutator is an unproduced supply.   Label: REDUCED

## Exact statements relied on (file:line, quoted)
- `GSTQuantaFluxEscape.lean:17` `def Across (T U : Module.End ℚ A) : Prop := ∀ a, U (T a) = T (U a)`
- `:71-72` section variables `(C F G : RealizedCorrespondenceKrylovCertificate V H p)`.
- `:76-87` `native_escape`, hypotheses quoted exactly:
  - `:77` `(f : Across C.hodgeOperator F.hodgeOperator)`
  - `:78` `(g : Across C.hodgeOperator G.hodgeOperator)`
  - `:79-80` `(live : F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed))`
  conclusion `:81-87`: `∃ W : RealizedCorrespondenceKrylovCertificate V H p, (W = F ∨ W = G) ∧
  H.cycleClass p ((realizedWordPair W.word).cycleOperator C.seedCycle) = (W.hodgeOperator C.seed).val ∧
  (W.hodgeOperator C.seed ∉ Submodule.span ℚ (Set.range C.hodgeOrbit)) ∧
  (∀ n, ¬ MatchAt C (W.hodgeOperator C.seed) n) ∧
  ∃ q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ, q (W.hodgeOperator C.seed) ≠ 0 ∧ ∀ i, q (C.hodgeOrbit i) = 0`
- `:48-52` the abstract engine `order_escape`: `(step : ∀ n, x (n+1) = T (x n)) (f : Across T F) (g : Across T G)
  (live : F (G (x 0)) ≠ G (F (x 0))) : F (x 0) ∉ Submodule.span ℚ (Set.range x) ∨ G (x 0) ∉ Submodule.span ℚ (Set.range x)`;
  proof `:53-69` through `central_read` (`:21-46`).
- `:94-95` the detector: `GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule _ _ fresh`;
  statement `GSTClassicalHodgeAtomicAnnihilator.lean:36-42`.
- `:96` licence link `(realizedWordPair W.word).cycleClass_cycleOperator C.seedCycle`.
- `GSTSWordFusion.lean:557-564` `transferPair (g : E →ₗ[ℚ] ℚ) (c : codimensionCycles V.X p)` with
  `cycleOperator := (g.comp (H.cycleClass p)).smulRight c`, `cohomologyOperator := g.smulRight (H.cycleClass p c)`.
- `GSTSWordFusion.lean:572-580` `point_adjust`: from agreement on every native point it builds `W'` with the same
  cycleOperator and `cohomologyOperator = D`.
- `GSTRelativeGramTrace.lean:102-109` the owner's call shape:
  `obtain ⟨f, hfx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance` … `(Submodule.mem_bot ℚ).mp hmem`.
- Mathlib v4.33.0-rc2, raw source: `Mathlib/LinearAlgebra/Dual/Lemmas.lean:319-322`
  `exists_dual_map_eq_bot_of_notMem {R M} [Ring R] [AddCommGroup M] [Module R M] {p : Submodule R M} {x : M}
  (hx : x ∉ p) (hp' : Projective R (M ⧸ p)) : ∃ f : Dual R M, f x ≠ 0 ∧ p.map f = ⊥`;
  `Mathlib/Algebra/Module/LinearMap/End.lean:59` `mul_apply (f g : Module.End R M) (x : M) : (f * g) x = f (g x) := rfl`;
  `Mathlib/Algebra/Module/LinearMap/Defs.lean:883` `sub_apply … := rfl`;
  `Mathlib/Algebra/Module/Submodule/Lattice.lean:72-74` `variable (R) in theorem mem_bot` (so `Submodule.mem_bot ℚ`).
  Every other Mathlib name used occurs in repository `.lean` files (grep): `LinearMap.sub_apply` (58 files),
  `Submodule.sub_mem`, `.zero_mem`, `.add_mem`, `.smul_mem`, `Submodule.span_le`, `Submodule.subset_span`,
  `Submodule.span_induction` (52), `pow_one`, `sub_self`, `map_smul`, `smul_smul`, `LinearMap.smulRight_apply` (15),
  `Classical.byContradiction`.

## Result
Dictionary (abstract → repository): `F` = `ClassicalHodgeFiber V H p`; `K` = `Submodule.span ℚ (Set.range C.hodgeOrbit)`;
`x` = `C.seed` = `C.hodgeOrbit 0`, so `x ∈ K`; `A`, `B` = `F.hodgeOperator`, `G.hodgeOperator`; `T` = `C.hodgeOperator`;
`Lic W` = `W.word : RealizedCorrespondenceWord V H p`.

| item | statement | correspondence in `native_escape` |
|---|---|---|
| (a) `commutator_mem_of_invariant` | `Invariant K A → Invariant K B → ∀ x ∈ K, (A*B-B*A) x ∈ K` | invariance shadow of the engine: with the escape negated (`F.seed ∈ K`), `f` gives `Invariant K F.hodgeOperator` (bridge), and (a) gives `[F,G] seed ∈ K` |
| (b) `escape_of_nonzero_commutator` | contrapositive of (a) at `x ∈ K` (false without `x ∈ K`: for `K = ⊥` every operator preserves `K`) | "one of the two letters is not invariant on the prior span" |
| (c) `detector_of_point`, `detector_form` | `(A*B-B*A) x ∉ K → ∃ q, q ((A*B-B*A) x) ≠ 0 ∧ ∀ y ∈ K, q y = 0` | exactly the detector conjunct `:86-87` |
| (d) `escape_of_hit` | `Lic W → x ∈ K → W x ∉ K → ¬ Invariant K W ∧ ¬ (span ℚ (range n ↦ (W^n) x)) ≤ K` | first half = the escape conjunct `:84`; second half is new: the escaping word's own Krylov span is not inside the prior span |
| (e) `one_of_two_escapes` | `(A*B-B*A) x ∉ K → A (B x) ∉ K ∨ B (A x) ∉ K` (no `x ∈ K` needed) | the disjunction `order_escape` proves (`:51-52`), here from a stronger hypothesis and with no commutation hypothesis |
| (f) `fold_is_unlicensed_on_prior_span` | for licensed `W`: `(∃ x ∈ K, W x ∉ K) ↔ ¬ Invariant K W` | the detected native output of the task; the licence enters the proof nowhere |
| `live_of_escape` | `(A*B-B*A) x ∉ K → A (B x) ≠ B (A x)` | (e)'s hypothesis implies `live` (`:79-80`) since `0 ∈ K`; the converse fails (`live` allows a nonzero commutator inside `K`) |
| `escape_of_detected` | `x ∈ K → (∀ y ∈ K, q y = 0) → q (W x) ≠ 0 → W x ∉ K` | detection is escape: the detected output `:86-87` is the escape `:84` |
| `invariant_of_commute_of_hit` | `(∀ a, A (T a) = T (A a)) → A (x 0) ∈ span ℚ (range x) → Invariant (span ℚ (range x)) A` | the bridge for `f`, `g` (`:77-78`) |

Findings.
1. Two routes, not one. The repository proves the escape from `live` (an inequality) plus the two global
   commutation hypotheses, via `central_read`, which yields the EQUALITY `F (G x₀) = G (F x₀)` when both outputs lie
   in the span. Items (a)–(f) are the invariance route: they reach the same disjunction (e) from the stronger
   hypothesis "(A*B-B*A) x ∉ K" with no commutation hypothesis. (a) alone cannot re-derive `order_escape`, because
   "commutator ∈ K" does not contradict `live`.
2. Which letter escapes is not determined. From `A (B x) ∉ K` one cannot conclude `¬ Invariant K A` (take `A = id`,
   `B` arbitrary); only `¬ (Invariant K A ∧ Invariant K B)` is forced (b).
3. Recycling the escape's detector into `transferPair` gives no next `live`. `transferPair g c` acts on cohomology as
   `y ↦ g y • H.cycleClass p c`. The detector of `:86-87` vanishes on the prior span, so two such transfers built from
   orbit-blind detectors commute at every point of the prior span (`commutator_smulRight_eq_zero_of_blind`), in
   particular at the old seed; they cannot supply the `live` commutator there.
4. What the detected output does license: with the detector `q` of `:86-87` and any genuine cycle `c` with
   `H.cycleClass p c ≠ 0`, the licensed transfer `transferPair q c` hits at the escaped point, with native output
   `q (W.seed) • H.cycleClass p c ≠ 0`. This is a rank-one hit on an already known cycle class: it supplies neither a
   new direction nor cyclicity.
5. (Reading, not formalised.) `point_adjust` (`:572-580`) shows the licence constrains the cohomology operator only on
   native cycle-class points: any `D` agreeing there is realised by a licensed word with the SAME cycle operator. So
   "licensed and not invariant on the prior span" is cheap off the native range, while the genuine-cycle output at
   the seed is unchanged by the adjustment.

Status of C.23: REDUCED. The escape is honest linear algebra GIVEN a live commutator at the old seed — that is
`native_escape` itself (`:76-98`), with the detector derived, not assumed. The live commutator is an unproduced
supply: BRIEF §3 (F5, F6) and the circularity audit `research/glm/session-037/W38-circularity-audit.md`, item 7
(lines 121-130: "NOT CIRCULAR … But `live` is an undischarged supply (three realized certificates, nonzero commutator
at the old seed) that nothing in the cone produces (F6)"), summarised at line 146 ("items 1, 2, 6, 7 discharge nothing
(equivalences, trichotomy, `live`)"). Not redone here.

## Lean file
`GLMProposed/GLMS37W23.lean` — 190 lines, `import Mathlib` only, header `GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED
(session 037, W23)`. Label: ABSTRACT-LEAN-UNCHECKED (never compiled). Definition: `Invariant`. Theorems (13, each
followed by `#print axioms`): `commutator_apply`, `commutator_mem_of_invariant` (a), `escape_of_nonzero_commutator`
(b), `escape_of_detected`, `detector_of_point`, `detector_form` (c), `escape_of_hit` (d), `one_of_two_escapes` (e),
`live_of_escape`, `fold_is_unlicensed_on_prior_span` (f), `invariant_of_commute_of_hit`, `commutator_smulRight`,
`commutator_smulRight_eq_zero_of_blind`. No `sorry` / `admit` / `native_decide` / `axiom` / `opaque` / `maxHeartbeats`.

## Places that supply the wanted cycle under another name
- `GSTQuantaFluxEscape.lean:82-83` (via `:96` `cycleClass_cycleOperator`): the genuine cycle
  `(realizedWordPair W.word).cycleOperator C.seedCycle`, whose class equals `(W.hodgeOperator C.seed).val`, a Hodge
  class outside the old orbit span — but only under `f`, `g`, `live`.
- `GSTSWordFusion.lean:557-564`: `transferPair q c`, a licensed pair realising `q y • H.cycleClass p c` on the
  cohomology side; a genuine cycle only when a genuine `c` is already given.
- Otherwise none found in the two files read.

## Slice audit (S11)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| `GSTTailFFourthDimension.lean` | 2416 | 3-adic digit laws for `4^(3^s * core)` (`digit3`, `omegaCutWord`): extended observation law (`tower_observation_digit_two` :73), descent blade (:110-:169), ignition bands (:186-:566), named inputs `tailF_row_primitive` (:612) and `tailF_tower_primitive` (:621), their composition (:633), crown (:683), uniform ignition (:1961), survivor dust (:1999), window laws (:2120-:2393) | No. It lies in the import closure of `GSTHodgeProofSpine`, `GSTUniversalGenuineClosure`, `GSTCanonicalGenuineFamily` and `GSTQuantaFluxEscape` (import-graph walk: present in each; direct importers `GSTCoherentCosmology`, `GSTTailFInfiniteRead`, `GSTTailFOneLane`, `GSTTailFProof`, `HCProof`, `waves/GSTNCohomology`, `waves/GSTVortexSingularity`), but it has 0 occurrences of Hodge / cycleClass / Submodule / Krylov / LinearMap, and its external users consume only digit laws (`GSTClimbInfiniteFamily.lean:719,760`; `GSTCoherentCosmology.lean:94`; `waves/GSTVortexSingularity.lean:206,218`; `waves/GSTVortexSingularityV2.lean:61-71`) | Inputs are hypotheses: `tailF_row_primitive`, `tailF_tower_primitive`, `erdos_ternary_2_universal_of_tailF` (:684), `omega_diagonal_survivor_dust` (:1999); 12 `def … : Prop`. Defect flag: `set_option maxHeartbeats 20000000` (:5) and `set_option maxRecDepth 1000000` (:4); the first is a BRIEF §0.5-forbidden token for new files. No `sorry` / `native_decide` / `axiom`. |

## Repair notes
None assigned.

## What remains
Unproduced, for the given chart `(V, H, p)` — the supply that `native_escape` consumes:
`∃ C F G : RealizedCorrespondenceKrylovCertificate V H p, Across C.hodgeOperator F.hodgeOperator ∧
Across C.hodgeOperator G.hodgeOperator ∧ F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed)`.
Beyond the escape (not touched here): some escaping licensed word must be cyclic,
`Submodule.span ℚ (Set.range (hodgeOrbit C')) = ⊤` (`IsKrylovCyclic`); (d) only shows that the escaping word's
orbit span is not contained in the prior span.
