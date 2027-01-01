# W22 — C.22: compile the word's action on actual atoms (pair-signal law)  (GLM session 037)

## Assignment
Boss task C.22 "Compile its action on actual atoms": read `GSTQuantaFluxClosure.lean:140-320`
(`Start`, `FinalPush`, `read_atom`, `PairSignal`, `hit_iff_pair`, `close_weight`), abstract the
pair signal on two atoms with an honest letter, prove the pair-signal law (a)–(e) in a
Mathlib-only file, and audit slice S10.

## Answer in one sentence
The owner's `PairSignal` on two atoms is *exactly* `M.det ≠ 0` for the 2×2 matrix of readings
(rows `q`, `q ∘ A`; columns `cl a`, `cl b`); compiled with an honest letter it forces a read atom
(`q (cl a) ≠ 0 ∨ q (cl b) ≠ 0`, (b)) and therefore produces a genuine cycle `c` with
`q (cl c) ≠ 0` (e) — the acceptance conclusion of BRIEF F1 at the atom — while a detector blind
on all cycle classes never hits (c); so the atomic route does not bypass the supply, it *is* the
supply.   Label: `REDUCED` (to: `∃ c, q (cl c) ≠ 0`); the Lean is `ABSTRACT-LEAN-UNCHECKED`.

## Exact statements relied on (file:line, quoted)
`GSTQuantaFluxClosure.lean` (296 lines; the task's range 140–320 ends at 294):

```lean
-- :141-145  the requested nonzero reading ("the hit")
def FinalPush : Prop :=
  ∀ (α : ClassicalHodgeFiber V H p) (q d : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p),
    q α.val ≠ 0 → H.cycleClass p z ∈ U → q (H.cycleClass p z) = 0 →
    d (H.cycleClass p z) ≠ 0 →
    ∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0
-- :149-151
def Start : Prop :=
  (∀ α : ClassicalHodgeFiber V H p, α = 0) ∨
  ∃ a : codimensionCycles V.X p, H.cycleClass p a ∈ U ∧ H.cycleClass p a ≠ 0
-- :203-204
def atomRead (x : CodimensionPoint V.X p) : E :=
  H.cycleClass p (codimensionPointCycle V.X p x)
-- :208-219  (verbatim)
theorem read_atom (f : E →ₗ[ℚ] ℚ) (z : codimensionCycles V.X p)
    (h : f (H.cycleClass p z) ≠ 0) :
    ∃ x : CodimensionPoint V.X p, f (atomRead H p x) ≠ 0 := by
  classical
  by_contra hn
  have sub : pointCycleClassSpan p (H.cycleClass p) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change f (atomRead H p x) = 0
    exact Classical.byContradiction fun he => hn ⟨x,he⟩
  rw [← smoothProjective_cycleClass_range_eq_atomic_span V H p] at sub
  exact h (sub (show H.cycleClass p z ∈ LinearMap.range (H.cycleClass p) from ⟨z,rfl⟩))
-- :223-226  (verbatim)
def PairSignal (q : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E) : Prop :=
  ∃ x y : CodimensionPoint V.X p,
    q (atomRead H p x) * q (A (atomRead H p y)) ≠
    q (atomRead H p y) * q (A (atomRead H p x))
-- :273-279  (statement verbatim)
theorem hit_iff_pair (q d : E →ₗ[ℚ] ℚ) (A : Module.End ℚ E)
    (lic : licensed H p A) (quiet : Quiet H p q d A)
    (z : codimensionCycles V.X p)
    (hz : H.cycleClass p z ∈ U) (qz : q (H.cycleClass p z) = 0)
    (dz : d (H.cycleClass p z) ≠ 0)
    (pureAtoms : ∀ x, atomRead H p x ∈ U) :
    q (A (H.cycleClass p z)) ≠ 0 ↔ PairSignal H p q A := by
-- :153-154  the consumer
theorem close_weight [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (start : Start H p) (push : FinalPush H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
```
Inputs of `read_atom`: `GSTClassicalHodgeAtomicSpan.lean:129`
`smoothProjective_cycleClass_range_eq_atomic_span (V) (H) (p) : LinearMap.range (H.cycleClass p) = pointCycleClassSpan p (H.cycleClass p)`
(no hypothesis; proved from compactness of a smooth projective scheme).

## Result
**Correspondence.**  Owner → abstract: `E ↦ F`, `codimensionCycles V.X p ↦ C`,
`H.cycleClass p ↦ cl : C →ₗ[ℚ] F`, `atomRead x ↦ cl (atom x)`, licensed word `A ↦ T.coh` of an
honest letter `T = ⟨cyc, coh, natural : cl ∘ₗ cyc = coh ∘ₗ cl⟩` (style of `GLMSingleWord.lean:41-44`),
`q ↦ q : F →ₗ[ℚ] ℚ`, the two atoms `x y ↦ a b : C`.  With
`M := !![q (cl a), q (cl b); q (A (cl a)), q (A (cl b))]` (def `readingMatrix`):

| item | theorem (`GLMS37W22`) | statement |
|---|---|---|
| (a) | `pairDet_eq` | `M.det = q x * q (A y) - q y * q (A x)`; with `(x,y) = (cl a, cl b)`: `M.det = q (cl a) * q (A (cl b)) - q (cl b) * q (A (cl a))`, i.e. `M.det ≠ 0 ↔ PairSignal` (the owner's inequality is `sub_ne_zero` of this) |
| (b) | `hit_needs_a_read_atom` | `M.det ≠ 0 → q x ≠ 0 ∨ q y ≠ 0` |
| (c) | `blind_detector_never_hits` | `(∀ c, q (cl c) = 0) → (readingMatrix q A (cl a) (cl b)).det = 0` |
| (c+) | `blind_never_sees_word` | blind `q` + honest `T`: `q (T.coh (cl c)) = 0` for every `c` (naturality) |
| (d) | `pairSignal_iff_independent` | `M.det ≠ 0 ↔ LinearIndependent ℚ ![![q x, q (A x)], ![q y, q (A y)]]` |
| (e) | `supply_is_conclusion_atoms` | `(∃ x ∈ ({cl a, cl b} : Set F), q x ≠ 0) → ∃ c : C, q (cl c) ≠ 0` |
| (b)+(e) | `pair_hit_gives_cycle` | `M.det ≠ 0 → ∃ c : C, q (cl c) ≠ 0` for an honest letter |
| extra | `coh_apply`, `pairDet_eq_shift` | `T.coh (cl c) = cl (T.cyc c)`; hence `M.det = q (cl a) * q (cl (T.cyc b)) - q (cl b) * q (cl (T.cyc a))`: the word's action on the atoms is the cycle operator's action, read by `q` alone |
| extra | `read_atom` | abstract copy of `:208-219`: if `∀ z, cl z ∈ span ℚ (range (cl ∘ atom))` then `f (cl z) ≠ 0 → ∃ i, f (cl (atom i)) ≠ 0` |

Proofs. (a) `Matrix.det_fin_two_of` (`Determinant/Basic.lean:814`, also used at
`GSTNativeAntiGraphDfold.lean:83`). (b) contraposition: `q x = q y = 0` makes the first row of
`M` zero. (c) same on both atoms. (c+) `rw [coh_apply, hblind]`. (d) both directions through
`Matrix.mulVec_injective_iff_isUnit` (`NonsingularInverse.lean:360`, used at
`GSTNativeCriticalNormalContacts.lean:47`) and `Matrix.isUnit_iff_isUnit_det` +
`isUnit_iff_ne_zero`: `M *ᵥ g = g 0 • (q x, q (A x)) + g 1 • (q y, q (A y))` (`mulVec_readingMatrix`),
so a dependent pair gives a nonzero kernel vector of `M.mulVec` (non-unit, det = 0) and det ≠ 0
makes `M.mulVec` injective. (e) `rcases` on `Set.mem_insert_iff`/`Set.mem_singleton_iff`.

**Status of C.22: `REDUCED`.**  Compiling the word's action on atoms reduces the push to a supply
on atoms: `FinalPush`'s conclusion `q (A (H.cycleClass p z)) ≠ 0` is, via `hit_iff_pair` (under
`pureAtoms`), the pair signal, which by (b)+(e) *is* `∃ c : codimensionCycles V.X p, q (H.cycleClass p c) ≠ 0`
with `q α ≠ 0` — the acceptance target's conclusion of BRIEF F1 for `(α, q)`.  No construction
in the atomic route produces this for arbitrary `X` from free data (BRIEF F5): the route
converts a supply into a hit and back, it does not create the supply.

**Where the repo assumes the nonzero reading.**
* `close_weight` `:153-154` takes `(push : FinalPush H p)`: the hypothesis whose conclusion
  `∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0` `(:145)` is the nonzero reading.
* `Start` `:151`: `∃ a, H.cycleClass p a ∈ U ∧ H.cycleClass p a ≠ 0` — a nonzero native cycle class.
* `word_or_blocked` `:118-125` extracts `see : q α.val ≠ 0` and `read : d (H.cycleClass p z) ≠ 0`.
* `native_escape` (`GSTQuantaFluxEscape.lean:76-79`) assumes
  `live : F.hodgeOperator (G.hodgeOperator C.seed) ≠ G.hodgeOperator (F.hodgeOperator C.seed)`.

**Hidden hypothesis flagged.**  `hit_iff_pair :278` requires `pureAtoms : ∀ x, atomRead H p x ∈ U`
(purity of *all* point-cycle classes, although `hit_of_pair` uses it for two atoms only).  No
module of the repo proves it for arbitrary smooth projective `X` (only `lineZero/lineOne_pointCycleClass_mem`
on special lines); `hit_iff_pair` and `PairSignal` have no caller outside the file.

## Lean file
`GLMProposed/GLMS37W22.lean` (174 lines, `import Mathlib`, no repo imports).  Theorems: `coh_apply`,
`read_atom`, `pairDet_eq`, `mulVec_readingMatrix`, `hit_needs_a_read_atom`, `blind_detector_never_hits`,
`blind_never_sees_word`, `pairDet_eq_shift`, `pairSignal_iff_independent`, `supply_is_conclusion_atoms`,
`pair_hit_gives_cycle`; `#print axioms` for each (expected `[propext, Classical.choice, Quot.sound]`,
`read_atom` and `hit_needs_a_read_atom` use `by_contra`/`Classical.byContradiction`).  Label:
`ABSTRACT-LEAN-UNCHECKED`.  Identifier check: every Mathlib name occurs in a repo `.lean` file
(`Matrix.det_fin_two_of`, `Matrix.mulVec_apply`, `Matrix.mulVec_sub`, `Matrix.mulVec_zero`,
`Matrix.mulVec_injective_iff_isUnit`, `Matrix.isUnit_iff_isUnit_det`, `isUnit_iff_ne_zero`,
`Fintype.linearIndependent_iff`, `Fin.sum_univ_two`, `Matrix.cons_val_zero/one`, `Set.mem_insert_iff`,
`Set.mem_singleton_iff`, `LinearMap.comp_apply`, `LinearMap.congr_fun`, `Submodule.span_le`);
`Matrix.det_fin_two_of : Matrix.det !![a, b; c, d] = a * d - b * c` and
`Matrix.mulVec_injective_iff_isUnit : Function.Injective A.mulVec ↔ IsUnit A` were also read at the raw
source of v4.33.0-rc2.  `Matrix.det_two`, `Matrix.det_ne_zero_iff`, `Matrix.exists_mulVec_eq_zero_iff`
do **not** occur in the repo (the last is absent from `NonsingularInverse.lean` at that tag) and are not used.

## Places that supply the wanted cycle under another name
`GSTQuantaFluxClosure.lean:151` (`Start`, live disjunct) — supplies one nonzero *native Hodge* cycle
class, assumed; `:145` (`FinalPush`) — supplies `q (A (H.cycleClass p z)) ≠ 0`, assumed;
`GSTQuantaFluxEscape.lean:76-79` — assumes the live commutator.  None is proved for arbitrary `X`.

## Slice audit (S10: 3 modules, 1977 lines, depth 18–19)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| `MonolithBoundary.lean` | 86 | declares four Erdős-ternary boundary propositions (`erdos_even_conjecture_iff_tailF` `:40`, `erdos_ternary_2_universal_of_tailF` `:48`, `infinite_controller_ternary_two_chokehold` `:57`, `erdos_ternary_2_conjecture_odd` `:68`) as `def … : Prop`; one adapter `:75-79` taking the identity as hypothesis | no (no `HodgeBigradedBettiData`, `cycleClass`, `GSTHypothesis`) | none assumed as axiom; status is asserted in a docstring only; header says "UNCOMPILED here" (`:29-31`) |
| `waves/GSTWaveCohomology.lean` | 478 | combinatorial ℤ "wave complex" on 12 cells (`WaveCell`, coboundaries, `HodgeWave`, `every_graph_is_hodge_wave` `:360`) | no | terminology collision: "Hodge" = integrality of integer window sums (`:350`, `:353-360`), not a rational Hodge subspace or a cycle class |
| `GSTLefschetzCrown.lean` | 1413 | ℤ-lattice analogue of the Lefschetz package on `WaveCoef = WaveCell → ℤ`: cup operators, `lefschetzOp`, hard-Lefschetz sectors, Poincaré pairing, Künneth projectors, `hodgeLocus E p := happyLocus (cellOf E p)` `:1201`, `the_lefschetz_crown` `:1335` | no | terminology collision: "Hodge locus" is a digit/carry condition `:1205`; "Cattani–Deligne–Kaplan absorbed" `:1316` is `∃ S : Finset Nat, … E % 3^(p+1) ∈ S`; none of it touches `rationalHodgeSubspace`; no hidden hypothesis (all statements closed, `#print axioms` `:1388-1411`) |

Importers of S10 (e.g. `GSTLefschetzCrownV2`, `GSTWorldCrownBridge`, `GSTHodgeAssault`) inherit the
same vocabulary; nothing in S10 supplies a cycle class, a Hodge class or a fold for the target.

## Repair notes
None assigned.

## What remains
Surviving statement, with every quantifier: for every smooth projective `X` (= `V.X`) and `p`,
`pureAtoms : ∀ x : CodimensionPoint V.X p, H.cycleClass p (codimensionPointCycle V.X p x) ∈ rationalHodgeSubspace (H.hodgeBigrading p)`
is unproved in the repo; and for every `q : E →ₗ[ℚ] ℚ` with `q α ≠ 0` for some
`α ∈ rationalHodgeSubspace`, the supply `∃ c : codimensionCycles V.X p, q (H.cycleClass p c) ≠ 0`
(F1-equivalent to the chart Hodge statement) is assumed by `close_weight` and not produced.
`OPEN` on both; the pair-signal law itself is `REDUCED`.
