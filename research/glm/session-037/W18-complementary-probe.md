# W18 — an actual complementary probe for a primitive pivot `u` (GLM session 037)

## Assignment
Task C.18 (DOT §1, `2027-01-01-0953-ist.md` line 15): does "primitive `u` genuine" give a
complementary pairing probe, and what does it cost? Files: `GSTSWordFusion.lean:480-560`
(`word_or_native_trap`, `recover_on_X`), `GSTSOriginalWord.lean:19-22` (`licensed`).
Deliverables: `GLMProposed/GLMS37W18.lean` (abstract), slice audit S06.

## Answer in one sentence
On the abstract level the answer is yes and is now formalised: a definite pairing makes every
nonzero `u` its own probe (`B u u ≠ 0`), a nondegenerate pairing gives every nonzero `u` some
probe, and an invertible Gram matrix makes the pairing read injective on the span of the bank
for every `k`; but inside `word_or_native_trap` this buys nothing until the functional `B u`
is **licensed** on the pivot, which is a geometric input the repository does not have.
Labels: abstract content `ABSTRACT-LEAN-UNCHECKED` (`GLMS37W18.lean`, 16 theorems, never
compiled); the repo-level claim "genuine primitive pivot ⇒ complementary probe" `OPEN`, and
it is `HODGE-STRENGTH` (closing it refutes the trap disjunct, hence forces the cyclic
certificate, hence the chart Hodge statement by F2).

## Exact statements relied on (file:line, quoted)
* `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md:15` — "Trapped arbitrary u may
  have f_H(u)=0. If primitive u genuine, self pairing nonzero by honest primitive definiteness
  → actual probe." and "Without this, genuine algebraic pairing radical may exist; no claim
  complementary probe for arbitrary u." and "use true Gram dual basis to construct existing
  successor word or trap-free growth."
* `GSTSWordFusion.lean:480-488` — `word_or_native_trap` second disjunct:
  `∃ α q b, q α.val ≠ 0 ∧ H.cycleClass p b ∈ U ∧ H.cycleClass p b ≠ 0 ∧ q (H.cycleClass p b) = 0 ∧
  ∀ g y, licensed H p (g.smulRight y) → q (g.smulRight y (H.cycleClass p b)) = 0`.
  Its hypotheses are only `[FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]`, `a`, `ha`, `hz`:
  **no pairing and no primitivity is an input of the theorem.**
* `GSTSOriginalWord.lean:19-22` — `licensed H p A ↔ (∃ W : RealizedCorrespondenceWord V H p,
  (realizedWordPair W).cohomologyOperator = A) ∧ ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
  A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)`.
* `GSTSWordFusion.lean:221-226` — `recover_on_X` builds a certificate from licensed letters
  `(f i).smulRight (v i)` whenever the live table determinant stays nonzero.

## Result
Notation: `E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace
(H.hodgeBigrading p)`, `u := H.cycleClass p b` (the trapped pivot; it is a genuine native class
by `:526-530`). Since `(g.smulRight y) u = g u • y`, the trap says: for every licensed pair
`(g, y)`, `g u = 0` or `q y = 0`. A **complementary probe** is a licensed pair with `g u ≠ 0`
and `q y ≠ 0`; it refutes the second disjunct outright.

**Abstract content (all in `GLMS37W18.lean`, `B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ` curried, no symmetry).**
* (a) `PairingDefinite B := ∀ v ≠ 0, B v v ≠ 0`; `probe_of_definite : PairingDefinite B → u ≠ 0 →
  B u u ≠ 0`. Over ℚ positivity is statable: `PairingPositive B := ∀ v ≠ 0, 0 < B v v`,
  `probe_of_positive : 0 < B u u`, `PairingPositive.definite`. (The Hodge–Riemann sign `(-1)^m`
  is absorbed by replacing the raw form `Q_m` with `(-1)^m • Q_m` on primitive `P^{2m}`.)
* (b) `PairingNondegenerate B := ∀ v, (∀ w, B v w = 0) → v = 0`;
  `probe_of_nondegenerate : u ≠ 0 → ∃ w, B u w ≠ 0`;
  `nondegenerate_iff_forall_probe : PairingNondegenerate B ↔ ∀ u ≠ 0, ∃ w, B u w ≠ 0`.
* (c) `gram B v := Matrix.of fun i j => B (v i) (v j)`; `gram_probe` (**arbitrary `k**, no
  independence hypothesis): `(gram B v).det ≠ 0 → u ∈ span ℚ (range v) → (∀ i, B u (v i) = 0) →
  u = 0`, i.e. `L x = fun i => B x (v i)` is injective on the span. Proof: `u = ∑ c j • v j`
  (`Submodule.mem_span_range_iff_exists_fun ℚ`), `B u (v i) = (c ᵥ* gram) i`
  (`pair_eq_vecMul_gram`), `gramᵀ *ᵥ c = c ᵥ* gram = 0` (`Matrix.mulVec_transpose`),
  `det gramᵀ = det gram ≠ 0` (`Matrix.det_transpose`, `Matrix.isUnit_iff_isUnit_det`,
  `isUnit_iff_ne_zero`), `gramᵀ.mulVec` injective (`Matrix.mulVec_injective_iff_isUnit`) ⇒ `c = 0`
  (`coeff_eq_zero_of_orthogonal`). Corollaries: `linearIndependent_of_gram` (invertible Gram
  already forces `LinearIndependent ℚ v`) and `exists_basis_probe`: every nonzero `u` in the
  span has `∃ i, B u (v i) ≠ 0` (Gram-dual basis, existence form). The task's suggested name
  `Matrix.mulVecLLing` does not exist; the pinned lemma is `Matrix.mulVec_injective_iff_isUnit`
  (`Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean`, verified at tag v4.33.0-rc2 in
  `leanprover-community/mathlib4`; note `leanprover/mathlib4` is a 404). `linearIndependent_iff'`
  is the Finset version in this tag; `Fintype.linearIndependent_iff` is the one used.
* (d) `probe_is_detector : PairingDefinite B → u ≠ 0 → (B u) u ≠ 0` — the curried section
  `B u : F →ₗ[ℚ] ℚ` is a linear functional reading `u`; `probe_is_detector_on` (same through
  any submodule `U`, via `(B u).comp U.subtype`); `detector_of_nondegenerate` (under (b) alone
  the reading functional is the transposed section `x ↦ B x w`);
  `pairing_probe_reads_genuine_cycle`: for a linear read `T : G →ₗ[ℚ] F` (cycle class) with
  `T Z ≠ 0`, the functional `B (T Z)` reads `T Z` — the acceptance shape `q (T Z) ≠ 0`.
* Gap witness: `degenerate_zero_form` (for `B = 0` on `ℚ`, `u = 1 ≠ 0` has no probe at all) and
  `zero_form_not_nondegenerate`.

**What "primitive `u` genuine" buys.** Take `g := B u` and `y := α`. Then `g u = B u u ≠ 0` by
(a) and `q y = q α ≠ 0`, so `q (g.smulRight α (u)) = B u u • q α ≠ 0`: the trap disjunct is
impossible and `word_or_native_trap` returns `C.IsKrylovCyclic`. The Hodge-preservation half of
the license is automatic (`(g.smulRight α) y' = g y' • α ∈ U`). For a bank: by
`exists_basis_probe` the functional `g := fun x => B x (v i)` (some `i`) reads every nonzero `u`
in the span of the bank, so the same refutation runs with that `g`.

**What it costs (none of this is in the repository).**
1. `B` must be the genuine cup-product pairing on the genuine `E`; `word_or_native_trap` has no
   pairing input, and `E` comes from an analytification datum whose Hodge data is
   `classical-unimplemented` (BRIEF §2, G0-B/G0-C).
2. The trapped `u` is an arbitrary nonzero native class in the orbit span (`:524-530`); that it is
   primitive — or DOT's lower-grade receipt `u = ∑ H^j u_j` with all `u_j` actual — is an extra
   hypothesis. Without it `B u u` may be `0`.
3. Definiteness is the Hodge–Riemann bilinear relation (`(-1)^m Q_m(u,u) > 0` on nonzero
   primitive classes of type `(m,m)`): classical, absent from Mathlib and from the repo (F5).
4. The functional must be **licensed**: `(B u).smulRight α` must be the cohomology operator of a
   realized correspondence word. DOT obtains this from a separate "strict compiler" (`θ ⊗ v`),
   which is not a Lean object here. This is the same missing item as F6.

**DOT's caveat, and the gap.** "Without this, genuine algebraic pairing radical may exist; no
claim complementary probe for arbitrary u." (`:15`). This is exactly the dichotomy
`nondegenerate_iff_forall_probe`: a nondegenerate `B` gives every nonzero `u` a probe
(`probe_of_nondegenerate`), while a degenerate `B` has a nonzero `u` in its radical with no
pairing probe whatsoever (`degenerate_zero_form`) — the radical case is worker W20's. For a
smooth projective `X` the full Poincaré pairing is nondegenerate, so a radical can only arise
for the pairing restricted to a subspace (e.g. the span of actual classes, which may contain
isotropic vectors) or on an abstract stand-in module.

## Lean file
`GLMProposed/GLMS37W18.lean` (≤ 190 lines, `import Mathlib` only, header
`GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W18)`). Theorems (16, each with
`#print axioms`): `probe_of_definite`, `probe_of_positive`, `PairingPositive.definite`,
`probe_of_nondegenerate`, `nondegenerate_iff_forall_probe`, `pair_eq_vecMul_gram`,
`coeff_eq_zero_of_orthogonal`, `gram_probe`, `linearIndependent_of_gram`, `exists_basis_probe`,
`probe_is_detector`, `probe_is_detector_on`, `detector_of_nondegenerate`,
`pairing_probe_reads_genuine_cycle`, `degenerate_zero_form`, `zero_form_not_nondegenerate`.
Label: `ABSTRACT-LEAN-UNCHECKED`. Every Mathlib identifier occurs in a repo `.lean` file
(compiled on CI) or was read in the pinned source: `Submodule.mem_span_range_iff_exists_fun`
(`GSTKrylovCapacityBettiBounds.lean:153`), `LinearMap.applyₗ` (`GSTSPulseGlobalMax.lean:173`),
`neg_*`/`map_sub`/`Finset.sum_apply`/`smul_eq_mul`/`Submodule.sub_mem`/`sub_eq_zero`/`one_ne_zero`
(repo), `Matrix.mulVec_injective_iff_isUnit`, `Matrix.mulVec_transpose`, `Matrix.mulVec_zero`,
`Matrix.isUnit_iff_isUnit_det`, `Matrix.det_transpose`, `Fintype.linearIndependent_iff` (pinned).
Unverified-by-compilation risk points: the two `show` defeq steps in `pair_eq_vecMul_gram` and
`probe_is_detector_on`/`detector_of_nondegenerate`, and `subst` + `rfl` in
`linearIndependent_of_gram`.

## Places that supply the wanted cycle under another name
`GSTSWordFusion.lean:526-530` — `native : P ≤ range (H.cycleClass p)` supplies the genuine cycle
`b` with class `u`, but `b` is the trapped pivot itself (`q u = 0`); it is not a cycle visible to
the missing detector. No other source found in the read range.

## Slice audit (S06: 7 modules, 1791 lines, depth 6–7)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTFourPowerAffinePeelClassifier | 178 | exact ternary-phase classifier of the four-power affine orbit tail (`peel0/1/2`, `peelPhase`) | no (0 target identifiers) | pure `Nat` identities; `maxHeartbeats 20000000`; no sorry/native_decide/axiom |
| GSTGraphV2InfiniteControl | 310 | `InfiniteCell`, the infinite Graph V2 (`graph E`), lattice/carry laws, prefix-slice seeded-carry socket | no (imported by 12 modules, all Graph-V2/U2D/Four-Power/waves) | combinatorial model only; `maxHeartbeats 10000000` |
| GSTFourPowerAffineTwoTritClassifier | 149 | two-trit classifier; structural killing of `K mod 9 ∈ {5,6}` | no | same arithmetic layer |
| GSTGraphV2Ontological | 433 | `ontDensity`: "spectral gap" (≥ 42 iff Happy), threshold-42 classifier, base-7/base-3 telescopes | no — despite importers named `GSTClassicalHodgeOntological*`, `HodgeDeRhamBridge`, `GSTCoherentCosmology`, `HCProof` | "spectrum" is an integer gap of an `Int` density, not Hodge-theoretic |
| GSTGraphV2PerfectPowerAncestry | 112 | invariance of observables/Happy under the perfect-power origin shift and re-basing | no | same layer |
| GSTGraphV2UnifiedPowerRectangle | 285 | base-4 carry words, `unifiedState` extracting a `PhysicalState`, "Unified Equation III", Old-Sol flux bridge | no | "physical" quantities are combinatorial |
| GSTU2DCanonicalPhaseDensity | 324 | `phaseDensity` (Happy ⇔ positive ⇔ `= 2`), exact column/rectangle identities | no | same layer |

All seven are `Nat`/`Int`-level identities in the Four-Power / Graph V2 / U2D arithmetic layer.
None mentions `GSTHypothesis`, `Krylov`, `cycleClass`, `HodgeBigradedBettiData` or
`codimensionCycles`; none contains `sorry`, `native_decide` or `axiom`. They sit in the active
cone only as import ancestors.

## Repair notes
None assigned.

## What remains
Surviving repo-level statement (every quantifier), not proved:
for every chart `(V, H, p)`, every `a` with `H.cycleClass p a ∈ U`, `H.cycleClass p a ≠ 0`, the
certificate `C` built in `word_or_native_trap` satisfies `C.IsKrylovCyclic`, **assuming** there
are a genuine pairing `B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ` and a class `u` with `H.cycleClass p b = u` for
some native `b ∈ codimensionCycles V.X p`, such that (i) `B u u ≠ 0` and (ii) `licensed H p
(B u).smulRight α` for the separating functional `q` and the missing class `α` of the trap.
Item (ii) is the "real q-visible component bank on arbitrary original X" (F6); it is not
supplied by any module, so no complementary probe exists in the repository today.
