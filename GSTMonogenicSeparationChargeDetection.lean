/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# W6-F — THE MONOGENIC SEPARATION + THE CHARGE DETECTION WITH NONVANISHING
# (LAST AUDIT TASK 3, PART 2 — SECOND RE-FIRE)

**Strike W6-F of the GST Hodge campaign.**  This is the second re-fire of the
charge-detection lane.  The first re-fire's drop was HELD at the W6-A
integration pass — its `.NOTES.md` was absent, so the readiness law barred
landing.  This re-fire delivers BOTH artifacts and upgrades the mathematics:

* **BUILD ON W5-B, NOT AROUND IT.**  Wave-5 corrections strike W5-B (commit
  `2410637`, `GSTCorpusCorrections.lean`) landed the corrected reference shape
  `GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing` — the
  nonvanishing conjunct `delta ≠ 0` IN THE STATEMENT.  This module IMPORTS it,
  states the detection law in its form (the nonvanishing conjunct as a
  hypothesis in the statement, AUDIT-W4I Wall 1), and then DISCHARGES the seam
  W5-B's header registered: the corrected shape, AS PLACED on the read space,
  is not merely open — it is REFUTED (§3 below), by the corpus's own
  constructed surjectivity `GSTArbitraryWorldExactness.red_surjective`.  The
  nonvanishing charge is thereby a FIBER phenomenon, and the detection law is
  stated exactly there.

* **THE MONOGENIC SEPARATION** (§1): at finrank-`1` charts every nilpotent
  operator is zero — the nilpotent-eigenvalue argument, executed through the
  corpus's own green generator engine.  The construction branch: monogenic
  charts take the free monogenic stratum; higher-rank charts take the defect
  route.

* **THE DETECTION LAW** (§2): the charge detects the actual defect —
  `δ ≠ 0 → charge(δ) ≠ 0` in the corrected condition's form — CONDITIONAL ON
  THE NON-TENSION BRANCH of `antisymmetry_vs_invariance_tension`
  (`GSTCancellerAntisymmetry.lean:49-61`), and on the NOT-carried side of the
  carry law `hcarry` (`nilpotent_carry_forces_vanishing`,
  `GSTCarryLawFiniteWorld.lean:106-111`).

AUDIT-W4I §2.1's three walls, honored:
(a) the defect is the producer's own — the successor fold under the cardinal
wave system (`CardinalWaveDefect`, `successorFold`, `liveCutoff`), never a bare
nilpotent matrix; (b) nilpotence is EXTRACTED through
`defect_nilpotent_of_bounded_index` — the wave machinery is consumed, never
decorated; (c) the nonvanishing conjunct is IN THE STATEMENT, the charge sits
on the not-(antisymmetric ∧ invariant) branch, and the carry law is REFUTED for
the detecting charge, never assumed.

## §0 THE W5-F FRONT — the constructed defect as a NAMED HYPOTHESIS

`ConstructedDefectFront B` freezes the interface contract of the sibling strike
W5-F (`GSTExoticDefectOperator`, not landed at this drop): a `CardinalWaveDefect
B` with BOUNDED wave index and NONZERO defect.  Nilpotence is not a field — it
is EXTRACTED through the producer's termination law, so a bare nilpotent matrix
cannot pose as the front.  The front is INSTANTIATED at `Fin 2 → ℚ`
(`constructedDefectFront_finTwo`) — the producer's own successor fold with its
cutoff measure — so the contract is satisfiable, at a higher-rank chart,
exactly where §1 forces it to live.

## §1 THE MONOGENIC SEPARATION (round-5 directive, task 3)

`nilpotent_eq_zero_of_finrank_le_one`: at a chart whose rational finrank is at
most `1`, every nilpotent operator is zero.  The route is the
nilpotent-eigenvalue argument in the corpus's own generator engine:

* the SUBSINGLETON chart: every endomorphism is zero, nilpotent or not
  (`Subsingleton.elim`, the corpus idiom of `GSTOwnerExoticGluing.lean:274-276`);
* the MONOGENIC chart (finrank `1`): a nonzero state `v` generates
  (`finrank_eq_one_iff_of_nonzero'`, orientation `∃ c, c • v = w`, corpus-green
  at `GSTG0DebtPn.lean:184`), so the eigenvalue equation `E v = c₀ • v`
  propagates to every state (`E = c₀ • id`), the iterates compute
  `(E ^ k) v = c₀ ^ k • v`, nilpotence forces `c₀ ^ n • v = 0`, hence
  `c₀ ^ n = 0` (`smul_eq_zero (R := ℚ)`, corpus-green at
  `GSTQuadricHodgeData.lean:294`), hence `c₀ = 0` (`pow_eq_zero_of_rat`, an
  induction through `mul_eq_zero`, corpus-green at `GSTOwnerExoticJetTrace.lean:49`).

THE PIN CHECK the task ordered (`LinearMap.nilpotent`, eigenvalue lemmas): the
separation needs NO eigenvalue-existence lemma — over ℚ (not algebraically
closed) an eigenvalue-existence route would be the WRONG weapon; the green
generator engine supplies the eigenvalue equation directly, with no
characteristic polynomial and no `Module.End.HasEigenvalue` consumed.  The
nilpotence predicate is Mathlib's `IsNilpotent` at `Module.End ℚ B` — the
corpus's own (destructuring receipt `GSTCarryLawFiniteWorld.lean:108`,
construction receipt `⟨1, pow_one 0⟩` at `GSTResidualProducerComposition.lean:297`).

Consequences, all unconditional:

* `cardinalWaveDefect_eq_zero_of_finrank_le_one` — a bounded cardinal-wave
  defect at a monogenic chart is zero (the wave producer certified against the
  directive: a nonzero nilpotent is NEVER assumed on one-dimensional charts —
  it is REFUTED there);
* `constructedDefectFront_forces_higher_rank` — the front REFUTES finrank ≤ 1:
  `2 ≤ Module.finrank ℚ B`; the actual defect is a higher-rank phenomenon,
  FORCED;
* `monogenic_free_stratum` — at a monogenic chart the telescope's corrected
  read is the IDENTITY (surjective through the owner's nilpotent telescope),
  and its charge-vanishing is EXACTLY the vanishing of the charge: the free
  monogenic stratum tolerates only the zero charge;
* `construction_branch` — the dichotomy: monogenic charts (finrank ≤ 1) take
  the free monogenic stratum and REFUTE the front; higher-rank charts
  (finrank ≥ 2) take the defect route (§2's detection law on the front);
* `constructedDefectFront_finTwo` — the higher-rank branch is INHABITED: the
  front fires verbatim at `Fin 2 → ℚ`.

## §2 THE CHARGE-DETECTION LAW WITH NONVANISHING, ON THE NON-TENSION BRANCH

The detection law is stated at the FIBER charge `delta : B →+ T` (the read
space `→₀ ZMod ell` is torsion, and §3 kills its nonvanishing-charge program
outright).  The nonvanishing conjunct is IN THE STATEMENT (Wall 1), and the
law is CONDITIONAL ON THE NON-TENSION BRANCH (Wall 2) — the branch on which
every nonvanishing charge lives:

* `detection_iff_carry_failure` — Wall 3 stated: detection is EXACTLY the
  failure of the carry law — `(∃ b, delta (δ b - b) ≠ 0) ↔ ¬ (∀ b, delta (δ b)
  = delta b)`, by the corpus's own `carry_iff_charge_preserve`;
* `nilpotent_detection_iff_charge_nonzero` — THE LAW: for a nilpotent defect,
  the charged displacement sector is nontrivial IF AND ONLY IF the charge is
  nonzero.  The ← direction is the contrapositive of
  `nilpotent_carry_forces_vanishing`: the only charge the telescope's source
  classes can universally kill is the zero charge;
* `detecting_charge_not_carried` — hcarry, respected: a nonvanishing charge is
  NOT carried by any nilpotent defect (the contrapositive of the precise
  reduction — the law never assumes `hcarry`, it REFUTES it);
* `zero_charge_in_tension_branch` + `charge_ne_zero_of_not_tension` — the zero
  charge is always both antisymmetric and invariant, so the NON-TENSION BRANCH
  alone forces `delta ≠ 0`: the nonvanishing conjunct is EXTRACTED from the
  branch, not assumed;
* `detection_of_non_tension_branch` — THE LAW, CONDITIONAL ON THE NON-TENSION
  BRANCH: `¬ (ChargeAntisymmetry σ delta ∧ ∀ x, delta (σ x) = delta x)` plus
  nilpotence of `δ` yields detection AND carry-failure.  This is the demanded
  conditioning: the charge sits on the not-(antisymmetric ∧ invariant) side of
  `antisymmetry_vs_invariance_tension`, exactly;
* `charge_ne_zero_iff_not_tension` — the reconciliation receipt: at a
  2-torsion-free charge group the corrected condition's nonvanishing conjunct
  and the non-tension branch are EQUIVALENT (the tension theorem forward, the
  zero-charge receipt backward);
* `detecting_charge_not_antisymmetric_and_invariant` — Wall 2 stated in the
  audit's own shape (universe `Type`, the tension theorem's own);
* `charge_detects_constructed_defect_of_ne` + `_of_non_tension` — THE PACKAGE:
  the W5-F front (nonzero nilpotent δ, wave-constructed) plus a nonvanishing
  charge — or equivalently the non-tension branch — yields detection,
  carry-failure, and finrank ≥ 2 in one conjunction.  This is the armed
  `δ ≠ 0 → charge(δ) ≠ 0`: the front supplies `δ ≠ 0`, the corrected
  condition's form supplies `delta ≠ 0`, and the charge is applied to the
  defect's displacement `δ b - b`.

## §3 THE CORRECTED CONDITION, CONSUMED — AND ITS READ-SPACE PLACEMENT REFUTED

W5-B's corrected reference shape
(`GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing`) places the
nonvanishing charge on the READ SPACE `(CodimensionPoint V.X p →₀ ZMod ell)`
with the unchargedness conjunct `∀ a, delta (red V p ell a) = 0`.  This module
records the theorem W5-B's header left open ("whether the corrected condition
holds at ANY world is the open Bockstein frontier — NOTHING is claimed here"):

* `readSpace_charge_zero_forced` — the engine: ANY charge on the read space
  killing the range of the arbitrary-world read is identically zero, at every
  world, weight and modulus — because the read is SURJECTIVE there
  (`GSTArbitraryWorldExactness.red_surjective`, constructed in wave A);
* `positiveWeightChargeConditionNonvanishing_refuted` — THE FINDING: the
  corrected reference shape is UNSATISFIABLE at every world, weight and
  modulus.  The nonvanishing conjunct and the unchargedness conjunct are
  jointly inconsistent ON THE READ SPACE.  The Bockstein frontier, in exactly
  W5-B's shape, is closed — negatively;
* `readSpace_charge_program_closed` — the two-directional close, consuming
  W5-B's own vacuity stamp: the OLD condition is zero-satisfiable everywhere
  (`positiveWeightChargeCondition_zero_satisfiable`), the CORRECTED condition
  is unsatisfiable everywhere — the read-space charge program is dead in both
  directions, and the nonvanishing charge lives at the FIBER (§2), which is
  exactly where the detection law was placed.

This is the seam reconciliation W5-B's header registered ("any landing-shape
difference against this reference is a documented seam to reconcile at
landing"): the difference is documented, computed, and resolved — the
nonvanishing conjunct survives as the detection law's hypothesis; the
read-space placement does not survive the corpus's own surjectivity.

## Mathlib (v4.33.0-rc2) facts used, each with a kernel-green corpus receipt

- `Module.finrank_zero_iff` (`.mp` at `GSTOwnerExoticGluing.lean:274`) — the
  Subsingleton extraction at finrank `0`; the `.mpr` direction is NOT used
  (the non-subsingleton branch supplies the nonzero vector directly).
- `finrank_eq_one_iff_of_nonzero'` (`GSTG0DebtPn.lean:184`; orientation
  `∃ c, c • v = w` per the CI scar at `:186-188`).
- `Subsingleton.elim` after a local `have` (`GSTOwnerExoticGluing.lean:274-276`
  — the exact idiom, kernel-green).
- `smul_eq_zero (R := ℚ)` (`GSTQuadricHodgeData.lean:294`,
  `GSTPositiveDimensionalLiveWeightLaw.lean:188`).
- `mul_eq_zero.mp` (`GSTOwnerExoticJetTrace.lean:49`, a ℚ-matrix context).
- `LinearMap.map_smul` (`GSTResidualProducerLaws.lean:178`); the bare
  `map_smul` is also green (`GSTOwnerExoticGluing.lean:173`).
- `smul_smul` (`GSTResidualProducerLaws.lean:181`).
- `Module.End.mul_apply`, `pow_succ` (`GSTCardinalDefectTermination.lean:82`);
  `pow_one` at `IsNilpotent 0` (`GSTResidualProducerComposition.lean:297`).
- `map_zero` (`GSTCardinalDefectTermination.lean:84`); `LinearMap.zero_apply`,
  `LinearMap.sub_apply`, `LinearMap.id_apply`, `AddMonoidHom.zero_apply`,
  `AddMonoidHom.ext` (`GSTCarryLawFiniteWorld.lean:48,88,109-111`);
  `LinearMap.ext` (`GSTCardinalDefectTermination.lean:102`).
- `Finset.sup_le_iff`, `Finset.le_sup`, `Finset.mem_filter`
  (`GSTCardinalDefectTermination.lean:130,132,138` — the producer's own
  cutoff computation, re-fired at `Fin 2`).

No named open input is consumed beyond the W5-F front, which this module NAMES
as a definition (§0) and instantiates (§1).

## HONESTY LEDGER

* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* Every receipt consumed is a LANDED corpus theorem, cited at its file:line.
* The §3 refutation is a theorem ABOUT W5-B's definition — W5-B's module is
  untouched; its reference shape is consumed, not edited.
* Expected axiom set of every `#print axioms` receipt below:
  `[propext, Classical.choice, Quot.sound]`.
* IMPORT-CONE NOTE: this is the FIRST module to import `GSTCorpusCorrections`;
  that module's own header records that its import chain
  (`GSTModelWorldClosure` → `GSTPerChartCertificate` →
  `GSTFiniteLineShiftSupply`) was repaired for name resolution but is
  never-kernel-verified.  If CI strikes the chain, the §3 statements re-land
  verbatim against `GSTArbitraryWorldExactness` + a restated corrected shape —
  `readSpace_charge_zero_forced` needs only the wave-A module.

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* (P1) `show (LinearMap.id - (0 : Module.End ℚ B)) = LinearMap.id` +
  `exact sub_zero` (the satellite read at the zero defect).  Fallback:
  `simp [GSTExoticSpaceConstruction.satelliteRead]`.
* (P2) `rw [LinearMap.map_smul]` in the eigenvalue propagation.  Fallback: the
  bare `map_smul` (green at `GSTOwnerExoticGluing.lean:173`).
* (P3) `simp only [GSTCardinalDefectTermination.successorFold, LinearMap.coe_mk,
  AddHom.coe_mk]` (cross-file def unfolding in `successorFold_two_ne_zero`).
  Fallback: precede with `unfold GSTCardinalDefectTermination.successorFold`.
* (P4) `show GSTCardinalDefectTermination.liveCutoff x ≤ 2` (projection of the
  module's own structure def `finTwoWaveDefect` — a `def`, always
  delta-reducible; the never-landed first re-fire's `show` at the THEOREM
  `successorFold_cardinalWaveDefect` is deliberately avoided for exactly this
  reason — the front carries its own def, whose projections reduce).
* (P5) The universe-polymorphic consumption of
  `PositiveWeightChargeConditionNonvanishing` (its `∃ T : Type u`): the
  refutation is stated at the definition's own implicit universe and
  generalizes.
-/

import Mathlib
import GSTArbitraryWorldExactness
import GSTArbitraryChargeLayer
import GSTCancellerAntisymmetry
import GSTCarryLawFiniteWorld
import GSTExoticSpaceConstruction
import GSTCardinalDefectTermination
import GSTCorpusCorrections

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

universe u

noncomputable section

open scoped Classical
open GSTProjectiveOverC
open GSTNativeCodimensionCyclePresentation

namespace GSTMonogenicSeparationChargeDetection

/-! ## §0 THE W5-F FRONT — the constructed defect as a named hypothesis -/

/-- **W5-F's FRONT — THE CONSTRUCTED DEFECT, AS A NAMED HYPOTHESIS.** The
interface contract of the sibling strike `GSTExoticDefectOperator`: a
cardinal-wave defect system on the chart fiber `B` whose wave index is BOUNDED
and whose defect operator is NONZERO.  Nilpotence is deliberately NOT a field —
it is extracted through the producer's termination law
`defect_nilpotent_of_bounded_index`, so the front cannot be satisfied by a bare
nilpotent matrix wearing the campaign's clothes: the wave system
(`CardinalWaveDefect`) is load-bearing. -/
def ConstructedDefectFront (B : Type*) [AddCommGroup B] [Module ℚ B] : Prop :=
  ∃ D : GSTCardinalDefectTermination.CardinalWaveDefect B,
    (∃ N : ℕ, ∀ x : B, D.waveIndex x ≤ N) ∧ D.defect ≠ 0

/-- The front unpacks: a nilpotent, nonzero defect — nilpotence through the
cardinal-wave producer (`defect_nilpotent_of_bounded_index`), nonvanishing by
the front's own field. -/
theorem constructedDefectFront_defect {B : Type*} [AddCommGroup B] [Module ℚ B]
    (hfront : ConstructedDefectFront B) :
    ∃ δ : Module.End ℚ B, IsNilpotent δ ∧ δ ≠ 0 := by
  obtain ⟨D, hbound, hne⟩ := hfront
  exact ⟨D.defect, GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index D hbound, hne⟩

/-! ## §1 THE MONOGENIC SEPARATION -/

/-- **THE SCALAR STEP.** A rational whose `k`-th power vanishes is zero:
induction — the empty power is `1 ≠ 0`, and a successor power factors through
`mul_eq_zero`. -/
theorem pow_eq_zero_of_rat {c : ℚ} : ∀ k : ℕ, c ^ k = 0 → c = 0 := by
  intro k
  induction k with
  | zero =>
      intro h
      rw [pow_zero c] at h
      exact absurd h one_ne_zero
  | succ k ih =>
      intro h
      rw [pow_succ c] at h
      rcases mul_eq_zero.mp h with h2 | h2
      · exact ih h2
      · exact h2

/-- **THE MONOGENIC SEPARATION.** At a chart whose rational finrank is at most
`1`, every nilpotent operator is zero — the nilpotent-eigenvalue argument in
the corpus's own generator engine.  At the subsingleton chart every
endomorphism is zero outright; at the monogenic chart a nonzero state `v`
generates every state as a rational multiple (`finrank_eq_one_iff_of_nonzero'`),
the eigenvalue equation `E v = c₀ • v` propagates to every state, the iterates
compute `(E ^ k) v = c₀ ^ k • v` on the generator, and nilpotence forces
`c₀ ^ n • v = 0`, hence `c₀ ^ n = 0` (`smul_eq_zero` at `v ≠ 0`), hence
`c₀ = 0` (`pow_eq_zero_of_rat`).  Round-5 directive, task 3: a nonzero
nilpotent operator is never assumed on one-dimensional charts — it is REFUTED
there. -/
theorem nilpotent_eq_zero_of_finrank_le_one {B : Type*} [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] (E : Module.End ℚ B) (hn : IsNilpotent E)
    (hrank : Module.finrank ℚ B ≤ 1) : E = 0 := by
  by_cases hsub : Subsingleton B
  · -- the subsingleton chart: every endomorphism is zero, nilpotent or not
    have hsubI : Subsingleton B := hsub
    refine LinearMap.ext fun x => ?_
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · -- the monogenic chart: finrank = 1 (finrank 0 is refuted by hsub)
    have hfr1 : Module.finrank ℚ B = 1 := by
      have hne0 : Module.finrank ℚ B ≠ 0 :=
        fun h0 => hsub (Module.finrank_zero_iff.mp h0)
      omega
    have hvex : ∃ v : B, v ≠ 0 := by
      by_contra hcon
      have hall : ∀ v : B, v = 0 := by
        intro v
        by_contra hv'
        exact hcon ⟨v, hv'⟩
      exact hsub ⟨fun a b => by rw [hall a, hall b]⟩
    obtain ⟨v, hv⟩ := hvex
    -- the generator engine: every state is a rational multiple of v
    have hgen : ∀ w : B, ∃ c : ℚ, c • v = w :=
      (finrank_eq_one_iff_of_nonzero' v hv).mp hfr1
    -- the eigenvalue of the generator
    obtain ⟨c₀, hc₀⟩ := hgen (E v)
    -- every state is an eigenvector: E = c₀ • id
    have hE : ∀ w : B, E w = c₀ • w := by
      intro w
      obtain ⟨c, hc⟩ := hgen w
      calc E w = E (c • v) := by rw [← hc]
        _ = c • E v := by rw [LinearMap.map_smul]
        _ = c • (c₀ • v) := by rw [hc₀]
        _ = (c * c₀) • v := by rw [smul_smul]
        _ = (c₀ * c) • v := by rw [mul_comm c c₀]
        _ = c₀ • (c • v) := by rw [smul_smul]
        _ = c₀ • w := by rw [hc]
    -- the iterates on the generator
    have hiter : ∀ k : ℕ, (E ^ (k + 1)) v = (c₀ ^ (k + 1)) • v := by
      intro k
      induction k with
      | zero =>
          simp only [Nat.zero_add, pow_one]
          exact hc₀.symm
      | succ k ih =>
          calc (E ^ (k + 1 + 1)) v
              = (E ^ (k + 1)) (E v) := by rw [pow_succ E (k + 1), Module.End.mul_apply]
            _ = (E ^ (k + 1)) (c₀ • v) := by rw [hc₀]
            _ = c₀ • (E ^ (k + 1)) v := by rw [LinearMap.map_smul]
            _ = c₀ • (c₀ ^ (k + 1) • v) := by rw [ih]
            _ = (c₀ * c₀ ^ (k + 1)) • v := by rw [smul_smul]
            _ = (c₀ ^ (k + 1) * c₀) • v := by rw [mul_comm c₀ (c₀ ^ (k + 1))]
            _ = c₀ ^ (k + 1 + 1) • v := by rw [pow_succ c₀ (k + 1)]
    -- nilpotence forces the scalar to vanish
    obtain ⟨n, hnp⟩ := hn
    by_cases hn0 : n = 0
    · -- the degenerate index: E ^ 0 = 1 = 0 forces E = 0 outright
      subst hn0
      have hone : (1 : Module.End ℚ B) = 0 := by rw [← pow_zero E]; exact hnp
      calc E = E * (1 : Module.End ℚ B) := by rw [mul_one]
        _ = E * 0 := by rw [hone]
        _ = 0 := by rw [mul_zero]
    · have hiterN : (E ^ n) v = (c₀ ^ n) • v := by
        have h := hiter (n - 1)
        have hsu : n - 1 + 1 = n := by omega
        rw [hsu] at h
        exact h
      have h1 : (E ^ n) v = 0 := by rw [hnp, LinearMap.zero_apply]
      have hnil : (c₀ ^ n) • v = 0 := by rw [hiterN] at h1; exact h1
      rcases (smul_eq_zero (R := ℚ)).mp hnil with hscalar | hvz
      · have hc0 : c₀ = 0 := pow_eq_zero_of_rat n hscalar
        have hE0 : ∀ w : B, E w = 0 := by
          intro w
          rw [hE w, hc0]
          exact (smul_eq_zero (R := ℚ)).mpr (Or.inl (rfl : (0 : ℚ) = 0))
        refine LinearMap.ext fun w => ?_
        rw [hE0 w, LinearMap.zero_apply]
      · exact absurd hvz hv

/-- The finrank-`1` reading of the separation, verbatim. -/
theorem nilpotent_eq_zero_of_finrank_eq_one {B : Type*} [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] (E : Module.End ℚ B) (hn : IsNilpotent E)
    (hrank : Module.finrank ℚ B = 1) : E = 0 :=
  nilpotent_eq_zero_of_finrank_le_one E hn (by omega)

/-- **THE WAVE DEFECT AT A MONOGENIC CHART IS ZERO.** A cardinal-wave defect
with bounded wave index at a chart of finrank at most `1` has zero defect: the
producer's nilpotence law (`defect_nilpotent_of_bounded_index`) feeds the
separation.  The wave machinery is consumed, not cited. -/
theorem cardinalWaveDefect_eq_zero_of_finrank_le_one {B : Type*} [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B]
    (D : GSTCardinalDefectTermination.CardinalWaveDefect B)
    (hbound : ∃ N, ∀ x, D.waveIndex x ≤ N) (hrank : Module.finrank ℚ B ≤ 1) :
    D.defect = 0 :=
  nilpotent_eq_zero_of_finrank_le_one D.defect
    (GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index D hbound) hrank

/-- **THE ACTUAL DEFECT IS A HIGHER-RANK PHENOMENON.** The W5-F front — a
nonzero nilpotent defect — forces finrank at least `2`: the separation refutes
finrank ≤ 1 outright. -/
theorem constructedDefectFront_forces_higher_rank {B : Type*} [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B] (hfront : ConstructedDefectFront B) :
    2 ≤ Module.finrank ℚ B := by
  by_contra hcon
  have hle : Module.finrank ℚ B ≤ 1 := by omega
  obtain ⟨D, hbound, hne⟩ := hfront
  exact hne (nilpotent_eq_zero_of_finrank_le_one D.defect
    (GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index D hbound) hle)

/-- **THE FREE MONOGENIC STRATUM.** At a chart of finrank at most `1`, every
nilpotent defect is zero, so the telescope's corrected read degenerates to the
IDENTITY — the free stratum, surjective through the owner's nilpotent telescope
with no correction at all — and its charge-vanishing is EXACTLY the vanishing
of the charge: the free monogenic stratum tolerates only the zero charge. -/
theorem monogenic_free_stratum {B : Type*} [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] {T : Type*} [AddCommGroup T]
    (E : Module.End ℚ B) (hn : IsNilpotent E) (hrank : Module.finrank ℚ B ≤ 1)
    (delta : B →+ T) :
    E = 0 ∧
      GSTExoticSpaceConstruction.satelliteRead E = LinearMap.id ∧
      Function.Surjective (GSTExoticSpaceConstruction.satelliteRead E) ∧
      ((∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead E b) = 0) ↔ delta = 0) := by
  have hE : E = 0 := nilpotent_eq_zero_of_finrank_le_one E hn hrank
  have hrid : GSTExoticSpaceConstruction.satelliteRead (0 : Module.End ℚ B)
      = LinearMap.id := by
    show (LinearMap.id - (0 : Module.End ℚ B)) = LinearMap.id
    exact sub_zero _
  refine ⟨hE, ?_, ?_, ?_⟩
  · rw [hE]; exact hrid
  · rw [hE]
    exact GSTExoticSpaceConstruction.satellite_sources (0 : Module.End ℚ B) ⟨1, pow_one 0⟩
  · constructor
    · intro h
      refine AddMonoidHom.ext fun b => ?_
      rw [AddMonoidHom.zero_apply]
      have hb := h b
      rw [hE, hrid, LinearMap.id_apply] at hb
      exact hb
    · intro hdelta b
      rw [hdelta]
      exact AddMonoidHom.zero_apply _

/-- **THE CONSTRUCTION BRANCH.** At every finite-dimensional chart, exactly one
of two things holds: the chart is monogenic (finrank ≤ 1) — every nilpotent
defect is zero and the W5-F front is REFUTED, so the construction takes the
free monogenic stratum (`monogenic_free_stratum`) — or the chart has finrank
≥ 2 and the construction takes the defect route (§2's detection law on the
front). -/
theorem construction_branch (B : Type*) [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] :
    (Module.finrank ℚ B ≤ 1 ∧ ¬ ConstructedDefectFront B) ∨
      2 ≤ Module.finrank ℚ B := by
  by_cases hle : Module.finrank ℚ B ≤ 1
  · refine Or.inl ⟨hle, fun hfront => ?_⟩
    have htwo := constructedDefectFront_forces_higher_rank hfront
    omega
  · exact Or.inr (by omega)

/-- **THE PRODUCER'S WAVE DEFECT AT THE TWO-LABEL BUDGET.** The successor fold
on `Fin 2 → ℚ` as a cardinal wave defect: the defect is the producer's own
`successorFold 2`, the wave index is the producer's cutoff measure
`liveCutoff`, the annihilation law is the producer's proof re-fired at this
budget, and the recurrence law is the producer's own theorem
`liveCutoff_successorFold_lt` — consumed, not decorated.  (A dedicated `def`:
its projections are delta-reducible, so the front's bounds compute without
unfolding a theorem.) -/
def finTwoWaveDefect : GSTCardinalDefectTermination.CardinalWaveDefect (Fin 2 → ℚ) where
  defect := GSTCardinalDefectTermination.successorFold 2
  waveIndex := GSTCardinalDefectTermination.liveCutoff
  annihilation := by
    intro x hx
    have hx0 : x = 0 := by
      funext i
      by_cases hxi : x i = 0
      · exact hxi
      · exfalso
        have h2 : (i : ℕ) + 1 ≤ GSTCardinalDefectTermination.liveCutoff x :=
          Finset.le_sup (f := fun j : Fin 2 => (j : ℕ) + 1)
            (show i ∈ (Finset.univ : Finset (Fin 2)).filter (fun j => x j ≠ 0) from
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
        omega
    rw [hx0, map_zero]
  recurrence := fun x hx => GSTCardinalDefectTermination.liveCutoff_successorFold_lt x hx

/-- **THE FOLD AT BUDGET `2` IS NONZERO.** It shifts the live label `1` onto
label `0`: at the all-ones state the `0` coordinate reads `1`. -/
theorem successorFold_two_ne_zero :
    GSTCardinalDefectTermination.successorFold 2 ≠ 0 := by
  intro h
  have hc : GSTCardinalDefectTermination.successorFold 2 (fun _ => (1 : ℚ))
      ⟨0, by omega⟩ = (1 : ℚ) := by
    simp only [GSTCardinalDefectTermination.successorFold, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_pos (show (0 : ℕ) + 1 < 2 by omega)]

  rw [h, LinearMap.zero_apply] at hc
  exact zero_ne_one hc

/-- **THE FRONT IS SATISFIABLE — AT THE HIGHER-RANK CHART.** The producer's own
successor fold on the two-label budget is a cardinal wave defect
(`finTwoWaveDefect`), its cutoff measure is bounded by `2`, and the fold is
NONZERO (`successorFold_two_ne_zero`).  The W5-F contract is therefore not a
vacuous gate: it fires verbatim at a chart of finrank `2`, exactly the stratum
§1 forces it to live in. -/
theorem constructedDefectFront_finTwo : ConstructedDefectFront (Fin 2 → ℚ) := by
  refine ⟨finTwoWaveDefect, ⟨2, ?_⟩, ?_⟩
  · intro x
    show GSTCardinalDefectTermination.liveCutoff x ≤ 2
    unfold GSTCardinalDefectTermination.liveCutoff
    rw [Finset.sup_le_iff]
    intro j _
    show (j : ℕ) + 1 ≤ 2
    have hj2 : (j : ℕ) < 2 := j.isLt
    omega
  · show GSTCardinalDefectTermination.successorFold 2 ≠ 0
    exact successorFold_two_ne_zero

/-! ## §2 THE CHARGE-DETECTION LAW WITH NONVANISHING, ON THE NON-TENSION BRANCH -/

/-- **WALL 3, STATED: DETECTION IS EXACTLY THE FAILURE OF THE CARRY LAW.** For
any defect `δ`, the charged displacement sector is nontrivial if and only if
the charge is NOT invariant under the defect — the corpus's own
`carry_iff_charge_preserve` (`GSTCarryLawFiniteWorld.lean:67-74`), reoriented.
The detection charge sits on the NOT-carried side of the carry law: no
nilpotence needed. -/
theorem detection_iff_carry_failure {B : Type*} [AddCommGroup B] [Module ℚ B]
    {T : Type*} [AddCommGroup T] (δ : Module.End ℚ B) (delta : B →+ T) :
    (∃ b : B, delta (δ b - b) ≠ 0) ↔ ¬ (∀ b : B, delta (δ b) = delta b) := by
  constructor
  · rintro ⟨b, hb⟩ hall
    exact hb ((GSTCarryLawFiniteWorld.carry_iff_charge_preserve delta δ).mp hall b)
  · intro h
    by_contra hnex
    have hall : ∀ b : B, delta (δ b - b) = 0 := by
      intro b
      by_contra hb
      exact hnex ⟨b, hb⟩
    exact h ((GSTCarryLawFiniteWorld.carry_iff_charge_preserve delta δ).mpr hall)

/-- **THE CHARGE-DETECTION LAW WITH NONVANISHING.** For a nilpotent defect `δ`,
the nonvanishing charge detects the defect's displacement sector, and ONLY the
nonvanishing charge does:

    (∃ b, delta (δ b - b) ≠ 0)  ↔  delta ≠ 0.

The ← direction is the contrapositive of the corpus's precise reduction
`nilpotent_carry_forces_vanishing` (`GSTCarryLawFiniteWorld.lean:106-111`): if
the displacement sector were universally uncharged, the carry law would hold,
and a nilpotent defect carrying the charge forces `delta = 0`.  Hence
charge-vanishing of geometric significance — the telescope's source classes all
uncharged — is REFUTED at every nilpotent defect unless the charge itself is
zero.  The nonvanishing conjunct is in the statement (AUDIT-W4I Wall 1); the
law sits on the not-carried side of the carry law (Wall 3). -/
theorem nilpotent_detection_iff_charge_nonzero {B : Type*} [AddCommGroup B] [Module ℚ B]
    {T : Type*} [AddCommGroup T] (δ : Module.End ℚ B) (hn : IsNilpotent δ)
    (delta : B →+ T) :
    (∃ b : B, delta (δ b - b) ≠ 0) ↔ delta ≠ 0 := by
  constructor
  · rintro ⟨b, hb⟩ hd0
    rw [hd0] at hb
    exact hb (AddMonoidHom.zero_apply _)
  · intro hne
    by_contra hcon
    have hall : ∀ b : B, delta (δ b - b) = 0 := by
      intro b
      by_contra hb
      exact hcon ⟨b, hb⟩
    exact hne (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hn
      ((GSTCarryLawFiniteWorld.carry_iff_charge_preserve delta δ).mpr hall))

/-- **hcarry, RESPECTED: THE DETECTING CHARGE IS NOT CARRIED.** A nonvanishing
charge is not invariant under any nilpotent defect — the contrapositive of
`nilpotent_carry_forces_vanishing`.  The detection law never assumes the carry
law `hcarry`; it refutes it for every detecting charge. -/
theorem detecting_charge_not_carried {B : Type*} [AddCommGroup B] [Module ℚ B]
    {T : Type*} [AddCommGroup T] (δ : Module.End ℚ B) (hn : IsNilpotent δ)
    (delta : B →+ T) (hne : delta ≠ 0) :
    ¬ (∀ b : B, delta (δ b) = delta b) :=
  fun hcarry => hne (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hn hcarry)

/-- **THE ZERO CHARGE SITS IN THE TENSION BRANCH.** The zero charge is both
antisymmetric and invariant under any map — so the tension branch
(`antisymmetry ∧ invariance`) always contains it.  This is the trivial half of
Wall 2; it is what makes the non-tension branch a nonvanishing gate.  Stated at
the tension theorem's own universe (`Type`). -/
theorem zero_charge_in_tension_branch {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) :
    ChargeAntisymmetry σ (0 : B →+ T) ∧ ∀ x, (0 : B →+ T) (σ x) = (0 : B →+ T) x := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp [AddMonoidHom.zero_apply, neg_zero]
  · simp [AddMonoidHom.zero_apply]

/-- **THE NON-TENSION BRANCH FORCES NONVANISHING.** If the charge is NOT both
antisymmetric and invariant under `σ`, then it is nonzero — the zero charge
always sits in the tension branch.  The corrected condition's nonvanishing
conjunct is therefore EXTRACTED from the non-tension branch, not assumed. -/
theorem charge_ne_zero_of_not_tension {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) (delta : B →+ T)
    (hnt : ¬ (ChargeAntisymmetry σ delta ∧ ∀ x, delta (σ x) = delta x)) : delta ≠ 0 := by
  intro h0
  subst h0
  exact hnt (zero_charge_in_tension_branch σ)

/-- **THE DETECTION LAW, CONDITIONAL ON THE NON-TENSION BRANCH.** If the charge
is NOT both antisymmetric and invariant under `σ` (Wall 2's non-tension branch
— the branch on which every nonvanishing charge lives), then at any nilpotent
defect `δ` the charge DETECTS the defect: some displacement `δ b - b` is
charged, and the carry law FAILS (Wall 3).  No nonvanishing hypothesis is
consumed — it is derived from the branch. -/
theorem detection_of_non_tension_branch {B : Type} [AddCommGroup B] [Module ℚ B]
    {T : Type} [AddCommGroup T] (δ : Module.End ℚ B) (hn : IsNilpotent δ)
    (delta : B →+ T) (σ : B →+ B)
    (hnt : ¬ (ChargeAntisymmetry σ delta ∧ ∀ x, delta (σ x) = delta x)) :
    (∃ b : B, delta (δ b - b) ≠ 0) ∧ ¬ (∀ b : B, delta (δ b) = delta b) := by
  have hne : delta ≠ 0 := charge_ne_zero_of_not_tension σ delta hnt
  exact ⟨(nilpotent_detection_iff_charge_nonzero δ hn delta).mpr hne,
    fun hcarry => hne (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hn hcarry)⟩

/-- **THE RECONCILIATION RECEIPT: NONVANISHING ⟺ NON-TENSION.** At a
2-torsion-free charge group, the corrected condition's nonvanishing conjunct
`delta ≠ 0` and the non-tension branch are equivalent: forward through the
corpus's `antisymmetry_vs_invariance_tension` (a nonvanishing charge cannot be
both antisymmetric and invariant), backward through the zero-charge receipt
(the zero charge is always both).  The corrected condition's form and Wall 2's
branch are the same gate. -/
theorem charge_ne_zero_iff_not_tension {B : Type} [AddCommGroup B] [Module ℚ B]
    {T : Type} [AddCommGroup T] (delta : B →+ T) (σ : B →+ B)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) :
    delta ≠ 0 ↔ ¬ (ChargeAntisymmetry σ delta ∧ ∀ x, delta (σ x) = delta x) := by
  constructor
  · intro hne h
    exact hne (antisymmetry_vs_invariance_tension σ delta h.1 h.2 htwo)
  · intro hnt h0
    subst h0
    exact hnt (zero_charge_in_tension_branch σ)

/-- **WALL 2, STATED IN THE AUDIT'S OWN SHAPE.** A nonvanishing charge cannot
be simultaneously antisymmetric and invariant under one map — the contrapositive
of the corpus's `antisymmetry_vs_invariance_tension`
(`GSTCancellerAntisymmetry.lean:49-61`), at a 2-torsion-free charge group.
Stated at the tension theorem's own universe (`Type`).  The detection law's
charge therefore sits on the not-(antisymmetric ∧ invariant) side of Wall 2,
exactly as AUDIT-W4I §2.1(c) demands. -/
theorem detecting_charge_not_antisymmetric_and_invariant {B : Type} [AddCommGroup B]
    {T : Type} [AddCommGroup T] (delta : B →+ T) (σ : B →+ B)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) (hne : delta ≠ 0) :
    ¬ (ChargeAntisymmetry σ delta ∧ ∀ x : B, delta (σ x) = delta x) :=
  fun h => hne (antisymmetry_vs_invariance_tension σ delta h.1 h.2 htwo)

/-- **THE DETECTION PACKAGE, IN THE CORRECTED CONDITION'S FORM.** The W5-F
front (a wave-constructed, nonzero, nilpotent defect δ) plus a NONVANISHING
fiber charge — the corrected condition's nonvanishing conjunct, in the
statement — yields, in one conjunction: the defect is detected (its
displacement sector is charged), the carry law FAILS (the charge is not
defect-invariant — Wall 3), and the chart has finrank ≥ 2 (the separation — the
actual defect is higher-rank).  This is the armed `δ ≠ 0 → charge(δ) ≠ 0`:
the front supplies `δ ≠ 0`, the corrected form supplies `delta ≠ 0`, and the
charge is applied to the defect's displacement `δ b - b`. -/
theorem charge_detects_constructed_defect_of_ne {B : Type*} [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] {T : Type*} [AddCommGroup T]
    (hfront : ConstructedDefectFront B) (delta : B →+ T) (hne : delta ≠ 0) :
    ∃ δ : Module.End ℚ B,
      IsNilpotent δ ∧ δ ≠ 0 ∧
      (∃ b : B, delta (δ b - b) ≠ 0) ∧
      ¬ (∀ b : B, delta (δ b) = delta b) ∧
      2 ≤ Module.finrank ℚ B := by
  obtain ⟨δ, hnil, hne'⟩ := constructedDefectFront_defect hfront
  refine ⟨δ, hnil, hne', ?_, ?_, constructedDefectFront_forces_higher_rank hfront⟩
  · exact (nilpotent_detection_iff_charge_nonzero δ hnil delta).mpr hne
  · exact fun hcarry => hne
      (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hnil hcarry)

/-- **THE DETECTION PACKAGE, CONDITIONAL ON THE NON-TENSION BRANCH.** The same
package with the demanded conditioning: the hypothesis is the non-tension
branch (Wall 2), and the nonvanishing conjunct is derived from it. -/
theorem charge_detects_constructed_defect_of_non_tension {B : Type} [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B] {T : Type} [AddCommGroup T]
    (hfront : ConstructedDefectFront B) (delta : B →+ T) (σ : B →+ B)
    (hnt : ¬ (ChargeAntisymmetry σ delta ∧ ∀ x, delta (σ x) = delta x)) :
    ∃ δ : Module.End ℚ B,
      IsNilpotent δ ∧ δ ≠ 0 ∧
      (∃ b : B, delta (δ b - b) ≠ 0) ∧
      ¬ (∀ b : B, delta (δ b) = delta b) ∧
      2 ≤ Module.finrank ℚ B := by
  have hne : delta ≠ 0 := charge_ne_zero_of_not_tension σ delta hnt
  exact charge_detects_constructed_defect_of_ne hfront delta hne

/-! ## §3 THE CORRECTED CONDITION, CONSUMED — THE READ-SPACE PLACEMENT REFUTED -/

/-- **THE ENGINE: READ-SPACE CHARGES KILLING THE RANGE OF THE READ ARE ZERO.**
Any charge on the read space killing the range of the arbitrary-world read is
identically zero — at every world, weight and modulus — because the read is
SURJECTIVE there (`GSTArbitraryWorldExactness.red_surjective`, constructed in
wave A): every read vector is the read of an integral cycle, and the charge
kills all of them. -/
theorem readSpace_charge_zero_forced (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    {T : Type u} [AddCommGroup T]
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T)
    (hzero : ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
      delta (GSTArbitraryWorldExactness.red V p ell a) = 0) : delta = 0 := by
  refine AddMonoidHom.ext fun b => ?_
  rw [AddMonoidHom.zero_apply]
  obtain ⟨a, ha⟩ := GSTArbitraryWorldExactness.red_surjective V p ell b
  rw [← ha]
  exact hzero a

/-- **THE FINDING: THE CORRECTED REFERENCE SHAPE IS REFUTED ON THE READ
SPACE.**  `GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing`
(W5-B's corrected shape — the nonvanishing conjunct in the statement) is
UNSATISFIABLE at every world, weight and modulus: its unchargedness conjunct
forces the charge to vanish on the range of `red`, the read is surjective
(`red_surjective`), so the charge is zero (`readSpace_charge_zero_forced`),
contradicting its own nonvanishing conjunct.  W5-B's header left "whether the
corrected condition holds at ANY world" as the open Bockstein frontier; the
answer, in exactly W5-B's shape, is NO at every world — the frontier is closed
(negatively) ON THE READ SPACE, and the nonvanishing charge is a FIBER
phenomenon (§2). -/
theorem positiveWeightChargeConditionNonvanishing_refuted (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) :
    ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell := by
  rintro ⟨T, instT, delta, hT, hzero, hne⟩
  exact hne (readSpace_charge_zero_forced V p ell delta hzero)

/-- **THE READ-SPACE CHARGE PROGRAM, CLOSED IN BOTH DIRECTIONS.** Consuming
W5-B's own vacuity stamp: the OLD condition is zero-satisfiable at every world,
weight and modulus (vacuous as a gate — it isolates nothing), and the CORRECTED
condition is unsatisfiable at every world, weight and modulus (dead as a gate —
its two conjuncts are jointly inconsistent on the read space).  The
nonvanishing charge detecting the constructed defect (§2) thereby lives on the
FIBER charge — the only layer where detection is possible. -/
theorem readSpace_charge_program_closed (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) :
    GSTArbitraryChargeLayer.PositiveWeightChargeCondition V p ell ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell :=
  ⟨GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable V p ell,
    positiveWeightChargeConditionNonvanishing_refuted V p ell⟩

end GSTMonogenicSeparationChargeDetection

end -- noncomputable section

/-! ## Receipts (W6-F — second re-fire)
`#check` + `#print axioms` for the delivered declarations.  Printed by
`lake build` (comparator gate).  The axiom set must be the standard Mathlib
triad (`propext`, `Quot.sound`, `Classical.choice`) — any `sorryAx` here means
this module's proofs are broken. -/

#check @GSTMonogenicSeparationChargeDetection.ConstructedDefectFront
#check @GSTMonogenicSeparationChargeDetection.constructedDefectFront_defect
#check @GSTMonogenicSeparationChargeDetection.pow_eq_zero_of_rat
#check @GSTMonogenicSeparationChargeDetection.nilpotent_eq_zero_of_finrank_le_one
#check @GSTMonogenicSeparationChargeDetection.nilpotent_eq_zero_of_finrank_eq_one
#check @GSTMonogenicSeparationChargeDetection.cardinalWaveDefect_eq_zero_of_finrank_le_one
#check @GSTMonogenicSeparationChargeDetection.constructedDefectFront_forces_higher_rank
#check @GSTMonogenicSeparationChargeDetection.monogenic_free_stratum
#check @GSTMonogenicSeparationChargeDetection.construction_branch
#check @GSTMonogenicSeparationChargeDetection.finTwoWaveDefect
#check @GSTMonogenicSeparationChargeDetection.successorFold_two_ne_zero
#check @GSTMonogenicSeparationChargeDetection.constructedDefectFront_finTwo
#check @GSTMonogenicSeparationChargeDetection.detection_iff_carry_failure
#check @GSTMonogenicSeparationChargeDetection.nilpotent_detection_iff_charge_nonzero
#check @GSTMonogenicSeparationChargeDetection.detecting_charge_not_carried
#check @GSTMonogenicSeparationChargeDetection.zero_charge_in_tension_branch
#check @GSTMonogenicSeparationChargeDetection.charge_ne_zero_of_not_tension
#check @GSTMonogenicSeparationChargeDetection.detection_of_non_tension_branch
#check @GSTMonogenicSeparationChargeDetection.charge_ne_zero_iff_not_tension
#check @GSTMonogenicSeparationChargeDetection.detecting_charge_not_antisymmetric_and_invariant
#check @GSTMonogenicSeparationChargeDetection.charge_detects_constructed_defect_of_ne
#check @GSTMonogenicSeparationChargeDetection.charge_detects_constructed_defect_of_non_tension
#check @GSTMonogenicSeparationChargeDetection.readSpace_charge_zero_forced
#check @GSTMonogenicSeparationChargeDetection.positiveWeightChargeConditionNonvanishing_refuted
#check @GSTMonogenicSeparationChargeDetection.readSpace_charge_program_closed

#print axioms GSTMonogenicSeparationChargeDetection.pow_eq_zero_of_rat
#print axioms GSTMonogenicSeparationChargeDetection.nilpotent_eq_zero_of_finrank_le_one
#print axioms GSTMonogenicSeparationChargeDetection.cardinalWaveDefect_eq_zero_of_finrank_le_one
#print axioms GSTMonogenicSeparationChargeDetection.constructedDefectFront_forces_higher_rank
#print axioms GSTMonogenicSeparationChargeDetection.monogenic_free_stratum
#print axioms GSTMonogenicSeparationChargeDetection.construction_branch
#print axioms GSTMonogenicSeparationChargeDetection.successorFold_two_ne_zero
#print axioms GSTMonogenicSeparationChargeDetection.constructedDefectFront_finTwo
#print axioms GSTMonogenicSeparationChargeDetection.detection_iff_carry_failure
#print axioms GSTMonogenicSeparationChargeDetection.nilpotent_detection_iff_charge_nonzero
#print axioms GSTMonogenicSeparationChargeDetection.detecting_charge_not_carried
#print axioms GSTMonogenicSeparationChargeDetection.zero_charge_in_tension_branch
#print axioms GSTMonogenicSeparationChargeDetection.charge_ne_zero_of_not_tension
#print axioms GSTMonogenicSeparationChargeDetection.detection_of_non_tension_branch
#print axioms GSTMonogenicSeparationChargeDetection.charge_ne_zero_iff_not_tension
#print axioms GSTMonogenicSeparationChargeDetection.detecting_charge_not_antisymmetric_and_invariant
#print axioms GSTMonogenicSeparationChargeDetection.charge_detects_constructed_defect_of_ne
#print axioms GSTMonogenicSeparationChargeDetection.charge_detects_constructed_defect_of_non_tension
#print axioms GSTMonogenicSeparationChargeDetection.readSpace_charge_zero_forced
#print axioms GSTMonogenicSeparationChargeDetection.positiveWeightChargeConditionNonvanishing_refuted
#print axioms GSTMonogenicSeparationChargeDetection.readSpace_charge_program_closed

/-!
MODULE STATUS (Strike W6-F — second re-fire of the charge-detection lane).

Delivered: the monogenic separation (`nilpotent_eq_zero_of_finrank_le_one` and
its four consequences — the wave defect at a monogenic chart is zero, the front
forces finrank ≥ 2, the free monogenic stratum, the construction branch — plus
the front's instantiation at `Fin 2 → ℚ` through the producer's own wave
system), the charge-detection law with nonvanishing (`nilpotent_detection_iff_
charge_nonzero`, the carry-failure law, the not-carried receipt, and the
non-tension-conditional law `detection_of_non_tension_branch` with its
reconciliation `charge_ne_zero_iff_not_tension` and both packages), and the
corrected condition consumed (`readSpace_charge_zero_forced`,
`positiveWeightChargeConditionNonvanishing_refuted`,
`readSpace_charge_program_closed` — W5-B's corrected reference shape refuted on
the read space by the corpus's own surjectivity, the seam reconciled).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms; the
expected receipt of every `#print axioms` above is the campaign's standard
three-entry set `[propext, Classical.choice, Quot.sound]`.  The designated CI
repair points (P1–P5) live in the module header.
-/
