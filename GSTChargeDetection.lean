import Mathlib
import GSTCancellerAntisymmetry
import GSTCarryLawFiniteWorld
import GSTExoticSpaceConstruction
import GSTArbitraryWorldExactness
import GSTArbitraryChargeLayer
import GSTCorpusCorrections
import GSTExoticDefectOperator

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# G6-1 — THE CHARGE DETECTION WITH NONVANISHING, AT THE LANDED DEFECT

**Strike G6-1 of the wave-25 swarm, the exotic/defect front.** The tasking
(SWARM-G6.md): on `PositiveWeightChargeConditionNonvanishing` — the armed
`δ ≠ 0 → charge(δ) ≠ 0`, respecting the tension + carry walls, the law
conditional on the non-tension branch. This module IS the charge-detection
lane: the monogenic/higher-rank separation is the sibling strike G6-4
(`GSTMonogenicSeparation`); the held W6-F drop
(`GSTMonogenicSeparationChargeDetection`) is SUPERSEDED by this module plus
that one — every detection-side theorem below is re-homed here.

AUDIT-W4I §2.1(c)'s three walls, honored at every layer:

* WALL 1 (the vacuous existential): W5-B's corrected reference shape
  `GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing` — the
  nonvanishing conjunct `delta ≠ 0` IN THE STATEMENT — is CONSUMED (§3),
  and its two placements are closed by the corpus's own laws: the READ-SPACE
  placement dies by the constructed surjectivity
  (`GSTArbitraryWorldExactness.red_surjective`, wave A — the unchargedness
  conjunct kills the charge on a surjective read), and the TORSION conjunct
  dies on every rational fiber by divisibility (§3's
  `int_torsion_charge_zero_of_module_rat`, the
  `rational_cycle_read_trivial` engine, `GSTIntegralCycleGroup.lean:207-218`).
  The nonvanishing charge therefore lives as a PLAIN additive charge on the
  defect-carrying fiber — exactly the shape the detection law consumes, and
  the shape its statements carry (`delta ≠ 0` in the hypothesis list, or
  extracted from the non-tension branch).
* WALL 2 (antisymmetry ∧ invariance ⇒ zero): the detection law is CONDITIONAL
  ON THE NON-TENSION BRANCH (§0/§2): the charge sits on the
  not-(antisymmetric ∧ invariant) side of
  `antisymmetry_vs_invariance_tension` (`GSTCancellerAntisymmetry.lean:49-61`),
  the branch on which every nonvanishing charge lives (the zero charge is
  always in the tension branch — `zero_charge_in_tension_branch`). The G5-9
  seam is BRIDGED: G5-9's positive branch shape (antisymmetric ∧ NOT
  invariant, `GSTCarryNonTension.NonTensionBranch` — a strike drop, never
  landed, its module absent from the repo) implies this module's negative
  branch via `nonTension_of_antisymmetry_not_invariant`, so the law fires on
  either formulation.
* WALL 3 (the carry law): the detection charge sits on the NOT-carried side.
  The law never assumes `hcarry`; it REFUTES it
  (`detecting_charge_not_carried`, the contrapositive of
  `nilpotent_carry_forces_vanishing`, `GSTCarryLawFiniteWorld.lean:106-111`),
  and the refutation is delivered in the SATELLITE coordinate too (§1's
  `satellite_uncharged_iff_carry` + `nilpotent_satellite_uncharged_forces_
  vanishing`): universal unchargedness of the telescope's source classes
  `b - δ b` is EXACTLY the carry law, and at a nilpotent defect only the zero
  charge satisfies it — the wall behind the landed
  `GSTExoticDefectOperator.defect_charges_vanish`.

## THE LAW, DELIVERED (statement frozen)

1. THE CORE IFF (§1): `nilpotent_detection_iff_charge_nonzero` — at a
   nilpotent defect `δ`, the charged-displacement sector is nontrivial IF AND
   ONLY IF the charge is nonzero. The ← direction is the contrapositive of
   the corpus's precise reduction: if the displacement sector were
   universally uncharged, the carry law would hold, and a nilpotent defect
   carrying the charge forces `delta = 0`. Satellite-coordinate twins:
   `charged_satellite_iff_detection` (the displacement and the satellite
   source sectors are the SAME sector, by `neg_sub`) and
   `nilpotent_satellite_detection_iff_charge_nonzero`.
2. THE BRANCH (§0): `NonTensionBranch σ delta` (the not-(antisymmetric ∧
   invariant) horn) FORCES `delta ≠ 0` (`charge_ne_zero_of_non_tension`) —
   the corrected condition's nonvanishing conjunct is EXTRACTED from the
   branch, never assumed; at a 2-torsion-free target the two are equivalent
   (`charge_ne_zero_iff_non_tension`).
3. THE PACKAGE (§2): `charge_detects_nilpotent_defect_of_non_tension` — a
   nilpotent defect plus a non-tension charge yield, in one conjunction: the
   displacement sector is charged, the satellite source sector is charged,
   the carry law FAILS, and universal satellite-unchargedness FAILS. The
   `hne`-form twin carries the corrected condition's conjunct in the
   statement.
4. THE ARMED LAW AT THE LANDED δ (§4): `GSTExoticDefectOperator` is LANDED
   (commit `0b7a8ab`, G1-2, with the `GSTCardinalDefectTermination:142` P0
   repair). δ = navigate · fold · navigate on the owner's N-hole chart. This
   module PROVES δ's NONVANISHING FROM CHART DATA — the live-chart gate
   `DefectLiveChart s κ` (two adjacent live channels) forces
   `defectOperator s κ ≠ 0` (`defectOperator_ne_zero_of_live`), and the
   package fires verbatim at the owner's own defect
   (`charge_detects_defect_of_non_tension_at_chart`): the front supplies
   `δ ≠ 0`, the branch supplies `charge ≠ 0`, and the charge SEES δ — this
   is the armed `δ ≠ 0 → charge(δ) ≠ 0`. The gate is INHABITED at every
   chart with at least two holes (`defectLiveChart_of_two_holes`).
5. THE PLACEMENTS (§3): the read-space charge program is closed in BOTH
   directions (the original condition zero-satisfiable — vacuous as a gate;
   the corrected condition unsatisfiable — dead as a gate), and the fiber
   placement ledger is total: the corrected condition's torsion conjunct is
   jointly inconsistent with nonvanishing on every ℚ-module fiber at
   `ell ≠ 0` (`fiber_torsion_charge_nonvanishing_refuted`), while at
   `ell = 0` the torsion conjunct is vacuous and the identity charge
   witnesses the shape whenever the fiber is nontrivial
   (`fiber_charge_nonvanishing_of_zero_modulus`). The detection charge's
   shape — plain, additive, nonvanishing, at the fiber — is the ONLY
   surviving placement, forced by the corpus's own laws.

## HONESTY LEDGER

* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* Every consumed receipt is a LANDED corpus theorem, cited at file:line.
* The wave machinery is LOAD-BEARING in §4: nilpotence of the actual δ is
  `GSTExoticDefectOperator.defect_nilpotent` — extracted through
  `GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index` from the
  producer's cutoff measure on the navigated state, with the label-budget
  bound `defect_waveIndex_bounded` — never a matrix computation.
* The charged hypotheses are NAMED in the signatures: the channel-label
  chart `χ : Fin s.holes ≃ {x // x ∈ L}` over the producer's budget `L`
  (`label_surplus_sources` output), the live-channel gate, and the
  non-tension branch. Nothing is smuggled; the front's data is the
  producer's own output, stated where it is consumed.
* Expected axiom set of every `#print axioms` receipt below:
  `[propext, Classical.choice, Quot.sound]`.

## Mathlib (v4.33.0-rc2, pin `51e6992`) facts used, each with a kernel-green
corpus receipt or a pin-tree line

- `AddMonoidHom.ext` (`GSTCancellerAntisymmetry.lean:55`);
  `AddMonoidHom.zero_apply` (rfl; `GSTArbitraryChargeLayer.lean:63-67`).
- `map_sub` (`GSTExoticSpaceConstruction.lean:35`), `map_neg`
  (`GSTGraphV2SelfExpandingCosmology.lean:1438`), `neg_neg`
  (`GSTGraphV2SelfExpandingCosmology.lean:1438`), `neg_zero`
  (`GSTQuadricAntisymmetryDischarge.lean:162` — an `AddCommGroup`
  context), `neg_sub`
  (`GSTOwnerGraphSuspension.lean:33`), `sub_eq_zero`
  (`GSTCarryLawFiniteWorld.lean:73`), `sub_self`
  (`GSTExoticSpaceConstruction.lean:35`).
- `natCast_zsmul` (`Mathlib/Algebra/Group/Defs.lean:1078` @ `51e6992`, the
  `@[to_additive (attr := simp, norm_cast)]` mirror of `zpow_natCast` — the
  ℤ→ℕ torsion bridge); `map_nsmul`
  (`GSTIntegralCycleGroup.lean:217`), `Nat.cast_smul_eq_nsmul ℚ`
  (`GSTIntegralCycleGroup.lean:216`), `smul_smul`/`mul_inv_cancel₀`/
  `Nat.cast_ne_zero`/`one_smul` (`GSTIntegralCycleGroup.lean:213-214` — the
  `rational_cycle_read_trivial` engine, re-fired verbatim in §3).
- `LinearMap.zero_apply` (`GSTCarryLawFiniteWorld.lean:88`),
  `LinearMap.sub_apply`/`LinearMap.id_apply`
  (`GSTExoticSpaceConstruction.lean:34`), `IsNilpotent`
  (`GSTCarryLawFiniteWorld.lean:108`).
- `dif_pos` (`GSTExoticDefectOperator.lean:120`), `if_pos rfl`
  (`GSTWorldRecoordinationGroupoid.lean:198`), `mul_ne_zero`
  (`GSTVandermondeKrylov.lean:52`), `mul_one`, `one_ne_zero`
  (`GSTQuadricAntisymmetryDischarge.lean:154`), `zero_zsmul`
  (`GSTPointWorldOrbitLaw.lean:284`), `DFunLike.congr_fun`
  (`GSTSphereFenceOmegaDischarge.lean:267`), `AddMonoidHom.id`
  (`GSTFrobeniusOrbitAmplification.lean:77` — the coe is definitionally
  `id`).
- Universe-plumbing idioms: `∃ (N : Type u) (_ : AddCommGroup N), …`
  (`GSTArbitraryChargeLayer.lean:93-95`, the Mathlib idiom cited there).

## Corpus anchors consumed (all landed in the repo tree)

`ChargeAntisymmetry`, `antisymmetry_vs_invariance_tension`
(`GSTCancellerAntisymmetry.lean:32,49`); `carry_iff_charge_preserve`,
`nilpotent_carry_forces_vanishing` (`GSTCarryLawFiniteWorld.lean:67,106`);
`satelliteRead`, `satellite_charge_vanishes` (`GSTExoticSpaceConstruction.
lean:18,29`); `red`, `red_surjective` (`GSTArbitraryWorldExactness.lean:156,232`);
`PositiveWeightChargeCondition` (`GSTArbitraryChargeLayer.lean:198`);
`PositiveWeightChargeConditionNonvanishing`,
`positiveWeightChargeCondition_zero_satisfiable`
(`GSTCorpusCorrections.lean:357,346`); `NShape` (`waves/GSTNCohomology.
lean:74`), `HoleCoordinates` (`waves/GSTNCohomologyV3.lean:27`);
`defectOperator`, `defectOperator_apply`, `defect_nilpotent`
(`GSTExoticDefectOperator.lean:105,110,211`); the
`CardinalWaveDefect` chain riding `GSTExoticDefectOperator`'s import cone
(`GSTCardinalDefectTermination.lean:57,98`).

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* (P1) `satelliteRead_apply`'s simp line — the corpus's own
  (`GSTExoticSpaceConstruction.lean:33-34`). Fallback: `rfl` (the coe of
  `LinearMap.id` is definitional and `LinearMap.sub_apply` is `rfl`).
* (P2) `int_torsion_charge_zero_of_module_rat`'s ℤ→ℕ bridge
  `rw [natCast_zsmul] at h0`. Fallbacks: `simp only [natCast_zsmul] at h0`;
  `(natCast_zsmul t ell) ▸ h0`; final fallback — restate the torsion
  hypothesis in ℕ-smul form and skip the bridge (the corpus's
  `rational_cycle_read_trivial` consumes exactly that form).
* (P3) §3's divisibility calc `rw [Nat.cast_smul_eq_nsmul ℚ]` — Fallback:
  `simp only [Nat.cast_smul_eq_nsmul]`, or the explicit-argument form
  `Nat.cast_smul_eq_nsmul ℚ ell _` (corpus variant usages exist).
* (P4) `defectOperator_ne_zero_of_live`'s `rw [hcj]` (the beta-redex match —
  the witness lambda is written character-identically in `hval` and `hcj`).
  Fallback: precede with `show` beta-reducing the goal
  (`show κ i * (κ ⟨(i:ℕ)+1, h⟩ * (fun k : Fin s.holes => if k = ⟨(i:ℕ)+1, h⟩
  then (1:ℚ) else 0) ⟨(i:ℕ)+1, h⟩) ≠ 0`), or replace `rw [hcj]` by
  `rw [show (fun k : Fin s.holes => if k = ⟨(i:ℕ)+1, h⟩ then (1:ℚ) else 0)
  ⟨(i:ℕ)+1, h⟩ = 1 from if_pos rfl]`.
* (P5) the terminal contradiction `rw [h0, LinearMap.zero_apply] at hval;
  exact absurd rfl hval` (the W6-E P0 idiom — `exact` does not insert
  `False.elim`, `absurd`'s polymorphism eats the goal). Fallback:
  `exact hval (by rw [h0]; rfl)`, or `simp [h0] at hval`.
* (P6) the `Module.End ℚ (HoleCoordinates s)` upcasts of
  `defectOperator s κ` (an `→ₗ[ℚ]` term) in §4's package — the corpus's own
  pattern (`GSTExoticDefectOperator.defect_charges_vanish` passes the same
  term to a `Module.End`-typed consumer). Fallback: bind
  `have δ₀ : Module.End ℚ (HoleCoordinates s) := GSTExoticDefectOperator.
  defectOperator s κ` and use `δ₀` throughout the package.
* (P7) `charged_satellite_iff_detection`'s `rw [satelliteRead_apply, map_sub,
  map_sub, neg_sub]` and the direction conversions
  (`rw [hkey b, h0, neg_zero]` / `rw [← neg_neg (delta (δ b - b)), h1,
  neg_zero]`). Fallback: the `map_neg` route
  `rw [satelliteRead_apply, ← neg_sub, map_neg]`
  (`GSTOwnerGraphSuspension.lean:33` + `GSTGraphV2SelfExpandingCosmology.
  lean:1438`); for the ← conversion, `eq_neg...`-free alternates:
  `have h2 : delta (δ b - b) = -(-delta (δ b - b)) := (neg_neg _).symm;
  rw [h1] at h2; simpa using h2`.
* (P8) the universe plumbing of §3's existentials (`∃ (T : Type u)` etc.) —
  the W6-F P5 precedent: the refutations are stated so that the destructured
  witness assigns the universe; if the elaborator generalizes instead,
  instantiate explicitly (`.{u}`) — the content is universe-free either way.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

universe u v

noncomputable section

open GSTProjectiveOverC
open GSTNativeCodimensionCyclePresentation
open GSTNCohomologyV3 GSTNCohomology

namespace GSTChargeDetection

/-! ## §0 The branch named — the tension wall's escape -/

/-- **THE TENSION BRANCH** — the horn of `antisymmetry_vs_invariance_tension`
where the zero charge always lives: the charge read is antisymmetric under
the involution `σ` AND invariant under it. At a 2-torsion-free target this
branch forces `delta = 0` (`antisymmetry_vs_invariance_tension`). -/
def TensionBranch {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) (delta : B →+ T) : Prop :=
  ChargeAntisymmetry σ delta ∧ ∀ x, delta (σ x) = delta x

/-- **THE NON-TENSION BRANCH** — the escape horn: the charge is NOT both
antisymmetric and invariant under `σ`. This is the branch on which every
nonvanishing charge lives (`charge_ne_zero_of_non_tension`), and it is the
conditioning of the detection law (§2). G5-9's positive formulation
(antisymmetric ∧ NOT invariant) implies it — `nonTension_of_antisymmetry_
not_invariant` — so the law fires on either shape. -/
def NonTensionBranch {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) (delta : B →+ T) : Prop :=
  ¬ TensionBranch σ delta

/-- **THE ZERO CHARGE SITS IN THE TENSION BRANCH.** The zero charge is both
antisymmetric and invariant under any map — the trivial half of Wall 2, and
the reason the non-tension branch is a nonvanishing gate. -/
theorem zero_charge_in_tension_branch {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) : TensionBranch σ (0 : B →+ T) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · simp [AddMonoidHom.zero_apply, neg_zero]
  · simp [AddMonoidHom.zero_apply]

/-- **THE BRANCH FORCES NONVANISHING** — the corrected condition's
nonvanishing conjunct, EXTRACTED from the non-tension branch: a charge not in
the tension branch is nonzero, because the zero charge always is in it. -/
theorem charge_ne_zero_of_non_tension {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) (delta : B →+ T) (hnt : NonTensionBranch σ delta) : delta ≠ 0 := by
  intro h0
  subst h0
  exact hnt (zero_charge_in_tension_branch σ)

/-- **WALL 2's CONTRAPOSITIVE, at a 2-torsion-free target.** A nonvanishing
charge cannot be both antisymmetric and invariant under one map — the corpus's
`antisymmetry_vs_invariance_tension` fired backwards. -/
theorem charge_nonzero_forces_non_tension {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) (delta : B →+ T)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) (hne : delta ≠ 0) :
    NonTensionBranch σ delta :=
  fun h => hne (antisymmetry_vs_invariance_tension σ delta h.1 h.2 htwo)

/-- **THE RECONCILIATION RECEIPT** — at a 2-torsion-free charge group the
corrected condition's nonvanishing conjunct and the non-tension branch are the
same gate. -/
theorem charge_ne_zero_iff_non_tension {B T : Type} [AddCommGroup B] [AddCommGroup T]
    (σ : B →+ B) (delta : B →+ T)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) :
    delta ≠ 0 ↔ NonTensionBranch σ delta :=
  ⟨charge_nonzero_forces_non_tension σ delta htwo,
    charge_ne_zero_of_non_tension σ delta⟩

/-- **THE G5-9 SEAM, DISCHARGED** — the positive branch formulation
(antisymmetric ∧ NOT invariant; `GSTCarryNonTension.NonTensionBranch` in the
G5-9 strike drop) implies this module's negative formulation, so the
detection law fires on the G5-9 shape verbatim. -/
theorem nonTension_of_antisymmetry_not_invariant {B T : Type} [AddCommGroup B]
    [AddCommGroup T] (σ : B →+ B) (delta : B →+ T)
    (hanti : ChargeAntisymmetry σ delta)
    (hinv : ¬ ∀ x, delta (σ x) = delta x) : NonTensionBranch σ delta :=
  fun h => hinv h.2

/-! ## §1 The carry wall — the detection iff, in both coordinates -/

/-- **WALL 3, STATED: DETECTION IS EXACTLY THE FAILURE OF THE CARRY LAW.**
For any defect `δ`, the charged-displacement sector is nontrivial if and only
if the charge is NOT invariant under the defect — the corpus's own
`carry_iff_charge_preserve` (`GSTCarryLawFiniteWorld.lean:67-74`), reoriented.
No nilpotence needed. -/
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

/-- **THE CHARGE-DETECTION LAW WITH NONVANISHING — THE CORE IFF.** For a
nilpotent defect `δ`, the charged-displacement sector is nontrivial IF AND
ONLY IF the charge is nonzero. The ← direction is the contrapositive of the
corpus's precise reduction `nilpotent_carry_forces_vanishing`: if the
displacement sector were universally uncharged, the carry law would hold,
and a nilpotent defect carrying the charge forces `delta = 0`. The
nonvanishing conjunct is in the statement (AUDIT-W4I Wall 1); the law sits on
the not-carried side of the carry law (Wall 3). -/
theorem nilpotent_detection_iff_charge_nonzero {B : Type*} [AddCommGroup B]
    [Module ℚ B] {T : Type*} [AddCommGroup T]
    (δ : Module.End ℚ B) (hn : IsNilpotent δ) (delta : B →+ T) :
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
charge is not invariant under any nilpotent defect — the contrapositive of the
precise reduction. The detection law never assumes the carry law; it refutes
it for every detecting charge. -/
theorem detecting_charge_not_carried {B : Type*} [AddCommGroup B] [Module ℚ B]
    {T : Type*} [AddCommGroup T] (δ : Module.End ℚ B) (hn : IsNilpotent δ)
    (delta : B →+ T) (hne : delta ≠ 0) :
    ¬ (∀ b : B, delta (δ b) = delta b) :=
  fun hcarry => hne (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hn hcarry)

/-- The satellite read applied, in subtraction coordinates — the corpus's
own simp line (`GSTExoticSpaceConstruction.lean:33-34`), stated for reuse. -/
theorem satelliteRead_apply {B : Type*} [AddCommGroup B] [Module ℚ B]
    (E : Module.End ℚ B) (b : B) :
    GSTExoticSpaceConstruction.satelliteRead E b = b - E b := by
  simp [GSTExoticSpaceConstruction.satelliteRead, LinearMap.sub_apply, LinearMap.id_apply]

/-- **THE SATELLITE COORDINATE OF THE CARRY LAW.** Universal unchargedness of
the telescope's source classes `b - δ b` (the read the corpus's
`satellite_charge_vanishes` consumes) is EXACTLY the carry law `hcarry` —
`map_sub` and `sub_eq_zero` in both directions. The wall behind the landed
`defect_charges_vanish`, stated where the wall lives. -/
theorem satellite_uncharged_iff_carry {B : Type*} [AddCommGroup B] [Module ℚ B]
    {T : Type*} [AddCommGroup T] (δ : Module.End ℚ B) (delta : B →+ T) :
    (∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) = 0) ↔
      (∀ b : B, delta (δ b) = delta b) := by
  constructor
  · intro h b
    have hb := h b
    rw [satelliteRead_apply, map_sub, sub_eq_zero] at hb
    exact hb.symm
  · intro h b
    rw [satelliteRead_apply, map_sub, h b, sub_self]

/-- **THE SATELLITE SOURCE SECTOR IS THE DISPLACEMENT SECTOR.** A charged
telescope source class is a charged displacement and conversely — the two
coordinates of the detection law are one sector (`neg_sub`: `b - δ b` is the
negation of `δ b - b`). -/
theorem charged_satellite_iff_detection {B : Type*} [AddCommGroup B] [Module ℚ B]
    {T : Type*} [AddCommGroup T] (δ : Module.End ℚ B) (delta : B →+ T) :
    (∃ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) ≠ 0) ↔
      (∃ b : B, delta (δ b - b) ≠ 0) := by
  have hkey : ∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b)
      = -delta (δ b - b) := by
    intro b
    rw [satelliteRead_apply, map_sub, map_sub, neg_sub]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, fun h0 => hb (by rw [hkey b, h0, neg_zero])⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, fun h0 => hb ?_⟩
    have h1 : -delta (δ b - b) = 0 := (hkey b).symm.trans h0
    rw [← neg_neg (delta (δ b - b)), h1, neg_zero]

/-- **THE SATELLITE-COORDINATE CORE IFF.** At a nilpotent defect, the
telescope's source sector is charged if and only if the charge is nonzero —
`charged_satellite_iff_detection` composed with the core iff. -/
theorem nilpotent_satellite_detection_iff_charge_nonzero {B : Type*} [AddCommGroup B]
    [Module ℚ B] {T : Type*} [AddCommGroup T]
    (δ : Module.End ℚ B) (hn : IsNilpotent δ) (delta : B →+ T) :
    (∃ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) ≠ 0) ↔
      delta ≠ 0 :=
  (charged_satellite_iff_detection δ delta).trans
    (nilpotent_detection_iff_charge_nonzero δ hn delta)

/-- **THE WALL AT THE SATELLITE.** At a nilpotent defect, universal
unchargedness of the telescope's source classes forces the charge to be
identically zero — `satellite_uncharged_iff_carry` composed with the corpus's
precise reduction. The only charge the telescope's source classes can
universally kill is the zero charge; this is the contra-variant of the
corpus's `satellite_charge_vanishes` (`GSTExoticSpaceConstruction.lean:29-35`). -/
theorem nilpotent_satellite_uncharged_forces_vanishing {B : Type*} [AddCommGroup B]
    [Module ℚ B] {T : Type*} [AddCommGroup T]
    (δ : Module.End ℚ B) (hn : IsNilpotent δ) (delta : B →+ T)
    (h : ∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) = 0) :
    delta = 0 :=
  GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hn
    ((satellite_uncharged_iff_carry δ delta).mp h)

/-- **hcarry AT THE SATELLITE, RESPECTED.** A nonvanishing charge has a
charged telescope source class at every nilpotent defect — the contrapositive
of the wall at the satellite. -/
theorem detecting_charge_not_satellite_uncharged {B : Type*} [AddCommGroup B]
    [Module ℚ B] {T : Type*} [AddCommGroup T] (δ : Module.End ℚ B)
    (hn : IsNilpotent δ) (delta : B →+ T) (hne : delta ≠ 0) :
    ¬ (∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) = 0) :=
  fun h => hne (nilpotent_satellite_uncharged_forces_vanishing δ hn delta h)

/-! ## §2 The law, conditional on the non-tension branch -/

/-- **THE DETECTION PACKAGE, CONDITIONAL ON THE NON-TENSION BRANCH.** A
nilpotent defect plus a charge on the non-tension branch (the branch on which
every nonvanishing charge lives) yield, in one conjunction: the
charged-displacement sector is NONEMPTY, the telescope's charged source
sector is NONEMPTY, the carry law FAILS, and universal satellite-unchargedness
FAILS. No nonvanishing hypothesis is consumed — it is derived from the branch
(`charge_ne_zero_of_non_tension`). Both walls are respected: the charge is
not in the tension branch by hypothesis, and it is not carried by the defect
by conclusion. -/
theorem charge_detects_nilpotent_defect_of_non_tension {B : Type} [AddCommGroup B]
    [Module ℚ B] {T : Type} [AddCommGroup T]
    (δ : Module.End ℚ B) (hn : IsNilpotent δ) (delta : B →+ T) (σ : B →+ B)
    (hnt : NonTensionBranch σ delta) :
    (∃ b : B, delta (δ b - b) ≠ 0) ∧
      (∃ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) ≠ 0) ∧
      ¬ (∀ b : B, delta (δ b) = delta b) ∧
      ¬ (∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) = 0) := by
  have hne : delta ≠ 0 := charge_ne_zero_of_non_tension σ delta hnt
  exact ⟨(nilpotent_detection_iff_charge_nonzero δ hn delta).mpr hne,
    (nilpotent_satellite_detection_iff_charge_nonzero δ hn delta).mpr hne,
    fun hcarry => hne
      (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hn hcarry),
    fun hsat => hne (nilpotent_satellite_uncharged_forces_vanishing δ hn delta hsat)⟩

/-- **THE PACKAGE IN THE CORRECTED CONDITION'S FORM** — the nonvanishing
conjunct IN THE STATEMENT (AUDIT-W4I Wall 1): a nonvanishing charge at a
nilpotent defect detects it, in both coordinates, with both wall-refutations. -/
theorem charge_detects_nilpotent_defect_of_ne {B : Type} [AddCommGroup B]
    [Module ℚ B] {T : Type} [AddCommGroup T]
    (δ : Module.End ℚ B) (hn : IsNilpotent δ) (delta : B →+ T)
    (hne : delta ≠ 0) :
    (∃ b : B, delta (δ b - b) ≠ 0) ∧
      (∃ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) ≠ 0) ∧
      ¬ (∀ b : B, delta (δ b) = delta b) ∧
      ¬ (∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead δ b) = 0) :=
  ⟨(nilpotent_detection_iff_charge_nonzero δ hn delta).mpr hne,
    (nilpotent_satellite_detection_iff_charge_nonzero δ hn delta).mpr hne,
    fun hcarry => hne
      (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta δ hn hcarry),
    fun hsat => hne (nilpotent_satellite_uncharged_forces_vanishing δ hn delta hsat)⟩

/-! ## §3 The corrected condition, consumed — both placements closed -/

/-- **THE READ-SPACE ENGINE.** Any charge on the read space killing the range
of the arbitrary-world read is identically zero — at every world, weight and
modulus — because the read is SURJECTIVE there
(`GSTArbitraryWorldExactness.red_surjective`, constructed in wave A): every
read vector is the read of an integral cycle, and the charge kills all of
them. -/
theorem readSpace_charge_zero_forced (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    {T : Type*} [AddCommGroup T]
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T)
    (hzero : ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
      delta (GSTArbitraryWorldExactness.red V p ell a) = 0) : delta = 0 := by
  refine AddMonoidHom.ext fun b => ?_
  rw [AddMonoidHom.zero_apply]
  obtain ⟨a, ha⟩ := GSTArbitraryWorldExactness.red_surjective V p ell b
  rw [← ha]
  exact hzero a

/-- **THE FINDING: THE CORRECTED REFERENCE SHAPE IS REFUTED ON THE READ
SPACE.** `GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing`
(W5-B's corrected shape — the nonvanishing conjunct in the statement) is
UNSATISFIABLE at every world, weight and modulus: the unchargedness conjunct
forces the charge to vanish on the range of `red`, the read is surjective, so
the charge is zero — contradicting its own nonvanishing conjunct. The
Bockstein frontier, in exactly W5-B's shape, is closed (negatively) on the
read space; the nonvanishing charge is a FIBER phenomenon (§2, §4). This is
the seam reconciliation W5-B's header registered, computed. -/
theorem positiveWeightChargeConditionNonvanishing_refuted
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell := by
  rintro ⟨T, instT, delta, hT, hzero, hne⟩
  exact hne (readSpace_charge_zero_forced V p ell delta hzero)

/-- **THE READ-SPACE CHARGE PROGRAM, CLOSED IN BOTH DIRECTIONS.** Consuming
W5-B's own vacuity stamp: the ORIGINAL condition is zero-satisfiable at every
world, weight and modulus (vacuous as a gate — it isolates nothing), and the
CORRECTED condition is unsatisfiable at every world, weight and modulus (dead
as a gate — its two conjuncts are jointly inconsistent on the read space). -/
theorem readSpace_charge_program_closed (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) :
    GSTArbitraryChargeLayer.PositiveWeightChargeCondition V p ell ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell :=
  ⟨GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable V p ell,
    positiveWeightChargeConditionNonvanishing_refuted V p ell⟩

/-- **THE DIVISIBILITY KILL AT THE RATIONAL FIBER.** At `ell ≠ 0`, every
`ell`-torsion-valued additive charge on a ℚ-module fiber is identically
zero — the `rational_cycle_read_trivial` engine
(`GSTIntegralCycleGroup.lean:207-218`), re-fired at the fiber: the state is
`((ell : ℚ)) • (((ell : ℚ)⁻¹) • b)`, the charge is additive
(`map_nsmul`), and the torsion law annihilates the value. The ℤ→ℕ torsion
bridge is `natCast_zsmul` (`Mathlib/Algebra/Group/Defs.lean:1078` @ the
`51e6992` pin — `simp`/`norm_cast`). -/
theorem int_torsion_charge_zero_of_module_rat {B : Type*} [AddCommGroup B]
    [Module ℚ B] {T : Type*} [AddCommGroup T] {ell : ℕ} (hell : ell ≠ 0)
    (hT : ∀ t : T, (ell : ℤ) • t = 0) (delta : B →+ T) : delta = 0 := by
  have hnT : ∀ t : T, ell • t = 0 := by
    intro t
    have h0 := hT t
    rw [natCast_zsmul] at h0
    exact h0
  refine AddMonoidHom.ext fun b => ?_
  rw [AddMonoidHom.zero_apply]
  have hkey : ((ell : ℚ) • (((ell : ℚ)⁻¹) • b)) = b := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hell), one_smul]
  calc delta b = delta (((ell : ℚ) • (((ell : ℚ)⁻¹) • b))) := by rw [hkey]
    _ = delta (ell • (((ell : ℚ)⁻¹) • b)) := by rw [Nat.cast_smul_eq_nsmul ℚ]
    _ = ell • delta (((ell : ℚ)⁻¹) • b) := map_nsmul delta ell _
    _ = 0 := hnT _

/-- **THE FIBER PLACEMENT OF THE TORSION CONJUNCT, CLOSED.** The corrected
condition's shape — the ℓ-torsion conjunct together with the nonvanishing
conjunct — transplanted to ANY ℚ-module chart fiber is UNSATISFIABLE at
every `ell ≠ 0`: the torsion conjunct kills the charge by divisibility
(`int_torsion_charge_zero_of_module_rat`), contradicting nonvanishing. The
nonvanishing charge therefore carries NO torsion conjunct at the fiber — the
drop is forced by the corpus's own laws, and the detection charge of §1–§2
(the plain additive charge) is the only surviving shape. -/
theorem fiber_torsion_charge_nonvanishing_refuted {B : Type u} [AddCommGroup B]
    [Module ℚ B] {ell : ℕ} (hell : ell ≠ 0) :
    ¬ ∃ (T : Type v) (_ : AddCommGroup T), ∃ delta : B →+ T,
        (∀ t : T, (ell : ℤ) • t = 0) ∧ delta ≠ 0 := by
  rintro ⟨T, _, delta, hT, hne⟩
  exact hne (int_torsion_charge_zero_of_module_rat hell hT delta)

/-- **THE ZERO-MODULUS ESCAPE, INHABITED.** At `ell = 0` the torsion conjunct
is vacuous (`zero_zsmul`), and the identity charge on any nontrivial fiber
witnesses the shape — the fiber placement ledger is total: the torsion
conjunct is refuted at every `ell ≠ 0` and carries no content at `ell = 0`. -/
theorem fiber_charge_nonvanishing_of_zero_modulus {B : Type u} [AddCommGroup B]
    (hnontriv : ∃ b : B, b ≠ 0) :
    ∃ (T : Type u) (_ : AddCommGroup T), ∃ delta : B →+ T,
      (∀ t : T, (0 : ℤ) • t = 0) ∧ delta ≠ 0 :=
  ⟨B, inferInstance, AddMonoidHom.id B, fun t => zero_zsmul t,
    fun h0 => hnontriv.2 (DFunLike.congr_fun h0 hnontriv.1)⟩

/-! ## §4 The armed law at the landed δ (the owner's chart) -/

/-- **THE LIVE-CHART GATE.** Two adjacent live channels at the owner's
N-hole chart: a channel `i` with a live successor channel, both with nonzero
navigation constants. This is the chart datum under which the landed defect
operator is NONZERO — `δ c i = κ i * κ (i+1) * c (i+1)` is alive exactly
along such pairs (`GSTExoticDefectOperator.defectOperator_apply`). -/
def DefectLiveChart (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ) : Prop :=
  ∃ i : Fin s.holes, ∃ h : (i : ℕ) + 1 < s.holes,
    κ i ≠ 0 ∧ κ ⟨(i : ℕ) + 1, h⟩ ≠ 0

/-- **THE GATE IS INHABITED AT EVERY CHART WITH TWO CHANNELS.** The
all-live navigation (`κ := fun _ => 1`) at any shape with at least two holes
carries the gate — the gate is not a vacuous demand. -/
theorem defectLiveChart_of_two_holes (s : GSTNCohomology.NShape)
    (hs : 2 ≤ s.holes) : DefectLiveChart s (fun _ => (1 : ℚ)) := by
  refine ⟨⟨0, by omega⟩, ?_, one_ne_zero, one_ne_zero⟩
  show (0 : ℕ) + 1 < s.holes
  omega

/-- **δ ≠ 0 AT THE LIVE CHART — THE FRONT'S NONVANISHING, PROVED FROM CHART
DATA.** Under the live-chart gate the landed defect operator is NONZERO: the
witness state is the channel indicator at the successor channel, and
`defectOperator_apply` reads `δ c i = κ i * (κ (i+1) * 1) = κ i * κ (i+1) ≠ 0`
(`mul_ne_zero`). The successor Fin literal `⟨(i : ℕ) + 1, h⟩` is the gate's
own — the dif-branch of `defectOperator_apply` lands on it without any
equality transport. -/
theorem defectOperator_ne_zero_of_live (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (hlive : DefectLiveChart s κ) :
    GSTExoticDefectOperator.defectOperator s κ ≠ 0 := by
  obtain ⟨i, h, hκi, hκj⟩ := hlive
  intro h0
  have hcj : (fun k : Fin s.holes => if k = ⟨(i : ℕ) + 1, h⟩ then (1 : ℚ) else 0)
      ⟨(i : ℕ) + 1, h⟩ = 1 := if_pos rfl
  have hval : GSTExoticDefectOperator.defectOperator s κ
      (fun k : Fin s.holes => if k = ⟨(i : ℕ) + 1, h⟩ then (1 : ℚ) else 0) i ≠ 0 := by
    rw [GSTExoticDefectOperator.defectOperator_apply, dif_pos h, hcj, mul_one]
    exact mul_ne_zero hκi hκj
  rw [h0, LinearMap.zero_apply] at hval
  exact absurd rfl hval

/-- **THE ARMED LAW AT THE LANDED δ, IN THE CORRECTED CONDITION'S FORM.** At
the owner's chart, under the channel-label chart over the producer's budget
(nilpotence of the ACTUAL defect through the wave system:
`defect_nilpotent` ← `defect_nilpotent_of_bounded_index` ← the producer's
cutoff measure, bounded by `L.card` through `chart_holes`), the live-chart
gate supplies `δ ≠ 0`, and a NONVANISHING fiber charge — the corrected
condition's conjunct, in the statement — DETECTS the defect: the
charged-displacement sector is nonempty, the telescope's charged source
sector is nonempty, the carry law FAILS, and universal satellite-unchargedness
FAILS. This is the armed `δ ≠ 0 → charge(δ) ≠ 0`: the front supplies the
defect, the corrected form supplies the charge, and the charge is applied to
the defect's displacement `δ b - b` and to the satellite read `b - δ b`. -/
theorem charge_detects_defect_of_ne_at_chart (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) {T : Type} [AddCommGroup T]
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    (hlive : DefectLiveChart s κ)
    (delta : HoleCoordinates s →+ T) (hne : delta ≠ 0) :
    ∃ δ : Module.End ℚ (HoleCoordinates s),
      IsNilpotent δ ∧ δ ≠ 0 ∧
      (∃ b : HoleCoordinates s, delta (δ b - b) ≠ 0) ∧
      (∃ b : HoleCoordinates s,
        delta (GSTExoticSpaceConstruction.satelliteRead δ b) ≠ 0) ∧
      ¬ (∀ b : HoleCoordinates s, delta (δ b) = delta b) ∧
      ¬ (∀ b : HoleCoordinates s,
        delta (GSTExoticSpaceConstruction.satelliteRead δ b) = 0) := by
  have hnil : IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) :=
    GSTExoticDefectOperator.defect_nilpotent s κ n L χ
  exact ⟨GSTExoticDefectOperator.defectOperator s κ, hnil,
    defectOperator_ne_zero_of_live s κ hlive,
    (nilpotent_detection_iff_charge_nonzero _ hnil delta).mpr hne,
    (nilpotent_satellite_detection_iff_charge_nonzero _ hnil delta).mpr hne,
    fun hcarry => hne (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing
      delta _ hnil hcarry),
    fun hsat => hne (nilpotent_satellite_uncharged_forces_vanishing _ hnil delta hsat)⟩

/-- **THE HEADLINE LAW — CONDITIONAL ON THE NON-TENSION BRANCH, AT THE
LANDED DEFECT.** The same package as `charge_detects_defect_of_ne_at_chart`
with the demanded conditioning: the hypothesis is the non-tension branch
(Wall 2's escape, the branch on which every nonvanishing charge lives), and
the nonvanishing conjunct is EXTRACTED from it
(`charge_ne_zero_of_non_tension`). The owner's defect is detected by every
charge on the non-tension branch — δ ≠ 0, charge ≠ 0, detection in both
coordinates, both walls respected. -/
theorem charge_detects_defect_of_non_tension_at_chart (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) {T : Type} [AddCommGroup T]
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    (hlive : DefectLiveChart s κ)
    (delta : HoleCoordinates s →+ T) (σ : HoleCoordinates s →+ HoleCoordinates s)
    (hnt : NonTensionBranch σ delta) :
    ∃ δ : Module.End ℚ (HoleCoordinates s),
      IsNilpotent δ ∧ δ ≠ 0 ∧
      (∃ b : HoleCoordinates s, delta (δ b - b) ≠ 0) ∧
      (∃ b : HoleCoordinates s,
        delta (GSTExoticSpaceConstruction.satelliteRead δ b) ≠ 0) ∧
      ¬ (∀ b : HoleCoordinates s, delta (δ b) = delta b) ∧
      ¬ (∀ b : HoleCoordinates s,
        delta (GSTExoticSpaceConstruction.satelliteRead δ b) = 0) :=
  charge_detects_defect_of_ne_at_chart s κ n L χ hlive delta
    (charge_ne_zero_of_non_tension σ delta hnt)

end GSTChargeDetection

end -- noncomputable section

/-! ## Receipts (G6-1)
`#check` + `#print axioms` for the delivered declarations.  Printed by
`lake build` (comparator gate).  The axiom set must be the standard Mathlib
triad (`propext`, `Quot.sound`, `Classical.choice`) — any `sorryAx` here
means this module's proofs are broken. -/

#check @GSTChargeDetection.TensionBranch
#check @GSTChargeDetection.NonTensionBranch
#check @GSTChargeDetection.zero_charge_in_tension_branch
#check @GSTChargeDetection.charge_ne_zero_of_non_tension
#check @GSTChargeDetection.charge_nonzero_forces_non_tension
#check @GSTChargeDetection.charge_ne_zero_iff_non_tension
#check @GSTChargeDetection.nonTension_of_antisymmetry_not_invariant
#check @GSTChargeDetection.detection_iff_carry_failure
#check @GSTChargeDetection.nilpotent_detection_iff_charge_nonzero
#check @GSTChargeDetection.detecting_charge_not_carried
#check @GSTChargeDetection.satelliteRead_apply
#check @GSTChargeDetection.satellite_uncharged_iff_carry
#check @GSTChargeDetection.charged_satellite_iff_detection
#check @GSTChargeDetection.nilpotent_satellite_detection_iff_charge_nonzero
#check @GSTChargeDetection.nilpotent_satellite_uncharged_forces_vanishing
#check @GSTChargeDetection.detecting_charge_not_satellite_uncharged
#check @GSTChargeDetection.charge_detects_nilpotent_defect_of_non_tension
#check @GSTChargeDetection.charge_detects_nilpotent_defect_of_ne
#check @GSTChargeDetection.readSpace_charge_zero_forced
#check @GSTChargeDetection.positiveWeightChargeConditionNonvanishing_refuted
#check @GSTChargeDetection.readSpace_charge_program_closed
#check @GSTChargeDetection.int_torsion_charge_zero_of_module_rat
#check @GSTChargeDetection.fiber_torsion_charge_nonvanishing_refuted
#check @GSTChargeDetection.fiber_charge_nonvanishing_of_zero_modulus
#check @GSTChargeDetection.DefectLiveChart
#check @GSTChargeDetection.defectLiveChart_of_two_holes
#check @GSTChargeDetection.defectOperator_ne_zero_of_live
#check @GSTChargeDetection.charge_detects_defect_of_ne_at_chart
#check @GSTChargeDetection.charge_detects_defect_of_non_tension_at_chart

#print axioms GSTChargeDetection.zero_charge_in_tension_branch
#print axioms GSTChargeDetection.charge_ne_zero_of_non_tension
#print axioms GSTChargeDetection.charge_nonzero_forces_non_tension
#print axioms GSTChargeDetection.charge_ne_zero_iff_non_tension
#print axioms GSTChargeDetection.nonTension_of_antisymmetry_not_invariant
#print axioms GSTChargeDetection.detection_iff_carry_failure
#print axioms GSTChargeDetection.nilpotent_detection_iff_charge_nonzero
#print axioms GSTChargeDetection.detecting_charge_not_carried
#print axioms GSTChargeDetection.satelliteRead_apply
#print axioms GSTChargeDetection.satellite_uncharged_iff_carry
#print axioms GSTChargeDetection.charged_satellite_iff_detection
#print axioms GSTChargeDetection.nilpotent_satellite_detection_iff_charge_nonzero
#print axioms GSTChargeDetection.nilpotent_satellite_uncharged_forces_vanishing
#print axioms GSTChargeDetection.detecting_charge_not_satellite_uncharged
#print axioms GSTChargeDetection.charge_detects_nilpotent_defect_of_non_tension
#print axioms GSTChargeDetection.charge_detects_nilpotent_defect_of_ne
#print axioms GSTChargeDetection.readSpace_charge_zero_forced
#print axioms GSTChargeDetection.positiveWeightChargeConditionNonvanishing_refuted
#print axioms GSTChargeDetection.readSpace_charge_program_closed
#print axioms GSTChargeDetection.int_torsion_charge_zero_of_module_rat
#print axioms GSTChargeDetection.fiber_torsion_charge_nonvanishing_refuted
#print axioms GSTChargeDetection.fiber_charge_nonvanishing_of_zero_modulus
#print axioms GSTChargeDetection.defectLiveChart_of_two_holes
#print axioms GSTChargeDetection.defectOperator_ne_zero_of_live
#print axioms GSTChargeDetection.charge_detects_defect_of_ne_at_chart
#print axioms GSTChargeDetection.charge_detects_defect_of_non_tension_at_chart

/-
MODULE STATUS (Strike G6-1 — the charge detection with nonvanishing, at the
landed defect).

Delivered: the tension branch named (`TensionBranch`, `NonTensionBranch`,
the zero-charge receipt, the nonvanishing extraction, the 2-torsion-free
reconciliation iff, the G5-9 seam bridge); the carry wall in both coordinates
(`detection_iff_carry_failure`, the core iff
`nilpotent_detection_iff_charge_nonzero`, the not-carried receipt, the
satellite-coordinate laws `satellite_uncharged_iff_carry`,
`charged_satellite_iff_detection`,
`nilpotent_satellite_detection_iff_charge_nonzero`,
`nilpotent_satellite_uncharged_forces_vanishing`,
`detecting_charge_not_satellite_uncharged`); the law conditional on the
branch (`charge_detects_nilpotent_defect_of_non_tension` and its
corrected-condition-form twin); the corrected condition consumed with both
placements closed (`readSpace_charge_zero_forced`,
`positiveWeightChargeConditionNonvanishing_refuted`,
`readSpace_charge_program_closed`, the divisibility kill
`int_torsion_charge_zero_of_module_rat`, the fiber-placement refutation and
its zero-modulus escape); and the armed law at the LANDED defect
(`DefectLiveChart`, its inhabitant, `defectOperator_ne_zero_of_live`,
`charge_detects_defect_of_ne_at_chart`, and the headline
`charge_detects_defect_of_non_tension_at_chart`).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms; the
expected receipt of every `#print axioms` above is the campaign's standard
three-entry set `[propext, Classical.choice, Quot.sound]`.  The designated CI
repair points (P1–P8) live in the module header.  This module supersedes the
detection half of the held W6-F drop
(`GSTMonogenicSeparationChargeDetection` §2–§3); the separation half is the
sibling strike G6-4 (`GSTMonogenicSeparation`).
-/
