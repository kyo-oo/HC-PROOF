/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# G6-4 — THE MONOGENIC/HIGHER-RANK SEPARATION: THE CONSTRUCTION BRANCH FEEDING THE C-2 DISCHARGE

**Strike G6-4 of the exotic/defect front (SWARM-G6 line 4, TODO-MASTER Task 3
row 3).**  The monogenic/higher-rank separation AS A CONSTRUCTION BRANCH:

* **§1 THE SEPARATION THEOREM.**  At a chart whose rational finrank is at most
  `1`, every nilpotent operator is zero — the nilpotent-eigenvalue argument,
  executed through the corpus's own green generator engine
  (`finrank_eq_one_iff_of_nonzero'`, the CI-scar orientation `∃ c, c • v = w`
  of `GSTG0DebtPn.lean:184-188`), with the scalar kill through `smul_eq_zero`
  (`GSTQuadricHodgeData.lean:294`) and `mul_eq_zero.mp`
  (`GSTOwnerExoticJetTrace.lean:49`).  A NONZERO nilpotent is never assumed on a
  one-dimensional chart — it is REFUTED there.  The contrapositive is the
  HIGHER-RANK FORCING: a nonzero nilpotent operator forces `2 ≤ finrank`.

* **§2 THE WAVE-DEFECT READING.**  A bounded cardinal-wave defect
  (`GSTCardinalDefectTermination.CardinalWaveDefect`) at a monogenic chart is
  ZERO — nilpotence EXTRACTED through `defect_nilpotent_of_bounded_index`
  (the wave machinery consumed, never decorated — AUDIT-W4I §2.1(b) pass
  signature), then §1.  The W5-F front (`ConstructedDefectFront`) refutes
  finrank `≤ 1` outright.

* **§3 THE EXOTIC DEFECT δ AT THE MONOGENIC CHART.**  The LANDED operator
  (`GSTExoticDefectOperator.defectOperator`, the navigate·fold·navigate of
  W6-E/G1-2, commit `0b7a8ab`) is nilpotent through the CHANNEL-COUNT bound —
  `waveIndex c ≤ s.holes` from `liveCutoff_le_card`, with the channel-label
  chart χ NOT consumed: nilpotence at every chart, unconditionally.  Then the
  separation fires: at `s.holes ≤ 1` the exotic defect is ZERO.  Conversely
  δ ≠ 0 forces `2 ≤ s.holes`, and the two-channel chart with unit navigation
  carries a LIVE δ (`defectOperator_unit_ne_zero`) — the front is INHABITED by
  the campaign's actual defect operator, at every chart of at least two
  channels, through the owner's own `returnedHoleShape`-free reading: any
  `NShape` with `2 ≤ s.holes` supplies the instance.

* **§4 THE CONSTRUCTION BRANCH + THE FREE STRATUM.**  At a monogenic chart the
  telescope's corrected read degenerates to the IDENTITY (surjective through
  the owner's nilpotent telescope, `GSTExoticSpaceConstruction.satellite_sources`),
  and its charge-vanishing is EXACTLY the vanishing of the charge.  The global
  dichotomy: every finite-dimensional chart is either monogenic (the front is
  REFUTED there) or higher-rank.

* **§5 THE BRANCH FEEDING THE C-2 DISCHARGE.**  The separation splits the C-2
  supply face at the monogenic line.  The supply operator
  (`GSTPersistentHilbertReturn.successorFold d b b.coord`, the strict
  successor fold of the chart basis) is ZERO exactly at the finrank-`1` chart
  and NONZERO at every higher-rank chart (`GSTFiniteLineShiftSupply.
  fold_apply_first`: the fold moves the first basis vector to the second).
  Hence:

    - at a monogenic chart the supply conjunct of the wave-12 collapse
      (`GSTLiveChartCollapse.liveCapacityChart_iff`, C-2's exact content =
      supply ∧ chart-Hodge) is FREE — the zero fold lies in every
      realized-letter span (`GSTAmbientSuccessorFoldSupply.
      successorFold_rank_one_mem_span`, the first proved supply row) — so
      C-2 at a monogenic chart reduces EXACTLY to the chart-Hodge face
      (`c2_live_of_finrank_one_chartHodge`);
    - at a higher-rank chart the supply conjunct carries a NONZERO operator:
      the letters must span real operator content, and (§1-§3) every nonzero
      nilpotent — the defect, the front, the fold — lives exactly there.

  THE SEPARATION PUTS THE DEFECT AND THE SUPPLY DEBT ON THE SAME SIDE OF THE
  RANK SPLIT: the free monogenic stratum discharges C-2's supply face; the
  higher-rank stratum carries the defect route (G6-1/G6-2/G6-3) and the owed
  letter supply in the same breath.

NAMED INPUTS (consumed as data, nothing discharged about them here): the
chart-Hodge statement of the monogenic branch's `c2_live_of_finrank_one_chartHodge`
row (`ChartHodgeStatement V H p`, `GSTStratificationGate.lean:115-118`); the
shapes `s : GSTNCohomology.NShape` (only their hole counts ever enter).

KERNEL LEDGER: zero `sorry`, zero `admit`, zero new axioms, zero
`native_decide` (grep-gated at the drop); every receipt consumed is cited at
its file:line in the module header; the kernel verdict is CI's (repo law: no
local Lean).  DESIGNATED CI REPAIR POINTS P1–P8 at the end of the file.
-/

import Mathlib
import GSTCardinalDefectTermination
import GSTExoticSpaceConstruction
import GSTExoticDefectOperator
import GSTAmbientSuccessorFoldSupply
import GSTFiniteLineShiftSupply

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTUniversalGenuineClosure
open GSTStratificationGate
open GSTLiveChartCollapse
open GSTAmbientSuccessorFoldSupply
open GSTPersistentHilbertReturn

namespace GSTMonogenicSeparation

/-! ## §0 THE FRONT — the constructed defect as a named hypothesis -/

/-- **THE W5-F FRONT — THE CONSTRUCTED DEFECT, AS A NAMED HYPOTHESIS.**  A
cardinal-wave defect system on the chart fiber `B` whose wave index is BOUNDED
and whose defect operator is NONZERO.  Nilpotence is deliberately NOT a field —
it is EXTRACTED through the producer's termination law
`GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index`, so a bare
nilpotent matrix cannot satisfy the front wearing the campaign's clothes: the
wave system (`CardinalWaveDefect`) is load-bearing. -/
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
  exact ⟨D.defect,
    GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index D hbound, hne⟩

/-! ## §1 THE SEPARATION THEOREM (the nilpotent-eigenvalue argument) -/

/-- **THE SCALAR STEP.**  A rational whose `k`-th power vanishes is zero:
induction — the empty power is `1 ≠ 0`, and a successor power factors through
`mul_eq_zero` (the corpus's own matrix-context receipt,
`GSTOwnerExoticJetTrace.lean:49`).  Mathlib's `pow_eq_zero_iff` is CI-scarred
in this vintage (`GSTFiniteLineRiemann.lean:34` — its sites were replaced),
so the twin is minted through the green `mul_eq_zero.mp` route. -/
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

/-- **THE MONOGENIC SEPARATION.**  At a chart whose rational finrank is at
most `1`, every nilpotent operator is zero — the nilpotent-eigenvalue argument
in the corpus's own generator engine.  At the subsingleton chart every
endomorphism is zero outright (`Subsingleton.elim` after
`Module.finrank_zero_iff`, the idiom of
`GSTOwnerExoticGluing.lean:274-277`); at the monogenic chart a nonzero state
`v` generates every state as a rational multiple
(`finrank_eq_one_iff_of_nonzero'`, orientation `∃ c, c • v = w` —
`GSTG0DebtPn.lean:184-188`), the eigenvalue equation `E v = c₀ • v`
propagates to every state (`E = c₀ • id`), the iterates compute
`(E ^ k) v = c₀ ^ k • v` on the generator (`pow_succ` + `Module.End.mul_apply`,
green at `GSTCardinalDefectTermination.lean:82`), and nilpotence forces
`c₀ ^ n • v = 0`, hence `c₀ ^ n = 0` (`smul_eq_zero (R := ℚ)` at `v ≠ 0` —
`GSTQuadricHodgeData.lean:294`), hence `c₀ = 0` (`pow_eq_zero_of_rat`).
Round-5 directive, task 3: a nonzero nilpotent operator is never assumed on
one-dimensional charts — it is REFUTED there. -/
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

/-- The finrank-`1` reading of the separation, verbatim — THE SEPARATION
THEOREM of the task line: at finrank-`1` charts every nilpotent operator is
zero. -/
theorem nilpotent_eq_zero_of_finrank_eq_one {B : Type*} [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] (E : Module.End ℚ B) (hn : IsNilpotent E)
    (hrank : Module.finrank ℚ B = 1) : E = 0 :=
  nilpotent_eq_zero_of_finrank_le_one E hn (by omega)

/-- **THE HIGHER-RANK FORCING** — the separation's contrapositive.  A nonzero
nilpotent operator forces `2 ≤ finrank`: the actual defect is a HIGHER-RANK
phenomenon, FORCED.  This is the law that puts the exotic defect front and
the C-2 supply debt on the same (higher-rank) side of the rank split. -/
theorem nilpotent_ne_zero_forces_finrank_ge_two {B : Type*} [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] (E : Module.End ℚ B) (hn : IsNilpotent E) (hne : E ≠ 0) :
    2 ≤ Module.finrank ℚ B := by
  by_contra hcon
  have hle : Module.finrank ℚ B ≤ 1 := by omega
  exact hne (nilpotent_eq_zero_of_finrank_le_one E hn hle)

/-! ## §2 THE WAVE-DEFECT READING (the machinery consumed, not decorated) -/

/-- **THE WAVE DEFECT AT A MONOGENIC CHART IS ZERO.**  A cardinal-wave defect
with bounded wave index at a chart of finrank at most `1` has zero defect:
the producer's nilpotence law (`defect_nilpotent_of_bounded_index`) feeds the
separation.  The wave machinery is consumed, never cited. -/
theorem cardinalWaveDefect_eq_zero_of_finrank_le_one {B : Type*} [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B]
    (D : GSTCardinalDefectTermination.CardinalWaveDefect B)
    (hbound : ∃ N : ℕ, ∀ x : B, D.waveIndex x ≤ N)
    (hrank : Module.finrank ℚ B ≤ 1) : D.defect = 0 :=
  nilpotent_eq_zero_of_finrank_le_one D.defect
    (GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index D hbound) hrank

/-- The finrank-`1` reading of the wave-defect kill, verbatim. -/
theorem cardinalWaveDefect_eq_zero_of_finrank_eq_one {B : Type*} [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B]
    (D : GSTCardinalDefectTermination.CardinalWaveDefect B)
    (hbound : ∃ N : ℕ, ∀ x : B, D.waveIndex x ≤ N)
    (hrank : Module.finrank ℚ B = 1) : D.defect = 0 :=
  cardinalWaveDefect_eq_zero_of_finrank_le_one D hbound (by omega)

/-- **THE FRONT REFUTES FINRANK ≤ 1.**  The W5-F front — a nonzero nilpotent
defect — forces finrank at least `2`: the separation refutes the monogenic
stratum for the front outright. -/
theorem constructedDefectFront_forces_higher_rank {B : Type*} [AddCommGroup B]
    [Module ℚ B] [FiniteDimensional ℚ B] (hfront : ConstructedDefectFront B) :
    2 ≤ Module.finrank ℚ B := by
  by_contra hcon
  have hle : Module.finrank ℚ B ≤ 1 := by omega
  obtain ⟨D, hbound, hne⟩ := hfront
  exact hne (nilpotent_eq_zero_of_finrank_le_one D.defect
    (GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index D hbound) hle)

/-! ## §3 THE EXOTIC DEFECT δ AT THE MONOGENIC CHART (the landed operator) -/

/-- **THE CHANNEL-COUNT BOUND** — δ's wave index is bounded by the channel
count, with the channel-label chart χ NOT consumed: the producer's cutoff
measure of the navigated state is at most the number of N-hole channels
(`GSTExoticDefectOperator.liveCutoff_le_card` — the finite-chart law of the
landed module), read through `defect_waveIndex_apply`.  Nilpotence at every
chart, unconditionally — the χ chart is needed only to express the bound
through the producer's label budget `L`. -/
theorem defect_waveIndex_le_channelCount (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (c : GSTNCohomologyV3.HoleCoordinates s) :
    (GSTExoticDefectOperator.defectOperator_cardinalWaveDefect s κ).waveIndex c
      ≤ s.holes := by
  rw [GSTExoticDefectOperator.defect_waveIndex_apply s κ c]
  exact GSTExoticDefectOperator.liveCutoff_le_card
    (GSTExoticDefectOperator.navigationRead s κ c)

/-- **δ IS NILPOTENT AT EVERY CHART** — the channel-count bound through the
producer's termination law, no chart data consumed.  This extracts the
nilpotence of the landed defect operator from the wave system alone (the
landed module's `defect_nilpotent` binds the measure through the label budget
`L`; this row binds it through the channel count). -/
theorem defectOperator_nilpotent (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) :
    IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) :=
  GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index
    (GSTExoticDefectOperator.defectOperator_cardinalWaveDefect s κ)
    ⟨s.holes, fun c => defect_waveIndex_le_channelCount s κ c⟩

/-- The chart fiber of the owner's N-hole coordinates has rational finrank
exactly the hole count (`Module.finrank_pi`, green at
`GSTOwnerExoticJetTrace.lean:70`; `Fintype.card_fin`, green at
`GSTExoticDefectOperator.lean:191`). -/
theorem finrank_holeCoordinates (s : GSTNCohomology.NShape) :
    Module.finrank ℚ (GSTNCohomologyV3.HoleCoordinates s) = s.holes := by
  change Module.finrank ℚ (Fin s.holes → ℚ) = s.holes
  rw [Module.finrank_pi]
  rw [Fintype.card_fin]

/-- **THE SEPARATION FIRES ON δ**: the exotic defect operator at a chart of at
most one channel is ZERO.  The owner's chart fiber is `Fin s.holes → ℚ` of
finrank `s.holes`, δ is nilpotent by the wave system (§3 above), and §1 kills
it at the monogenic chart.  The defect route cannot start at a monogenic
chart. -/
theorem defectOperator_eq_zero_of_holes_le_one (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (hs : s.holes ≤ 1) :
    GSTExoticDefectOperator.defectOperator s κ = 0 := by
  have hfr : Module.finrank ℚ (GSTNCohomologyV3.HoleCoordinates s) ≤ 1 := by
    rw [finrank_holeCoordinates]
    exact hs
  exact nilpotent_eq_zero_of_finrank_le_one _
    (defectOperator_nilpotent s κ) hfr

/-- The monogenic-channel reading: at `s.holes = 1` the exotic defect is the
zero operator, verbatim. -/
theorem defectOperator_eq_zero_of_holes_eq_one (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (hs : s.holes = 1) :
    GSTExoticDefectOperator.defectOperator s κ = 0 :=
  defectOperator_eq_zero_of_holes_le_one s κ (by omega)

/-- **δ ≠ 0 FORCES THE HIGHER-RANK CHART**: a live exotic defect refutes
`s.holes ≤ 1` — the actual defect is a two-channel-or-more phenomenon. -/
theorem holes_ge_two_of_defectOperator_ne_zero (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ)
    (hne : GSTExoticDefectOperator.defectOperator s κ ≠ 0) : 2 ≤ s.holes := by
  by_contra hcon
  exact hne (defectOperator_eq_zero_of_holes_le_one s κ (by omega))

/-- **THE TWO-CHANNEL CHART CARRIES A LIVE δ.**  At unit navigation the
defect operator reads the hole-`1` amplitude onto hole `0` with amplitude
`1 · 1`: at the hole-`1` basis state, `δ c 0 = 1 ≠ 0`.  The higher-rank
branch of the construction is INHABITED by the campaign's actual defect
operator — through the owner's pointwise law
(`GSTExoticDefectOperator.defectOperator_apply`), never a matrix
computation. -/
theorem defectOperator_unit_ne_zero (s : GSTNCohomology.NShape)
    (hs : 2 ≤ s.holes) :
    GSTExoticDefectOperator.defectOperator s (fun _ => (1 : ℚ)) ≠ 0 := by
  intro h
  have h0 : (0 : ℕ) + 1 < s.holes := by omega
  have hc0 : ((⟨0, by omega⟩ : Fin s.holes) : ℕ) + 1 < s.holes := h0
  have hval : GSTExoticDefectOperator.defectOperator s (fun _ => (1 : ℚ))
      (fun j : Fin s.holes => if (j : ℕ) = 1 then (1 : ℚ) else 0) ⟨0, by omega⟩
      = (1 : ℚ) := by
    rw [GSTExoticDefectOperator.defectOperator_apply s (fun _ => (1 : ℚ))
      (fun j : Fin s.holes => if (j : ℕ) = 1 then (1 : ℚ) else 0) ⟨0, by omega⟩,
      dif_pos hc0]
    simp
  rw [h, LinearMap.zero_apply, Pi.zero_apply] at hval
  exact zero_ne_one hval

/-- **THE FRONT FIRED BY δ ITSELF.**  At every chart of at least two channels
the W5-F front is satisfied by the campaign's actual defect operator: the
cardinal-wave instance of the landed module, the channel-count bound, and the
unit-navigation nonvanishing.  The front is not a vacuous gate — it fires
verbatim in the higher-rank stratum, exactly where §1-§2 force it to live. -/
theorem constructedDefectFront_of_twoHoleChart (s : GSTNCohomology.NShape)
    (hs : 2 ≤ s.holes) :
    ConstructedDefectFront (GSTNCohomologyV3.HoleCoordinates s) := by
  refine ⟨GSTExoticDefectOperator.defectOperator_cardinalWaveDefect s
      (fun _ => (1 : ℚ)),
    ⟨s.holes, fun c => defect_waveIndex_le_channelCount s (fun _ => (1 : ℚ)) c⟩,
    defectOperator_unit_ne_zero s hs⟩

/-! ## §4 THE CONSTRUCTION BRANCH + THE FREE MONOGENIC STRATUM -/

/-- **THE FREE MONOGENIC STRATUM.**  At a chart of finrank at most `1`, every
nilpotent defect is zero, so the telescope's corrected read
(`GSTExoticSpaceConstruction.satelliteRead = id - E`) degenerates to the
IDENTITY — the free stratum, surjective through the owner's nilpotent
telescope with no correction at all — and its charge-vanishing is EXACTLY the
vanishing of the charge: the free monogenic stratum tolerates only the zero
charge. -/
theorem monogenic_free_stratum {B : Type*} [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] {T : Type*} [AddCommGroup T]
    (E : Module.End ℚ B) (hn : IsNilpotent E) (hrank : Module.finrank ℚ B ≤ 1)
    (delta : B →+ T) :
    E = 0 ∧
      GSTExoticSpaceConstruction.satelliteRead E = LinearMap.id ∧
      Function.Surjective (GSTExoticSpaceConstruction.satelliteRead E) ∧
      ((∀ b : B, delta (GSTExoticSpaceConstruction.satelliteRead E b) = 0) ↔
        delta = 0) := by
  have hE : E = 0 := nilpotent_eq_zero_of_finrank_le_one E hn hrank
  have hrid : GSTExoticSpaceConstruction.satelliteRead (0 : Module.End ℚ B)
      = LinearMap.id := by
    show (LinearMap.id - (0 : Module.End ℚ B)) = LinearMap.id
    exact sub_zero _
  refine ⟨hE, ?_, ?_, ?_⟩
  · rw [hE]; exact hrid
  · rw [hE]
    exact GSTExoticSpaceConstruction.satellite_sources (0 : Module.End ℚ B)
      ⟨1, pow_one 0⟩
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

/-- **THE CONSTRUCTION BRANCH.**  At every finite-dimensional chart, exactly
one of two things holds: the chart is monogenic (finrank ≤ 1) — every
nilpotent defect is zero and the W5-F front is REFUTED, so the construction
takes the free monogenic stratum (`monogenic_free_stratum`) — or the chart
has finrank ≥ 2 and the construction takes the defect route (the front's
detection lane).  No third branch exists. -/
theorem construction_branch (B : Type*) [AddCommGroup B] [Module ℚ B]
    [FiniteDimensional ℚ B] :
    (Module.finrank ℚ B ≤ 1 ∧ ¬ ConstructedDefectFront B) ∨
      2 ≤ Module.finrank ℚ B := by
  by_cases hle : Module.finrank ℚ B ≤ 1
  · refine Or.inl ⟨hle, fun hfront => ?_⟩
    have htwo := constructedDefectFront_forces_higher_rank hfront
    omega
  · exact Or.inr (by omega)

/-! ## §5 THE BRANCH FEEDING THE C-2 DISCHARGE -/

/-- **A BASIS VECTOR IS NONZERO** — the twin of the green
`exists_ne_zero_of_fin_one_basis` (`GSTUniversalClosureHodgeSubsumption.
lean:121-130`), generalized from `Fin 1` to every finite index: the repr of a
basis vector is the one-hot Finsupp, never zero. -/
theorem basis_apply_ne_zero {B : Type*} [AddCommGroup B] [Module ℚ B] {n : ℕ}
    (b : Module.Basis (Fin n) ℚ B) (i : Fin n) : b i ≠ 0 := by
  intro h0
  have h1 := b.repr_self i
  rw [h0, LinearEquiv.map_zero] at h1
  have h2 := congrArg (fun f : Fin n →₀ ℚ => f i) h1
  simp only [Finsupp.zero_apply, Finsupp.single_eq_same] at h2
  exact zero_ne_one h2

/-- **THE CHART RANK FROM ITS BASIS** — `Module.finrank_eq_card_basis` +
`Fintype.card_fin`, the exact green rewrite chain of
`GSTLiveTailGates.lean:342` and `:397`. -/
theorem finrank_eq_of_basis {B : Type*} [AddCommGroup B] [Module ℚ B] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) ℚ B) : Module.finrank ℚ B = d + 1 := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- **THE SUPPLY OPERATOR'S CONTENT LINE.**  The strict successor fold of the
chart basis (`GSTPersistentHilbertReturn.successorFold d b b.coord`, the
operator of C-2's supply conjunct) is ZERO exactly at the finrank-`1` chart:
at `d = 0` the fold's dite branch is false at the unique index
(`GSTFiniteLineShiftSupply.fold_zero_eq`), and at `d ≥ 1` the fold moves the
first basis vector to the second (`GSTFiniteLineShiftSupply.fold_apply_first`)
— a NONZERO operator, since basis vectors never vanish.  THE SEPARATION
SPLIT: the supply face's operator content lives entirely at the higher-rank
charts. -/
theorem supplyFold_eq_zero_iff_finrank_one {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (d : Nat)
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    GSTPersistentHilbertReturn.successorFold d b b.coord = 0 ↔
      Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1 := by
  constructor
  · intro h0
    have hd : d = 0 := by
      by_contra hd0
      have hge : 1 ≤ d := by omega
      have hfirst := GSTFiniteLineShiftSupply.fold_apply_first hge b
      rw [h0, LinearMap.zero_apply] at hfirst
      exact basis_apply_ne_zero b ⟨1, by omega⟩ hfirst.symm
    have hrank := finrank_eq_of_basis b
    omega
  · intro hrank
    have hcard := finrank_eq_of_basis b
    have hd : d = 0 := by omega
    subst hd
    exact GSTFiniteLineShiftSupply.fold_zero_eq b

/-- **THE CONSTRUCTION BRANCH AT THE C-2 SUPPLY FACE.**  At every
basis-carrying chart, either the chart is monogenic (`d = 0`) and the supply
conjunct of the wave-12 collapse holds UNCONDITIONALLY — the zero fold lies
in every realized-letter span (`GSTAmbientSuccessorFoldSupply.
successorFold_rank_one_mem_span`, the first proved supply-membership theorem
of the corpus) — or the chart is higher-rank (`1 ≤ d`) and the supply
operator is NONZERO: the realized letters must span real operator content.
The C-2 supply face is discharged free exactly on the monogenic side of the
separation and owed exactly on the higher-rank side — the same side where
§1-§3 force every nonzero nilpotent (the defect, the front) to live. -/
theorem c2_supply_branch {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} (d : Nat)
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    (d = 0 ∧ GSTPersistentHilbertReturn.successorFold d b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) ∨
    (1 ≤ d ∧ GSTPersistentHilbertReturn.successorFold d b b.coord ≠ 0) := by
  by_cases hd : d = 0
  · subst hd
    exact Or.inl ⟨rfl,
      GSTAmbientSuccessorFoldSupply.successorFold_rank_one_mem_span b⟩
  · refine Or.inr ⟨by omega, ?_⟩
    intro h0
    have hfr := (supplyFold_eq_zero_iff_finrank_one d b).mp h0
    have hcard := finrank_eq_of_basis b
    omega

/-- **THE C-2 DISCHARGE AT A MONOGENIC CHART REDUCES TO THE HODGE FACE.**
At a finrank-`1` chart the supply conjunct of the collapse is free (the green
rank-one supply), so the full live-chart configuration of gate C-2 follows
from the chart-level Hodge statement ALONE — through
`GSTLiveChartCollapse.liveCapacityChart_iff` (C-2's exact content = supply ∧
chart-Hodge, `GSTLiveChartCollapse.lean:147-155`).  The monogenic branch of
the construction feeds the C-2 discharge: no letters are owed, no defect
route exists (§1), and the chart-Hodge face carries the gate. -/
theorem c2_live_of_finrank_one_chartHodge {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (b : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber V H p))
    (hHC : ChartHodgeStatement V H p) :
    LiveCapacityChart V H p :=
  (GSTLiveChartCollapse.liveCapacityChart_iff V H p).mpr
    ⟨0, b, GSTAmbientSuccessorFoldSupply.successorFold_rank_one_mem_span b, hHC⟩

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law) -/

/-!
* **P1 — the `show`-defeq unfolds of §1.**  `finrank_eq_one_iff_of_nonzero'`
  hands the generator multiple in the orientation `∃ c, c • v = w` (the CI
  scar `GSTG0DebtPn.lean:186-188`); if the `.mp` application fails to
  elaborate at the pinned vintage, preface `refine (finrank_eq_one_iff_of_
  nonzero' v hv).mp hfr1 w` per state.  Fallback for the `hc₀.symm` base of
  the iterate induction: `show E v = c₀ • v; exact hc₀.symm`.
* **P2 — the `simpa`-free transport of §1 is none: every step is a named
  rewrite.**  If `rw [hiterN] at h1` misfires, replace with
  `have hnil : (c₀ ^ n) • v = 0 := by rw [← hiterN]; exact h1`.
* **P3 — `defectOperator_unit_ne_zero`.**  The `dif_pos hc0` rewrite depends
  on the dite condition `((⟨0, by omega⟩ : Fin s.holes) : ℕ) + 1 < s.holes`
  elaborating as `Fin.val ⟨0, by omega⟩ + 1 < s.holes` (the form `hc0` is stated
  in).  If it misfires, replace the two lines with `split_ifs with hh` after
  the apply-rewrite: positive branch `· simp`; negative branch
  `· exact absurd hh hc0` (the hypothesis arrives in the dite's own
  spelling).  If the closing `rw [..., Pi.zero_apply]` chain misfires on the
  double application, replace with `rw [h] at hval; simp at hval`
  (LinearMap.zero_apply and Pi.zero_apply are both simp lemmas;
  `zero_ne_one` closes what `simp` leaves).
* **P4 — `finrank_holeCoordinates`.**  `change` unfolds the `HoleCoordinates`
  abbrev (reducible).  If `rw [Module.finrank_pi]` misfires on the implicit
  `Fintype (Fin s.holes)` argument, replace the body with
  `simpa [Module.finrank_pi]` over the same `change` (the green idiom of
  `GSTOwnerExoticNHole.lean:63-65`).
* **P5 — the `FiniteDimensional ℚ (Fin s.holes → ℚ)` synthesis** at the
  `defectOperator_eq_zero_of_holes_le_one` application of §1 (the separation
  theorem's instance binder, instantiated at the owner's chart fiber).  The
  finite-pi-over-ℚ instance is standard; if the pin's synthesis fails, add
  `[FiniteDimensional ℚ (GSTNCohomologyV3.HoleCoordinates s)]` as an instance
  binder to `defectOperator_eq_zero_of_holes_le_one`,
  `defectOperator_eq_zero_of_holes_eq_one` and
  `holes_ge_two_of_defectOperator_ne_zero` (the W6-E module's own P3
  precedent: `GSTExoticDefectOperator.lean:403-404` binds the same instance
  rather than trusting synthesis).
* **P6 — the projection-on-instance defeqs of §3** (the projections
  `GSTExoticDefectOperator.defectOperator_cardinalWaveDefect` `.waveIndex` and
  `.defect`): every one of them is
  bridged by a NAMED landed lemma (`defect_waveIndex_apply` is `rfl`;
  `defectOperator_nilpotent` mirrors the landed `defect_nilpotent`'s own
  application of `defect_nilpotent_of_bounded_index`,
  `GSTExoticDefectOperator.lean:211-215`).  If the kernel rejects the
  projection unfolds, route `defect_waveIndex_le_channelCount`'s statement
  through `GSTExoticDefectOperator.defect_waveIndex_apply` as a `show` and
  keep the rest unchanged — no statement changes.
* **P7 — the `Fin (0+1)` vs `Fin 1` defeq crossings of §5** (the green
  supply row is stated at `Fin 1`; the collapse's basis slot at `n = 0` is
  `Fin (0+1)`).  The exact crossing is green in the corpus
  (`GSTAmbientRankOneClosure.lean:161-164` feeds `singletonBasis`'s `Fin 1`
  basis into the `n := 0` slot).  If unification fails at the pin, preface
  `have hb1 : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber V H p) := b` and
  feed `hb1`.
* **P8 — `supplyFold_eq_zero_iff_finrank_one`'s `omega`** closes
  `Module.finrank ℚ (ClassicalHodgeFiber V H p) = d + 1` against
  `finrank = 1` + `d = 0`: `omega` treats the finrank term as an atom; the
  two hypotheses close it linearly.  If the atom pairing fails, replace with
  `rw [finrank_eq_of_basis b] at *` then `omega`.
-/

/-! ## Receipts
`#check` + `#print axioms` for the delivered declarations.  Printed by
`lake build` (comparator gate).  The axiom set must be the standard Mathlib
triad (`propext`, `Quot.sound`, `Classical.choice`) — any `sorryAx` here
means this module's proofs are broken. -/

#check @GSTMonogenicSeparation.ConstructedDefectFront
#check @GSTMonogenicSeparation.constructedDefectFront_defect
#check @GSTMonogenicSeparation.pow_eq_zero_of_rat
#check @GSTMonogenicSeparation.nilpotent_eq_zero_of_finrank_le_one
#check @GSTMonogenicSeparation.nilpotent_eq_zero_of_finrank_eq_one
#check @GSTMonogenicSeparation.nilpotent_ne_zero_forces_finrank_ge_two
#check @GSTMonogenicSeparation.cardinalWaveDefect_eq_zero_of_finrank_le_one
#check @GSTMonogenicSeparation.cardinalWaveDefect_eq_zero_of_finrank_eq_one
#check @GSTMonogenicSeparation.constructedDefectFront_forces_higher_rank
#check @GSTMonogenicSeparation.defect_waveIndex_le_channelCount
#check @GSTMonogenicSeparation.defectOperator_nilpotent
#check @GSTMonogenicSeparation.finrank_holeCoordinates
#check @GSTMonogenicSeparation.defectOperator_eq_zero_of_holes_le_one
#check @GSTMonogenicSeparation.defectOperator_eq_zero_of_holes_eq_one
#check @GSTMonogenicSeparation.holes_ge_two_of_defectOperator_ne_zero
#check @GSTMonogenicSeparation.defectOperator_unit_ne_zero
#check @GSTMonogenicSeparation.constructedDefectFront_of_twoHoleChart
#check @GSTMonogenicSeparation.monogenic_free_stratum
#check @GSTMonogenicSeparation.construction_branch
#check @GSTMonogenicSeparation.basis_apply_ne_zero
#check @GSTMonogenicSeparation.finrank_eq_of_basis
#check @GSTMonogenicSeparation.supplyFold_eq_zero_iff_finrank_one
#check @GSTMonogenicSeparation.c2_supply_branch
#check @GSTMonogenicSeparation.c2_live_of_finrank_one_chartHodge

#print axioms GSTMonogenicSeparation.pow_eq_zero_of_rat
#print axioms GSTMonogenicSeparation.nilpotent_eq_zero_of_finrank_le_one
#print axioms GSTMonogenicSeparation.nilpotent_eq_zero_of_finrank_eq_one
#print axioms GSTMonogenicSeparation.nilpotent_ne_zero_forces_finrank_ge_two
#print axioms GSTMonogenicSeparation.cardinalWaveDefect_eq_zero_of_finrank_le_one
#print axioms GSTMonogenicSeparation.cardinalWaveDefect_eq_zero_of_finrank_eq_one
#print axioms GSTMonogenicSeparation.constructedDefectFront_forces_higher_rank
#print axioms GSTMonogenicSeparation.defect_waveIndex_le_channelCount
#print axioms GSTMonogenicSeparation.defectOperator_nilpotent
#print axioms GSTMonogenicSeparation.finrank_holeCoordinates
#print axioms GSTMonogenicSeparation.defectOperator_eq_zero_of_holes_le_one
#print axioms GSTMonogenicSeparation.defectOperator_eq_zero_of_holes_eq_one
#print axioms GSTMonogenicSeparation.holes_ge_two_of_defectOperator_ne_zero
#print axioms GSTMonogenicSeparation.defectOperator_unit_ne_zero
#print axioms GSTMonogenicSeparation.constructedDefectFront_of_twoHoleChart
#print axioms GSTMonogenicSeparation.monogenic_free_stratum
#print axioms GSTMonogenicSeparation.construction_branch
#print axioms GSTMonogenicSeparation.basis_apply_ne_zero
#print axioms GSTMonogenicSeparation.finrank_eq_of_basis
#print axioms GSTMonogenicSeparation.supplyFold_eq_zero_iff_finrank_one
#print axioms GSTMonogenicSeparation.c2_supply_branch
#print axioms GSTMonogenicSeparation.c2_live_of_finrank_one_chartHodge

end GSTMonogenicSeparation

end -- noncomputable section

/-!
MODULE STATUS (Strike G6-4 — the monogenic/higher-rank separation).

Delivered: the separation theorem (`nilpotent_eq_zero_of_finrank_le_one` and
its finrank-`1` twin — every nilpotent operator is zero at a monogenic chart —
plus the higher-rank forcing `nilpotent_ne_zero_forces_finrank_ge_two`), the
wave-defect reading (`cardinalWaveDefect_eq_zero_of_finrank_le_one` /
`_eq_one`, nilpotence through `defect_nilpotent_of_bounded_index`), the
landed-δ reading (the χ-free channel-count nilpotence
`defectOperator_nilpotent`, the separation fired on δ at
`defectOperator_eq_zero_of_holes_le_one` / `_eq_one`, the two-channel
inhabitance `defectOperator_unit_ne_zero`, the front fired by δ itself at
`constructedDefectFront_of_twoHoleChart`), the construction branch (the free
monogenic stratum `monogenic_free_stratum` + the global dichotomy
`construction_branch`), and the branch feeding the C-2 discharge (the supply
operator's content line `supplyFold_eq_zero_iff_finrank_one`, the supply-face
dichotomy `c2_supply_branch`, and `c2_live_of_finrank_one_chartHodge` — the
C-2 gate at a monogenic chart reduced to the chart-Hodge face through the
wave-12 collapse and the green free rank-one supply).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms, ZERO
`native_decide`; the expected receipt of every `#print axioms` above is the
campaign's standard three-entry set `[propext, Classical.choice, Quot.sound]`.
The designated CI repair points (P1–P8) live above.
-/
