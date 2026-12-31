import GSTNativeSheetWaveRectification
import Mathlib.Tactic
noncomputable section
namespace GSTNativeAlignedBranchPhaseWave
open scoped BigOperators
variable {T E P B C : Type*} [Fintype T] [DecidableEq T]
  [Fintype E] [DecidableEq E] [Fintype P]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
def phaseTotal (a : T → P → ℚ) (t : T) : ℚ := ∑ p, a t p
def weightedBank {M : Type*} [AddCommGroup M] [Module ℚ M]
    (a : T → P → ℚ) (v : T → P → M) : M := ∑ t, ∑ p, a t p • v t p
theorem phase_bank_local (d : B →ₗ[ℚ] C) (wave : T → P → B)
    (l r : E → T) (seam : E → C) (start finish : T → P → C)
    (hcell : ∀ t p, d (wave t p) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t p - finish t p)
    (a : T → P → ℚ) (t : T) :
    d (∑ p, a t p • wave t p) =
      phaseTotal a t • (∑ e, if t = l e then seam e else 0) -
      phaseTotal a t • (∑ e, if t = r e then seam e else 0) +
      (∑ p, a t p • start t p) - (∑ p, a t p • finish t p) := by
  classical
  unfold phaseTotal
  simp only [map_sum, map_smul, hcell, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_smul]
theorem boundary_expand (d : B →ₗ[ℚ] C) (wave : T → P → B)
    (l r : E → T) (seam : E → C) (start finish : T → P → C)
    (hcell : ∀ t p, d (wave t p) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t p - finish t p)
    (a : T → P → ℚ) :
    d (weightedBank a wave) =
      (∑ e, (phaseTotal a (l e) - phaseTotal a (r e)) • seam e) +
      weightedBank a start - weightedBank a finish := by
  classical
  unfold weightedBank
  rw [map_sum]
  simp_rw [phase_bank_local d wave l r seam start finish hcell a]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [GSTNativeSheetWaveRectification.side_sum (phaseTotal a) l seam,
    GSTNativeSheetWaveRectification.side_sum (phaseTotal a) r seam]
  simp only [sub_smul, Finset.sum_sub_distrib]
theorem boundary_if_totals_match (d : B →ₗ[ℚ] C) (wave : T → P → B)
    (l r : E → T) (seam : E → C) (start finish : T → P → C)
    (hcell : ∀ t p, d (wave t p) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t p - finish t p)
    (a : T → P → ℚ) (ha : ∀ e, phaseTotal a (l e) = phaseTotal a (r e)) :
    d (weightedBank a wave) = weightedBank a start - weightedBank a finish := by
  rw [boundary_expand d wave l r seam start finish hcell a]
  simp [ha]
theorem boundary_if_zero_bank (d : B →ₗ[ℚ] C) (wave : T → P → B)
    (l r : E → T) (seam : E → C) (start finish : T → P → C)
    (hcell : ∀ t p, d (wave t p) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t p - finish t p)
    (a : T → P → ℚ) (ha : ∀ t, phaseTotal a t = 0) :
    d (weightedBank a wave) = weightedBank a start - weightedBank a finish := by
  apply boundary_if_totals_match d wave l r seam start finish hcell a
  intro e
  rw [ha, ha]
theorem totals_match_of_boundary (d : B →ₗ[ℚ] C) (wave : T → P → B)
    (l r : E → T) (seam : E → C) (start finish : T → P → C)
    (hcell : ∀ t p, d (wave t p) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t p - finish t p)
    (coord : E → C →ₗ[ℚ] ℚ)
    (hcoord : ∀ e e', coord e (seam e') = if e' = e then 1 else 0)
    (a : T → P → ℚ)
    (h : d (weightedBank a wave) = weightedBank a start - weightedBank a finish) :
    ∀ e, phaseTotal a (l e) = phaseTotal a (r e) := by
  classical
  have hh := boundary_expand d wave l r seam start finish hcell a
  rw [h] at hh
  have hz : (∑ e, (phaseTotal a (l e) - phaseTotal a (r e)) • seam e) = 0 := by
    calc
      _ = ((∑ e, (phaseTotal a (l e) - phaseTotal a (r e)) • seam e) +
            weightedBank a start - weightedBank a finish) -
            (weightedBank a start - weightedBank a finish) := by abel
      _ = 0 := by rw [← hh, sub_self]
  intro e
  have he := congrArg (coord e) hz
  simp only [map_sum, map_smul, hcoord, smul_eq_mul, map_zero] at he
  have hf : (∑ e', (phaseTotal a (l e') - phaseTotal a (r e')) *
      (if e' = e then 1 else 0)) = phaseTotal a (l e) - phaseTotal a (r e) := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b hb hne; simp [hne]
    · simp
  rw [hf] at he
  exact sub_eq_zero.mp he
theorem actual_period_conserved (d : B →ₗ[ℚ] C) (wave : T → P → B)
    (l r : E → T) (seam : E → C) (start finish : T → P → C)
    (hcell : ∀ t p, d (wave t p) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t p - finish t p)
    (a : T → P → ℚ) (ha : ∀ e, phaseTotal a (l e) = phaseTotal a (r e))
    (q : C →ₗ[ℚ] ℚ) (hq : ∀ b, q (d b) = 0) :
    q (weightedBank a start) = q (weightedBank a finish) := by
  have hh := congrArg q (boundary_if_totals_match d wave l r seam start finish hcell a ha)
  rw [hq, map_sub] at hh
  exact sub_eq_zero.mp hh.symm
end GSTNativeAlignedBranchPhaseWave
