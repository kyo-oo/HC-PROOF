import GSTNativeSurviveBoundaryCollision
import GSTU2DAtomicBridge

/-! Actual mixed-rectangle law applied to the unbounded identical-boundary
native SURVIVE family. No original-X class identification is asserted. -/
namespace GSTNativeMixedSurviveRectangle
open GSTNativeSurviveBoundaryCollision GSTCanonicalSevenAxisBridge
open GST2DMixedEmergence GSTU2DAtomicBridge
open scoped BigOperators

theorem window_sum (R p n : Nat) :
    window R p n = ∑ i ∈ Finset.range n, (3:Int)^i * cell R (p+i) := by
  induction n generalizing p with
  | zero => simp [window]
  | succ n ih =>
    rw [window, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.add_zero, pow_succ']
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_assoc, Nat.add_comm i 1, ← Nat.add_assoc]
    ring

def C (R t p : Nat) := carry4 (4^t*R) p
def D (R t p : Nat) := digit3 (4^t*R) p

theorem cell_exact (R t p : Nat) :
    C R t p < 4 ∧ D R t p < 3 ∧
      outDigit (C R t p) (D R t p) = D R (t+1) p ∧
      nextCarry (C R t p) (D R t p) = C R t (p+1) := by
  refine ⟨vertex_carry_lt_four R t p, vertex_digit_lt_three R t p, ?_, ?_⟩
  · unfold C D
    rw [pow_succ', mul_assoc, digit3_mul_four_exact]
  · exact (carry4_forward_exact (4^t*R) p).symm

def mixed (R K : Nat) : Int :=
  ∑ p ∈ Finset.range K, (3:Int)^p * mixedDensity (C R 0 p) (D R 0 p)

def boundary (R K : Nat) : Int :=
  (∑ p ∈ Finset.range K, (3:Int)^p *
    (infoPotential (D R 1 p)-infoPotential (D R 0 p))) +
    7*(carryPotential (C R 0 0) - (3:Int)^K*carryPotential (C R 0 K))

theorem actual_source (R K : Nat) :
    mixed R K - boundary R K = 56*window R 0 K := by
  have h := weighted_mixed_rectangle_source_extraction (fun _ => 1) (C R) (D R) 1 K
    (fun t p _ _ => cell_exact R t p)
  simp only [Finset.range_one, Finset.sum_singleton, one_mul] at h
  unfold mixed boundary
  rw [sub_add_eq_sub_sub, h]
  congr 1
  rw [window_sum]
  simp [cell,C,D]

theorem equal_boundaries (bs cs : List Bool) (hl : bs.length=cs.length) :
    boundary (energy bs) (6*bs.length)=boundary (energy cs) (6*cs.length) := by
  have hb := all_outer_carry bs
  have hc := all_outer_carry cs
  have hb2 : carry4 (energy bs) (6*cs.length) = 0 := by rw [← hl]; exact hb.2
  unfold boundary C D
  simp only [pow_zero, pow_one, one_mul, hb.1, hb2, hc.1, hc.2, hl]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have h1 := all_masks bs cs hl 1 p (by decide)
  have h0 := all_masks bs cs hl 0 p (by decide)
  simp only [pow_one] at h1
  simp only [pow_zero, one_mul] at h0
  rw [h1,h0]

theorem mixed_sources_distinct (bs cs : List Bool) (hl : bs.length=cs.length) (hne : bs≠cs) :
    mixed (energy bs) (6*bs.length) ≠ mixed (energy cs) (6*cs.length) := by
  intro he
  have hb := actual_source (energy bs) (6*bs.length)
  have hc := actual_source (energy cs) (6*cs.length)
  rw [he, equal_boundaries bs cs hl] at hb
  exact source_distinct bs cs hl hne
    (Int.eq_of_mul_eq_mul_left (by decide : (56:Int) ≠ 0) (hb.symm.trans hc))

#print axioms actual_source
#print axioms equal_boundaries
#print axioms mixed_sources_distinct
end GSTNativeMixedSurviveRectangle
