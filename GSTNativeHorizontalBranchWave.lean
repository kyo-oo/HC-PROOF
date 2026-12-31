import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
noncomputable section
namespace GSTNativeHorizontalBranchWave
open scoped BigOperators
variable {K R M : Type*} [CommRing K] [CommRing R] [Algebra K R]
 [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
theorem derivation_idempotent_zero (D : Derivation K R M) (e : R) (he : e*e=e) : D e=0 := by
  have h : D e = e • D e + e • D e := by simpa only [he] using D.leibniz e e
  have h2 := congrArg (fun x : M => e • x) h
  rw [smul_add,smul_smul,he] at h2
  have h0 : e • D e = 0 := by
    have h3 : e • D e + 0 = e • D e + e • D e := by simpa only [add_zero] using h2
    exact (add_left_cancel h3).symm
  rw [h,h0,add_zero]

theorem scalar_branch_wave_horizontal {I : Type*} [Fintype I] (D : Derivation K R M)
    (e : I→R) (he : ∀ i,e i*e i=e i) (w : I→K) :
    D (∑ i,w i • e i)=0 := by
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [D.map_smul,derivation_idempotent_zero D (e i) (he i),smul_zero]
#print axioms derivation_idempotent_zero
#print axioms scalar_branch_wave_horizontal
end GSTNativeHorizontalBranchWave
