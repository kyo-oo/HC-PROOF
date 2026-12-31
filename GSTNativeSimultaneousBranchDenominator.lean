import GSTNativeIntegralBaseDenominator
noncomputable section
namespace GSTNativeSimultaneousBranchDenominator
open scoped BigOperators
variable {A R I : Type*} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R] [Fintype I]
/-- One actual base principal open makes every independently authenticated
integral regular element of a finite native branch bank invertible. -/
theorem common_integral_regular_denominator (d : I → R)
    (hreg : ∀ i x, d i*x=0 → x=0) (hint : ∀ i, IsIntegral A (d i)) :
    ∃ c : A, c ≠ 0 ∧ ∀ i, ∃ s : R, d i*s=algebraMap A R c := by
  classical
  have h : ∀ i, ∃ c : A, ∃ s : R, c ≠ 0 ∧ d i*s=algebraMap A R c := fun i =>
    GSTNativeIntegralBaseDenominator.integral_nonzerodivisor_base (d i) (hreg i) (hint i)
  choose c s hne heq using h
  refine ⟨∏ i,c i, Finset.prod_ne_zero_iff.mpr (fun i _ => hne i), ?_⟩
  intro i
  refine ⟨s i * algebraMap A R (∏ j ∈ Finset.univ.erase i,c j), ?_⟩
  rw [←mul_assoc,heq,←map_mul,Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

theorem common_base_open_units {S : Type*} [CommRing S] (f : R →+* S)
    (d : I → R) (c : A) (w : S)
    (hw : f (algebraMap A R c)*w=1)
    (h : ∀ i,∃ s : R,d i*s=algebraMap A R c) : ∀ i, IsUnit (f (d i)) := by
  intro i
  obtain ⟨s,hs⟩ := h i
  apply isUnit_iff_exists_inv.mpr
  exact ⟨f s*w,by rw [← mul_assoc,← map_mul,hs,hw]⟩
#print axioms common_integral_regular_denominator
#print axioms common_base_open_units
end GSTNativeSimultaneousBranchDenominator
