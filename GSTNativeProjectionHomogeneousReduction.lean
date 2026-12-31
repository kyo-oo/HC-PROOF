import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic
noncomputable section
namespace GSTNativeProjectionHomogeneousReduction
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K ι : Type*} [Field K] [Fintype ι]

theorem homogeneousComponent_mul_right {f g : MvPolynomial σ K} {d k : ℕ}
 (hf : f.IsHomogeneous d) (hdk : d≤k) :
 homogeneousComponent k (g*f) = homogeneousComponent (k-d) g * f := by
  have h := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (𝒜 := homogeneousSubmodule σ K) (a:=g) (b:=f) (i:=d) (n:=k) hf hdk
  simpa only [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply] using h

/-- Degree-exact coefficient extraction from an actual homogeneous ideal.
No heterogeneous expression is passed off as a smaller degree. -/
theorem homogeneous_ideal_reduction (I : Ideal (MvPolynomial σ K))
 (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
 (F : ι → MvPolynomial σ K) {d k : ℕ} (hF : ∀ j,(F j).IsHomogeneous d)
 (hdk : d≤k) (p : MvPolynomial σ K) (hp : p.IsHomogeneous k)
 (hm : p∈ I ⊔ Ideal.span (Set.range F)) :
 ∃ r∈I, ∃ a : ι → MvPolynomial σ K,
   r.IsHomogeneous k ∧ (∀ j,(a j).IsHomogeneous (k-d)) ∧
   r + ∑ j,a j*F j = p := by
  classical
  obtain ⟨r,hr,y,hy,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
  have hEq : r + ∑ j,a j*F j = p := by rw [ha,he]
  refine ⟨homogeneousComponent k r, homogeneousComponent_mem_of_mem hI hr k,
    fun j => homogeneousComponent (k-d) (a j), homogeneousComponent_isHomogeneous k r,
    fun j => homogeneousComponent_isHomogeneous (k-d) (a j),?_⟩
  calc
    _ = homogeneousComponent k (r + ∑ j,a j*F j) := by
      rw [map_add,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact (homogeneousComponent_mul_right (g:=a j) (hF j) hdk).symm
    _ = p := by rw [hEq,homogeneousComponent_eq_self hp]
#print axioms homogeneousComponent_mul_right
#print axioms homogeneous_ideal_reduction
end GSTNativeProjectionHomogeneousReduction
