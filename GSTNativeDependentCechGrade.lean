import GSTNativeDependentCechFace
import Mathlib.LinearAlgebra.Finsupp.Supported
open scoped BigOperators
noncomputable section
namespace GSTNativeDependentCechGrade
open GSTNativeOrderedCechChains GSTNativeDependentCechLabels
variable {S:Type*} (I:S→Type*)

def grade (r:ℕ) : Submodule ℚ (Band I) :=
  Finsupp.supported ℚ ℚ {p : Σ s,List (I s) | p.2.length=r}

theorem prepend_raises (choose:∀ s,I s) (r:ℕ) :
    grade I r≤(grade I (r+1)).comap (addLabel I choose) := by
  classical
  unfold grade
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s,w⟩,hw,rfl⟩
  change addLabel I choose (Finsupp.single ⟨s,w⟩ 1)∈Finsupp.supported ℚ ℚ _
  rw [addLabel_unit]
  apply Finsupp.single_mem_supported
  exact congrArg (fun x:ℕ=>x+1) hw

theorem grade_step_exact (choose:∀ s,I s) (r:ℕ) (x:Band I) (hx:x∈grade I r)
    (hcycle:step I x=0) :
    ∃ y∈grade I (r+1),step I y=x := by
  have h := LinearMap.congr_fun (dependent_contracts I choose) x
  change step I (addLabel I choose x)+addLabel I choose (step I x)=x at h
  refine ⟨addLabel I choose x,prepend_raises I choose r hx,?_⟩
  simpa [hcycle] using h

/-- A true born face keeps its ordered list grade; a complement face is
zero. This is the graded vertical receipt for the actual dependent bank. -/
theorem face_preserves {T:Type*} (J:T→Type*) (ok:S→Prop) (target:∀s,ok s→T) (labels:∀s h,I s→J (target s h))
    (r:ℕ) : grade I r≤(grade J r).comap (GSTNativeDependentCechFace.face I J ok target labels) := by
  classical
  unfold grade
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s,w⟩,hw,rfl⟩
  change GSTNativeDependentCechFace.face I J ok target labels (Finsupp.single ⟨s,w⟩ 1) ∈ Finsupp.supported ℚ ℚ _
  rw [GSTNativeDependentCechFace.face_unit]
  by_cases h:ok s
  · simp only [GSTNativeDependentCechFace.face0,dif_pos h]
    apply Finsupp.single_mem_supported
    simpa only [Set.mem_setOf_eq,List.length_map] using hw
  · simp [GSTNativeDependentCechFace.face0,h]

#print axioms grade_step_exact
#print axioms face_preserves
end GSTNativeDependentCechGrade
