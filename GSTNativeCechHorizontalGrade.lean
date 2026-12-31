import GSTNativeDependentCechGrade
open scoped BigOperators
noncomputable section
namespace GSTNativeCechHorizontalGrade
open GSTNativeOrderedCechChains GSTNativeDependentCechLabels GSTNativeDependentCechGrade
variable {I:Type*}

theorem bd0_grade (w:List I) : Homog (w.length-1) (bd0 w) := by
  classical
  induction w with
  | nil => simp [bd0,Homog]
  | cons a w ih =>
    cases w with
    | nil =>
      intro l hl
      simp only [bd0,map_zero,sub_zero] 
      exact Finsupp.single_eq_of_ne (fun h=>hl (by subst l; simp))
    | cons b t =>
      intro l hl
      have hs : Finsupp.single (b::t) (1:ℚ) l=0 := Finsupp.single_eq_of_ne (fun h=>hl (by subst l; simp))
      have hp := prepend_grade a ih
      change (Finsupp.single (b::t) (1:ℚ) - prepend a (bd0 (b::t))) l=0
      rw [Finsupp.sub_apply,hs,hp l (by simpa using hl),sub_zero]

theorem step_square {S:Type*} (J:S→Type*) : (step J).comp (step J)=0 := by
  apply band_ext J
  rintro ⟨s,w⟩
  change step J (step J (Finsupp.single ⟨s,w⟩ 1))=0
  rw [step_unit]
  have hh := LinearMap.congr_fun (GSTNativeDependentCechFace.step_inject J s) (bd0 w)
  change step J (inject J s (bd0 w))=inject J s (bd (bd0 w)) at hh
  change step J (inject J s (bd0 w))=0
  rw [hh,bd_bd0,map_zero]

theorem inject_grade {S:Type*} (J:S→Type*) (s:S) (r:ℕ) (x:OC (J s)) (hx:Homog r x) :
    inject J s x ∈ grade J r := by
  classical
  rw [grade,Finsupp.mem_supported']
  intro p hp
  change Finsupp.mapDomain (fun w:List (J s)=> (⟨s,w⟩ : Σ s:S,List (J s))) x p=0
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨w,hw,rfl⟩
  exact (Finsupp.mem_support_iff.mp hw) (hx w (by simpa using hp))

theorem step_lowers {S:Type*} (J:S→Type*) (r:ℕ) :
    grade J (r+1)≤(grade J r).comap (step J) := by
  classical
  unfold grade
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s,w⟩,hw,rfl⟩
  change step J (Finsupp.single ⟨s,w⟩ 1)∈grade J r
  rw [step_unit]
  change inject J s (bd0 w)∈grade J r
  apply inject_grade
  have hh := bd0_grade w
  change w.length=r+1 at hw
  rwa [hw,Nat.add_sub_cancel] at hh

#print axioms bd0_grade
#print axioms step_square
#print axioms step_lowers
end GSTNativeCechHorizontalGrade
