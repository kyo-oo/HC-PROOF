import GSTNativeCechRelabel
import GSTNativeDependentCechLabels
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace GSTNativeDependentCechFace
open GSTNativeOrderedCechChains GSTNativeDependentCechLabels GSTNativeCechRelabel
variable {S T:Type*} (I:S→Type*) (J:T→Type*)

def face0 (ok:S→Prop) (target:∀ s,ok s→T) (labels:∀ s h,I s→J (target s h))
    (p:Σ s,List (I s)) : Band J := by
  classical
  exact if h:ok p.1 then Finsupp.single ⟨target p.1 h,p.2.map (labels p.1 h)⟩ 1 else 0

def face (ok:S→Prop) (target:∀ s,ok s→T) (labels:∀ s h,I s→J (target s h)) : Band I→ₗ[ℚ] Band J :=
  Finsupp.llift _ ℚ ℚ _ (face0 I J ok target labels)

@[simp] theorem face_unit (ok:S→Prop) (target:∀ s,ok s→T) (labels:∀ s h,I s→J (target s h))
    (p:Σ s,List (I s)) : face I J ok target labels (Finsupp.single p 1)=face0 I J ok target labels p := by
  classical
  simp [face]

theorem step_inject (s:S) : (step I).comp (inject I s)=(inject I s).comp bd := by
  apply unit_ext
  intro w
  simp [LinearMap.comp_apply,step0]

theorem face_inject (ok:S→Prop) (target:∀ s,ok s→T) (labels:∀ s h,I s→J (target s h)) (s:S) :
    (face I J ok target labels).comp (inject I s)=
    if h:ok s then (inject J (target s h)).comp (relabel (labels s h)) else 0 := by
  classical
  by_cases h:ok s
  · rw [dif_pos h]
    apply unit_ext
    intro w
    simp [LinearMap.comp_apply,face0,h]
  · rw [dif_neg h]
    apply unit_ext
    intro w
    simp [LinearMap.comp_apply,face0,h]

theorem face_commutes (ok:S→Prop) (target:∀ s,ok s→T) (labels:∀ s h,I s→J (target s h)) :
    (face I J ok target labels).comp (step I)=(step J).comp (face I J ok target labels) := by
  classical
  apply band_ext I
  rintro ⟨s,w⟩
  change face I J ok target labels (step I (Finsupp.single ⟨s,w⟩ 1)) =
    step J (face I J ok target labels (Finsupp.single ⟨s,w⟩ 1))
  rw [step_unit,face_unit]
  change face I J ok target labels (inject I s (bd0 w))=step J (face0 I J ok target labels ⟨s,w⟩)
  have h := LinearMap.congr_fun (face_inject I J ok target labels s) (bd0 w)
  change face I J ok target labels (inject I s (bd0 w))=_ at h
  rw [h]
  by_cases hs:ok s
  · simp [hs,LinearMap.comp_apply,relabel_bd0,face0,step0]
  · simp [hs,face0]

#print axioms step_inject
#print axioms face_commutes
end GSTNativeDependentCechFace
