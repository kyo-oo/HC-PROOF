import GSTNativeDependentCechGrade
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeActualCechFaces
open GSTNativeDependentCechLabels GSTNativeDependentCechFace GSTNativeDependentCechGrade
variable {X:SSet.{0}} {L:Type*} (U:L→X.Subcomplex) (W:X.Subcomplex)

def survivors (n:ℕ) := {x:X _⦋n⦌ // (∃i,x∈(U i).obj (Opposite.op ⦋n⦌)) ∧ x∉W.obj (Opposite.op ⦋n⦌)}
def labels {n:ℕ} (x:survivors U W n) := {i:L // x.val∈(U i).obj (Opposite.op ⦋n⦌)}

def surviving_face {n:ℕ} (i:Fin (n+2)) (x:survivors U W (n+1)) :
    Prop := X.δ i x.val∉W.obj (Opposite.op ⦋n⦌)

def target {n:ℕ} (i:Fin (n+2)) (x:survivors U W (n+1))
    (h:surviving_face U W i x) : survivors U W n :=
  ⟨X.δ i x.val,⟨by
    obtain ⟨l,hl⟩:=x.property.1
    exact ⟨l,(U l).map (SimplexCategory.δ i).op hl⟩,h⟩⟩

def face_labels {n:ℕ} (i:Fin (n+2)) (x:survivors U W (n+1))
    (h:surviving_face U W i x) (l:labels U W x) : labels U W (target U W i x h) :=
  ⟨l.val,(U l.val).map (SimplexCategory.δ i).op l.property⟩

def actualFace {n:ℕ} (i:Fin (n+2)) :
    Band (@labels X L U W (n+1))→ₗ[ℚ] Band (@labels X L U W n) :=
  face _ _ (surviving_face U W i) (target U W i) (face_labels U W i)

theorem actual_face_commutes {n:ℕ} (i:Fin (n+2)) :
    (actualFace U W i).comp (step (@labels X L U W (n+1))) =
    (step (@labels X L U W n)).comp (actualFace U W i) :=
  face_commutes _ _ (surviving_face U W i) (target U W i) (face_labels U W i)

theorem actual_face_grade {n:ℕ} (i:Fin (n+2)) (r:ℕ) :
    grade (@labels X L U W (n+1)) r ≤ (grade (@labels X L U W n) r).comap (actualFace U W i) :=
  face_preserves _ _ (surviving_face U W i) (target U W i) (face_labels U W i) r

def vertical (n:ℕ) : Band (@labels X L U W (n+1))→ₗ[ℚ] Band (@labels X L U W n) :=
  ∑ i:Fin (n+2), (-1:ℚ)^i.val • actualFace U W i

theorem vertical_commutes (n:ℕ) :
    (vertical U W n).comp (step (@labels X L U W (n+1))) =
    (step (@labels X L U W n)).comp (vertical U W n) := by
  apply LinearMap.ext
  intro x
  unfold vertical
  simp only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show actualFace U W i (step (@labels X L U W (n+1)) x)=
      step (@labels X L U W n) (actualFace U W i x) from LinearMap.congr_fun (actual_face_commutes U W i) x]

#print axioms actual_face_commutes
#print axioms actual_face_grade
#print axioms vertical_commutes
end GSTNativeActualCechFaces
