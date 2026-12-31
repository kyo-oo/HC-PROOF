import GSTNativeTopologicalContained
import GSTNativeCechTrueIntersection
open CategoryTheory Simplicial SSet
noncomputable section
namespace GSTNativeTopologicalCechIntersection
open GSTNativeTopologicalContained GSTNativeCechTrueIntersection
variable (X:TopCat.{0}) {L:Type}

def inter (V:L→Set X) (l:List L) : Set X := {x | ∀ i∈l,x∈V i}

theorem inter_isOpen (V:L→Set X) (hV:∀ i,IsOpen (V i)) (l:List L) :
  IsOpen (inter X V l) := by
  induction l with
  | nil => simpa [inter] using (isOpen_univ:IsOpen (Set.univ:Set X))
  | cons i l ih =>
    have he:inter X V (i::l)=V i∩inter X V l := by ext x; simp [inter]
    rw [he]
    exact (hV i).inter ih

theorem inter_subset (V:L→Set X) (l:List L) (i:L) (hi:i∈l):
    inter X V l⊆V i := fun _ h=>h i hi

theorem tuple_intersection (V:L→Set X) (l:List L) (hl:l≠[]) :
    tupleIntersection (fun i=>inside X (V i)) l=inside X (inter X V l) := by
  apply le_antisymm
  · intro a σ h w i hi
    exact h.2 i hi w
  · intro a σ h
    refine ⟨?_,fun i hi w=>h w i hi⟩
    cases l with
    | nil => contradiction
    | cons i l => exact ⟨i,fun w=>h w i (by simp)⟩

theorem complement_intersection (V:L→Set X) (D:Set X) (l:List L) (hl:l≠[]) :
    tupleIntersection (fun i=>inside X (V i)) l ⊓ inside X Dᶜ =
      inside X (inter X V l \ D) := by
  rw [tuple_intersection X V l hl]
  apply le_antisymm
  · intro a σ h w
    exact ⟨h.1 w,h.2 w⟩
  · intro a σ h
    exact ⟨fun w=>(h w).1,fun w=>(h w).2⟩

#print axioms tuple_intersection
#print axioms complement_intersection
end GSTNativeTopologicalCechIntersection
