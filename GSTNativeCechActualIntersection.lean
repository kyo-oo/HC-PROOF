import GSTNativeCechTrueIntersection
import GSTNativeFiniteLocalRelativeFill
open CategoryTheory Simplicial SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder GSTNativeSafeSimplicialSubcomplex
open GSTNativeCechTrueIntersection GSTNativeFiniteLocalRelativeFill
noncomputable section
namespace GSTNativeCechActualIntersection
variable {T L : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m : ℕ}

def intersection (V : L → Set (T × (Fin m → ℝ))) (l : List L) :
    Set (T × (Fin m → ℝ)) := {x | ∀ i ∈ l, x ∈ V i}

theorem intersection_cons (V : L → Set (T × (Fin m → ℝ))) (a : L) (l : List L) :
    intersection V (a::l) = V a ∩ intersection V l := by
  ext x
  simp [intersection]

theorem intersection_isOpen (V : L → Set (T × (Fin m → ℝ))) (hV : ∀ i, IsOpen (V i)) (l : List L) :
    IsOpen (intersection V l) := by
  induction l with
  | nil => simpa [intersection] using (isOpen_univ : IsOpen (Set.univ : Set (T × (Fin m → ℝ))))
  | cons a l ih => rw [intersection_cons]; exact (hV a).inter ih

theorem actual_intersection (V : L → Set (T × (Fin m → ℝ))) (l : List L) (hl : l ≠ []) :
    tupleIntersection (fun i => contained (V i)) l = contained (intersection V l) := by
  apply le_antisymm
  · intro a x hx
    change ∀ w, read x w ∈ intersection V l
    intro w i hi
    exact hx.2 i hi w
  · intro a x hx
    change ∀ w, read x w ∈ intersection V l at hx
    change (∃ i, x ∈ (contained (V i)).obj a) ∧ (∀ i ∈ l, x ∈ (contained (V i)).obj a)
    refine ⟨?_, fun i hi w => hx w i hi⟩
    cases l with
    | nil => contradiction
    | cons i l => exact ⟨i, fun w => hx w i (by simp)⟩

theorem actual_complement_intersection (V : L → Set (T × (Fin m → ℝ))) (V₀ : Set (T × (Fin m → ℝ)))
    (hV : ∀ i, V i ⊆ V₀) (l : List L) (hl : l ≠ []) :
    tupleIntersection (fun i => contained (V i)) l ⊓ contained (complement V₀) =
      contained (complement (intersection V l)) := by
  rw [actual_intersection V l hl]
  apply le_antisymm
  · intro a x hx
    change ∀ w, read x w ∈ complement (intersection V l)
    intro w
    exact ⟨hx.1 w, (hx.2 w).2⟩
  · intro a x hx
    change ∀ w, read x w ∈ complement (intersection V l) at hx
    change (∀ w, read x w ∈ intersection V l) ∧ (∀ w, read x w ∈ complement V₀)
    refine ⟨fun w => (hx w).1, fun w => ⟨?_, (hx w).2⟩⟩
    cases l with
    | nil => contradiction
    | cons i l => exact hV i ((hx w).1 i (by simp))

#print axioms intersection_isOpen
#print axioms actual_intersection
#print axioms actual_complement_intersection
end GSTNativeCechActualIntersection
