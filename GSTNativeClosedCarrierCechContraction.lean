import GSTNativeActualComplementIntersection
import GSTNativeDependentCechGrade

/-! Actual finite closed tissue Cech rows: the horizontal contraction
operates on the original singular simplex whose full image is contained
in a carrier. The cover is a SMALL simplex bank, not arbitrary singular
chains on the pointwise union. No openness or invented support labels. -/
noncomputable section
namespace GSTNativeClosedCarrierCechContraction
open CategoryTheory AlgebraicTopology
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration GSTNativeActualComplementIntersection
open GSTNativeDependentCechLabels GSTNativeDependentCechGrade
variable (X : TopCat.{0}) (n m : ℕ) (W : Fin m → Set X) (D : Set X)

/-- A simplex coordinate in the genuine small tissue, surviving the
relative complement. -/
def survivors := {s : Simplex X n // (∃ i, s ∈ inCarrier X n (W i)) ∧
  s ∉ inCarrier X n D}

def labels (s : survivors X n m W D) :=
  {i : Fin m // s.val ∈ inCarrier X n (W i)}

def carrierIndices (s : survivors X n m W D) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => s.val ∈ inCarrier X n (W i)

theorem mem_carrierIndices (s : survivors X n m W D) (i : Fin m) :
    i ∈ carrierIndices X n m W D s ↔ s.val ∈ inCarrier X n (W i) := by
  classical
  simp [carrierIndices]

theorem carrierIndices_nonempty (s : survivors X n m W D) :
    (carrierIndices X n m W D s).Nonempty := by
  obtain ⟨i,hi⟩ := s.property.1
  exact ⟨i,(mem_carrierIndices X n m W D s i).mpr hi⟩

/-- Canonical, least actual containing carrier. -/
def leastLabel (s : survivors X n m W D) : labels X n m W D s :=
  ⟨(carrierIndices X n m W D s).min' (carrierIndices_nonempty X n m W D s),
    (mem_carrierIndices X n m W D s _).mp (Finset.min'_mem _ _)⟩

theorem leastLabel_le (s : survivors X n m W D) (i : labels X n m W D s) :
    (leastLabel X n m W D s).val ≤ i.val := by
  exact Finset.min'_le _ _ ((mem_carrierIndices X n m W D s _).mpr i.property)

theorem leastLabel_true (s : survivors X n m W D)
    (x : SimplexCategory.toTop.obj (SimplexCategory.mk n)) :
    simplexHom X n s.val x ∈ W (leastLabel X n m W D s).val :=
  (leastLabel X n m W D s).property x

/-- Actual basis agrees with the union of whole-image carrier banks.
An arbitrary simplex in the pointwise union is NOT asserted covered. -/
def actualSmallEquiv : survivors X n m W D ≃
    ↥((⋃ i, inCarrier X n (W i)) \ inCarrier X n D) where
  toFun s := ⟨s.val,⟨Set.mem_iUnion.mpr s.property.1,s.property.2⟩⟩
  invFun s := ⟨s.val,⟨Set.mem_iUnion.mp s.property.1,s.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- This is the degree-by-degree augmented row contraction for the finite
relative carrier tissue, including degree zero (empty label list). -/
theorem actual_closed_row_exact (r : ℕ)
    (x : Band (labels X n m W D)) (hx : x ∈ grade (labels X n m W D) r)
    (hcycle : step (labels X n m W D) x = 0) :
    ∃ y ∈ grade (labels X n m W D) (r+1), step (labels X n m W D) y = x :=
  grade_step_exact (labels X n m W D) (leastLabel X n m W D) r x hx hcycle

#print axioms actual_closed_row_exact
#print axioms leastLabel_true
#print axioms actualSmallEquiv
end GSTNativeClosedCarrierCechContraction
