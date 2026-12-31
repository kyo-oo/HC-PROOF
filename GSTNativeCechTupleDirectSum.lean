import GSTNativeCechTupleCoordinates
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.DFinsupp
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechTupleDirectSum
open GSTNativeCechSimplicialBand GSTNativeCechTupleCoordinates GSTNativeDependentCechLabels
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

abbrev Row (a:SimplexCategoryᵒᵖ) (l:List L) :=
  {x:Surv U W a // ∀ i∈l,x.val∈(U i).obj a}→₀ℚ

def tupleDecomposition (a:SimplexCategoryᵒᵖ) :
    Band (@Lab X L U W a) ≃ₗ[ℚ] (Π₀ l:List L,Row U W a l) :=
  (Finsupp.domLCongr (tupleEquiv U W a)).trans (sigmaFinsuppLequivDFinsupp ℚ)

/-- Finite-support actual tuples may be filled independently; no
infinitely supported filling is introduced. -/
theorem finite_tuple_exact {I:Type*} {A B C:I→Type*}
    [∀i,AddCommGroup (A i)] [∀i,Module ℚ (A i)] [∀i,AddCommGroup (B i)] [∀i,Module ℚ (B i)]
    [∀i,AddCommGroup (C i)] [∀i,Module ℚ (C i)]
    (d:∀i,A i→ₗ[ℚ]B i) (e:∀i,C i→ₗ[ℚ]A i)
    (hex:∀i x,d i x=0→∃y,e i y=x)
    (z:Π₀ i,A i) (hz:DFinsupp.mapRange.linearMap d z=0) :
    ∃ y:Π₀ i,C i,DFinsupp.mapRange.linearMap e y=z := by
  classical
  have hx : ∀ i, d i (z i)=0 := by
    intro i
    exact congrArg (fun a:Π₀ j,B j=>a i) hz
  choose y hy using fun i:{i // i∈z.support}=>hex i.val (z i.val) (hx i.val)
  refine ⟨DFinsupp.mk z.support y,?_⟩
  ext i
  change e i ((DFinsupp.mk z.support y) i)=z i
  rw [DFinsupp.mk_apply]
  by_cases h:i∈z.support
  · rw [dif_pos h]
    exact hy ⟨i,h⟩
  · rw [dif_neg h,map_zero]
    exact (DFinsupp.notMem_support_iff.mp h).symm

#print axioms tupleDecomposition
#print axioms finite_tuple_exact
end GSTNativeCechTupleDirectSum
