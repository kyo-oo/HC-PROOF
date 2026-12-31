import GSTNativeCechTrueIntersection
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
namespace GSTNativeCechTupleVertical
open GSTNativeCechSimplicialBand GSTNativeCechTupleCoordinates GSTNativeCechTupleDirectSum
open GSTNativeDependentCechLabels GSTNativeDependentCechFace
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

def rowFace0 {a b:SimplexCategoryᵒᵖ} (f:a⟶b) (l:List L)
    (x:{x:Surv U W a // ∀ i∈l,x.val∈(U i).obj a}) : Row U W b l := by
  classical
  exact if hx:survives U W f x.val then
    Finsupp.single ⟨target U W f x.val hx,fun i hi=>(U i).map f (x.property i hi)⟩ 1 else 0

def rowFace {a b:SimplexCategoryᵒᵖ} (f:a⟶b) (l:List L) :
    Row U W a l→ₗ[ℚ] Row U W b l := Finsupp.llift _ ℚ ℚ _ (rowFace0 U W f l)

@[simp] theorem rowFace_unit {a b:SimplexCategoryᵒᵖ} (f:a⟶b) (l:List L)
    (x:{x:Surv U W a // ∀ i∈l,x.val∈(U i).obj a}) :
    rowFace U W f l (Finsupp.single x 1)=rowFace0 U W f l x := by
  classical
  simp [rowFace]

theorem tuple_single {a:SimplexCategoryᵒᵖ} (p:Σ x:Surv U W a,List (Lab U W x)) :
    tupleDecomposition U W a (Finsupp.single p 1)=
      (DFinsupp.single (tupleOf U W p).1 (Finsupp.single (tupleOf U W p).2 (1:ℚ)) : Π₀ l:List L,Row U W a l) := by
  classical
  change sigmaFinsuppEquivDFinsupp (Finsupp.domCongr (tupleEquiv U W a) (Finsupp.single p (1:ℚ))) = _
  rw [←Finsupp.domLCongr_apply (R:=ℚ),Finsupp.domLCongr_single]
  exact sigmaFinsuppEquivDFinsupp_single _ _

set_option backward.isDefEq.respectTransparency false in
/-- Vertical transport preserves actual ordered underlying tuple labels.
Thus the relative cover chain system is the finite direct sum of
individual actual intersection rows. -/
theorem tuple_map_natural {a b:SimplexCategoryᵒᵖ} (f:a⟶b) :
    (tupleDecomposition U W b).toLinearMap.comp (opFace U W f)=
    (DFinsupp.mapRange.linearMap (rowFace U W f)).comp (tupleDecomposition U W a).toLinearMap := by
  classical
  apply band_ext _
  rintro ⟨x,w⟩
  change tupleDecomposition U W b (opFace U W f (Finsupp.single ⟨x,w⟩ 1)) =
    DFinsupp.mapRange.linearMap (rowFace U W f) (tupleDecomposition U W a (Finsupp.single ⟨x,w⟩ 1))
  rw [tuple_single]
  unfold opFace
  rw [face_unit]
  by_cases hx:survives U W f x
  · simp only [face0,dif_pos hx,tuple_single]
    change _ = DFinsupp.mapRange (fun l z => rowFace U W f l z) (fun l => (rowFace U W f l).map_zero) (DFinsupp.single _ _)
    rw [DFinsupp.mapRange_single,rowFace_unit]
    unfold rowFace0
    dsimp only [tupleOf]
    rw [dif_pos hx]
    let p1 : TupleBank U W b := tupleOf U W ⟨target U W f x hx,w.map (labs U W f x hx)⟩
    let p2 : TupleBank U W b := ⟨w.map Subtype.val,
      ⟨target U W f x hx,fun i hi=>by
        obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hi
        exact (U z.val).map f z.property⟩⟩
    have he : p1=p2 := by
      apply eraseTuple_injective U W
      simp [p1,p2,eraseTuple,tupleOf,target,labs,List.map_map,Function.comp_def] <;> rfl
    change (DFinsupp.single p1.1 (Finsupp.single p1.2 (1:ℚ)) : Π₀ l:List L,Row U W b l) =
      (DFinsupp.single p2.1 (Finsupp.single p2.2 (1:ℚ)) : Π₀ l:List L,Row U W b l)
    rw [he]
  · simp [face0,hx,DFinsupp.mapRange.linearMap,rowFace0,tupleOf]

#print axioms tuple_single
#print axioms tuple_map_natural
end GSTNativeCechTupleVertical
