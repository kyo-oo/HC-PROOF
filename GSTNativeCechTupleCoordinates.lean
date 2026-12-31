import GSTNativeCechActualVerticalSquare
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Each genuine ordered cover tuple is an intersection of the
specified open-subcomplexes; underlying cover labels are neither
reordered nor invented by this exact equivalence. -/
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechTupleCoordinates
open GSTNativeCechSimplicialBand GSTNativeDependentCechLabels
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

def TupleBank (a:SimplexCategoryᵒᵖ) :=
  Σ l:List L,{x:Surv U W a // ∀ i∈l,x.val∈(U i).obj a}

def tupleOf {a:SimplexCategoryᵒᵖ} (p:Σ x:Surv U W a,List (Lab U W x)) : TupleBank U W a :=
  ⟨p.2.map Subtype.val,⟨p.1,by
    intro i hi
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hi
    exact z.property⟩⟩

def fromTuple {a:SimplexCategoryᵒᵖ} (q:TupleBank U W a) :
    Σ x:Surv U W a,List (Lab U W x) :=
  ⟨q.2.val,q.1.pmap (fun l h=>⟨l,h⟩) q.2.property⟩

def eraseTuple {a:SimplexCategoryᵒᵖ} (q:TupleBank U W a) : List L×X.obj a :=
  (q.1,q.2.val.val)

theorem eraseTuple_injective {a:SimplexCategoryᵒᵖ} : Function.Injective (eraseTuple U W (a:=a)) := by
  rintro ⟨l,x⟩ ⟨k,y⟩ h
  have hl:l=k := congrArg Prod.fst h
  subst k
  have hx:x=y := Subtype.ext (Subtype.ext (congrArg Prod.snd h))
  subst y
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem tuple_roundtrip {a:SimplexCategoryᵒᵖ} (q:TupleBank U W a) :
    tupleOf U W (fromTuple U W q)=q := by
  rcases q with ⟨l,x⟩
  apply eraseTuple_injective U W
  apply Prod.ext
  · change (l.pmap (fun i h=>(⟨i,h⟩:Lab U W x.val)) x.property).map Subtype.val=l
    rw [List.map_pmap,List.pmap_eq_map]
    simp
  · rfl

set_option backward.isDefEq.respectTransparency false in
theorem from_tuple_roundtrip {a:SimplexCategoryᵒᵖ} (p:Σ x:Surv U W a,List (Lab U W x)) :
    fromTuple U W (tupleOf U W p)=p := by
  apply eraseLabels_injective U W
  apply Prod.ext
  · rfl
  · change ((p.2.map Subtype.val).pmap (fun i h=>(⟨i,h⟩:Lab U W p.1)) _).map Subtype.val=p.2.map Subtype.val
    rw [List.map_pmap,List.pmap_eq_map]
    simp

def tupleEquiv (a:SimplexCategoryᵒᵖ) :
    (Σ x:Surv U W a,List (Lab U W x))≃TupleBank U W a where
  toFun:=tupleOf U W
  invFun:=fromTuple U W
  left_inv:=from_tuple_roundtrip U W
  right_inv:=tuple_roundtrip U W

#print axioms tupleEquiv
end GSTNativeCechTupleCoordinates
