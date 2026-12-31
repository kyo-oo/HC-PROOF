import GSTNativeCechTupleBoundary
import GSTNativeActualCechBicomplex
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeCechTupleGrade
open GSTNativeCechSimplicialBand GSTNativeCechTupleCoordinates GSTNativeCechTupleDirectSum
open GSTNativeCechTupleVertical GSTNativeCechTupleBoundary GSTNativeActualCechFaces
open GSTNativeDependentCechLabels GSTNativeDependentCechGrade GSTNativeActualCechBicomplex
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

set_option backward.isDefEq.respectTransparency false in
theorem tuple_eval (n:ℕ) (z:Band (@labels X L U W n)) (p:TupleBank U W (Opposite.op ⦋n⦌)) :
    ((tupleDecomposition U W (Opposite.op ⦋n⦌) z) p.1) p.2 = z (fromTuple U W p) := by
  change (sigmaFinsuppEquivDFinsupp (Finsupp.domCongr (tupleEquiv U W (Opposite.op ⦋n⦌)) z) p.1) p.2 = _
  rw [sigmaFinsuppEquivDFinsupp_apply, Finsupp.split_apply]
  change _ = z ((tupleEquiv U W (Opposite.op ⦋n⦌)).symm p)
  exact Finsupp.equivMapDomain_apply _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem grade_iff (n r:ℕ) (z:Band (@labels X L U W n)) :
    z ∈ grade (@labels X L U W n) r ↔ ∀ l:List L, l.length≠r→
      (tupleDecomposition U W (Opposite.op ⦋n⦌) z) l=0 := by
  rw [grade,Finsupp.mem_supported']
  constructor
  · intro hz l hl
    ext x
    rw [Finsupp.zero_apply]
    have he := tuple_eval U W n z ⟨l,x⟩
    rw [he]
    apply hz
    change ¬(l.pmap _ x.property).length=r
    simpa only [List.length_pmap] using hl
  · intro hz p hp
    change p.2.length≠r at hp
    let q := tupleOf U W p
    have hl : q.1.length≠r := by
      change (p.2.map Subtype.val).length≠r
      simpa only [List.length_map] using hp
    have he := tuple_eval U W n z q
    rw [from_tuple_roundtrip] at he
    rw [←he,hz q.1 hl,Finsupp.zero_apply]

set_option backward.isDefEq.respectTransparency false in
theorem graded_exact (r n:ℕ)
    (hex:∀ l:List L,l.length=r→∀ x:Row U W (Opposite.op ⦋n+1⦌) l,
      rowBoundary U W n l x=0→∃ y,rowBoundary U W (n+1) l y=x)
    (z:C U W r (n+1)) (hz:d U W r n z=0) :
    ∃ y:C U W r (n+2),d U W r (n+1) y=z := by
  classical
  let q := tupleDecomposition U W (Opposite.op ⦋n+1⦌) z.val
  have hq : DFinsupp.mapRange.linearMap (rowBoundary U W n) q=0 := by
    rw [←tuple_boundary]
    have he : vertical U W n z.val=0 := congrArg Subtype.val hz
    rw [he,map_zero]
  have hgrade := (grade_iff U W (n+1) r z.val).mp z.property
  have hrow : ∀ l, rowBoundary U W n l (q l)=0 := by
    intro l
    exact congrArg (fun a:Π₀ j:List L,Row U W (Opposite.op ⦋n⦌) j=>a l) hq
  have hs : ∀ l∈q.support,l.length=r := by
    intro l hl
    by_contra h
    exact (DFinsupp.mem_support_iff.mp hl) (hgrade l h)
  choose b hb using fun l:{l // l∈q.support} => hex l.val (hs l.val l.property) (q l.val) (hrow l.val)
  let a:Π₀ l:List L,Row U W (Opposite.op ⦋n+2⦌) l := DFinsupp.mk q.support b
  have ha : DFinsupp.mapRange.linearMap (rowBoundary U W (n+1)) a=q := by
    apply DFinsupp.ext
    intro l
    change rowBoundary U W (n+1) l ((DFinsupp.mk q.support b) l)=q l
    rw [DFinsupp.mk_apply]
    by_cases h:l∈q.support
    · rw [dif_pos h]
      exact hb ⟨l,h⟩
    · rw [dif_neg h,map_zero]
      exact (DFinsupp.notMem_support_iff.mp h).symm
  let y := (tupleDecomposition U W (Opposite.op ⦋n+2⦌)).symm a
  have hy : y∈grade (@labels X L U W (n+2)) r := by
    apply (grade_iff U W (n+2) r y).mpr
    intro l hl
    change (tupleDecomposition U W (Opposite.op ⦋n+2⦌)) ((tupleDecomposition U W (Opposite.op ⦋n+2⦌)).symm a) l=0
    rw [LinearEquiv.apply_symm_apply]
    change (DFinsupp.mk q.support b) l=0
    rw [DFinsupp.mk_apply,dif_neg (fun h=>hl (hs l h))]
  refine ⟨⟨y,hy⟩,?_⟩
  apply Subtype.ext
  change vertical U W (n+1) y=z.val
  apply (tupleDecomposition U W (Opposite.op ⦋n+1⦌)).injective
  rw [tuple_boundary]
  change DFinsupp.mapRange.linearMap (rowBoundary U W (n+1)) ((tupleDecomposition U W (Opposite.op ⦋n+2⦌)) ((tupleDecomposition U W (Opposite.op ⦋n+2⦌)).symm a))=q
  rw [LinearEquiv.apply_symm_apply,ha]

set_option backward.isDefEq.respectTransparency false in
theorem graded_surj (r n:ℕ)
    (hex:∀ l:List L,l.length=r→∀ x:Row U W (Opposite.op ⦋n⦌) l,
      ∃ y,rowBoundary U W n l y=x) : Function.Surjective (d U W r n) := by
  classical
  intro z
  let q := tupleDecomposition U W (Opposite.op ⦋n⦌) z.val
  have hgrade := (grade_iff U W (n) r z.val).mp z.property
  have hs : ∀ l∈q.support,l.length=r := by
    intro l hl
    by_contra h
    exact (DFinsupp.mem_support_iff.mp hl) (hgrade l h)
  choose b hb using fun l:{l // l∈q.support} => hex l.val (hs l.val l.property) (q l.val)
  let a:Π₀ l:List L,Row U W (Opposite.op ⦋n+1⦌) l := DFinsupp.mk q.support b
  have ha : DFinsupp.mapRange.linearMap (rowBoundary U W n) a=q := by
    apply DFinsupp.ext
    intro l
    change rowBoundary U W n l ((DFinsupp.mk q.support b) l)=q l
    rw [DFinsupp.mk_apply]
    by_cases h:l∈q.support
    · rw [dif_pos h]
      exact hb ⟨l,h⟩
    · rw [dif_neg h,map_zero]
      exact (DFinsupp.notMem_support_iff.mp h).symm
  let y := (tupleDecomposition U W (Opposite.op ⦋n+1⦌)).symm a
  have hy : y∈grade (@labels X L U W (n+1)) r := by
    apply (grade_iff U W (n+1) r y).mpr
    intro l hl
    change (tupleDecomposition U W (Opposite.op ⦋n+1⦌)) ((tupleDecomposition U W (Opposite.op ⦋n+1⦌)).symm a) l=0
    rw [LinearEquiv.apply_symm_apply]
    change (DFinsupp.mk q.support b) l=0
    rw [DFinsupp.mk_apply,dif_neg (fun h=>hl (hs l h))]
  refine ⟨⟨y,hy⟩,?_⟩
  apply Subtype.ext
  change vertical U W n y=z.val
  apply (tupleDecomposition U W (Opposite.op ⦋n⦌)).injective
  rw [tuple_boundary]
  change DFinsupp.mapRange.linearMap (rowBoundary U W n) ((tupleDecomposition U W (Opposite.op ⦋n+1⦌)) ((tupleDecomposition U W (Opposite.op ⦋n+1⦌)).symm a))=q
  rw [LinearEquiv.apply_symm_apply,ha]


#print axioms graded_surj
#print axioms grade_iff
#print axioms graded_exact
end GSTNativeCechTupleGrade
