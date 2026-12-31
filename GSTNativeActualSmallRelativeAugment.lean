import GSTNativeGlobalCechSmallVanishing
open CategoryTheory Simplicial SSet
open GSTNativeCechTupleDirectSum GSTNativeCechTupleBoundary GSTNativeCechTupleGrade
open GSTNativeActualCechBicomplex GSTNativeActualCechFaces GSTNativeDependentCechGrade
open GSTNativeCechActualRowProjection GSTNativeCechActualRowKernel GSTNativeCechRowFill
open GSTNativeGlobalCechNormalExact GSTNativeGlobalCechSmallVanishing
noncomputable section
namespace GSTNativeActualSmallRelativeAugment
variable {Y:SSet.{0}} {L:Type} (U:L→Y.Subcomplex) (W:Y.Subcomplex)
abbrev R (k:ℕ):=Row U W (Opposite.op ⦋k⦌) []

set_option backward.isDefEq.respectTransparency false in
def fromRow (k:ℕ) (x:R U W k) : C U W 0 k := by
  classical
  let y := (tupleDecomposition U W (Opposite.op ⦋k⦌)).symm (DFinsupp.single [] x)
  refine ⟨y,?_⟩
  apply (grade_iff U W k 0 y).mpr
  intro l hl
  change tupleDecomposition U W (Opposite.op ⦋k⦌) ((tupleDecomposition U W (Opposite.op ⦋k⦌)).symm (DFinsupp.single [] x)) l=0
  rw [LinearEquiv.apply_symm_apply,DFinsupp.single_eq_of_ne]
  exact fun h=>hl (by simp [h])

def toRow (k:ℕ) (z:C U W 0 k) : R U W k :=
  tupleDecomposition U W (Opposite.op ⦋k⦌) z.val []

set_option backward.isDefEq.respectTransparency false in
theorem to_from (k:ℕ) (x:R U W k) : toRow U W k (fromRow U W k x)=x := by
  classical
  unfold toRow fromRow
  dsimp only
  rw [LinearEquiv.apply_symm_apply,DFinsupp.single_eq_same]

set_option backward.isDefEq.respectTransparency false in
theorem toRow_inj (k:ℕ) : Function.Injective (toRow U W k) := by
  intro x y hxy
  apply Subtype.ext
  apply (tupleDecomposition U W (Opposite.op ⦋k⦌)).injective
  apply DFinsupp.ext
  intro l
  by_cases h:l=[]
  · subst l
    exact hxy
  · have hl:l.length≠0 := fun he=>h (List.length_eq_zero_iff.mp he)
    rw [(grade_iff U W k 0 x.val).mp x.property l hl,(grade_iff U W k 0 y.val).mp y.property l hl]

set_option backward.isDefEq.respectTransparency false in
theorem toRow_boundary (k:ℕ) (z:C U W 0 (k+1)) :
  toRow U W k (d U W 0 k z)=rowBoundary U W k [] (toRow U W (k+1) z) := by
  unfold toRow
  change tupleDecomposition U W (Opposite.op ⦋k⦌) (vertical U W k z.val) []=_
  rw [tuple_boundary]
  rfl

theorem nil_row_exact (X:TopCat.{0}) {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}
    (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (n:ℕ) (hn:n+1 < m)
    (x:R (banks X V) (comp X D) (n+1))
    (hx:rowBoundary (banks X V) (comp X D) n [] x=0) :
    ∃ y:R (banks X V) (comp X D) (n+2),rowBoundary (banks X V) (comp X D) (n+1) [] y=x := by
  let z:=fromRow (banks X V) (comp X D) (n+1) x
  have hz:d (banks X V) (comp X D) 0 n z=0 := by
    apply toRow_inj (banks X V) (comp X D) n
    rw [toRow_boundary]
    change rowBoundary (banks X V) (comp X D) n [] (toRow (banks X V) (comp X D) (n+1) (fromRow (banks X V) (comp X D) (n+1) x))=_
    rw [to_from,hx]
    change 0=(tupleDecomposition (banks X V) (comp X D) (Opposite.op ⦋n⦌) 0) []
    rw [map_zero]
    rfl
  obtain ⟨y,hy⟩:=small_relative_exact X V D hV hN n hn z hz
  refine ⟨toRow (banks X V) (comp X D) (n+2) y,?_⟩
  rw [←toRow_boundary,hy]
  exact to_from _ _ _ _

theorem nil_row_zero (X:TopCat.{0}) {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}
    (V:L→Set X) (D:Set X) (hV:∀ i,IsOpen (V i))
    (hN:NormalBank X (T:=T) (m:=m) V D) (hm:0 < m)
    (x:R (banks X V) (comp X D) 0) :
    ∃ y:R (banks X V) (comp X D) 1,rowBoundary (banks X V) (comp X D) 0 [] y=x := by
  obtain ⟨y,hy⟩:=small_relative_zero X V D hV hN hm (fromRow (banks X V) (comp X D) 0 x)
  refine ⟨toRow (banks X V) (comp X D) 1 y,?_⟩
  rw [←toRow_boundary,hy,to_from]

#print axioms nil_row_exact
#print axioms nil_row_zero
end GSTNativeActualSmallRelativeAugment
