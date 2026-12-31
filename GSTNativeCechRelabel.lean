import GSTNativeOrderedCechChains
open scoped BigOperators
noncomputable section
namespace GSTNativeCechRelabel
open GSTNativeOrderedCechChains
variable {I J:Type*}

def relabel (f:I→J) : OC I→ₗ[ℚ] OC J := Finsupp.lmapDomain ℚ ℚ (List.map f)

@[simp] theorem relabel_unit (f:I→J) (w:List I) :
    relabel f (Finsupp.single w 1)=Finsupp.single (w.map f) 1 := by
  simp [relabel,Finsupp.mapDomain_single]

theorem relabel_prepend (f:I→J) (a:I) :
    (relabel f).comp (prepend a)=(prepend (f a)).comp (relabel f) := by
  apply unit_ext
  intro w
  simp [LinearMap.comp_apply]

theorem relabel_bd0 (f:I→J) (w:List I) : relabel f (bd0 w)=bd0 (w.map f) := by
  induction w with
  | nil => simp [bd0]
  | cons a w ih =>
    simp only [bd0,List.map_cons,map_sub,relabel_unit]
    have hn := LinearMap.congr_fun (relabel_prepend f a) (bd0 w)
    change relabel f (prepend a (bd0 w))=prepend (f a) (relabel f (bd0 w)) at hn
    rw [hn,ih]
theorem relabel_bd (f:I→J) : (relabel f).comp bd=bd.comp (relabel f) := by
  apply unit_ext
  intro w
  simp [LinearMap.comp_apply,relabel_bd0]

#print axioms relabel_bd
end GSTNativeCechRelabel
