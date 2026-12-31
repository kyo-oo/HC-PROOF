import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic

/-! The augmented horizontal contraction on actual admissible cover
labels. Instantiate I by the subtype of cover members containing a fixed
genuine small simplex. Ordered lists include repeated indices and the
empty list is the augmentation. -/
noncomputable section
namespace GSTNativeOrderedCechChains
variable {I : Type*}
abbrev OC (I : Type*) := List I →₀ ℚ

def prepend (a : I) : OC I →ₗ[ℚ] OC I := Finsupp.lmapDomain ℚ ℚ (List.cons a)

def bd0 : List I → OC I
  | [] => 0
  | a::w => Finsupp.single w 1 - prepend a (bd0 w)

def bd : OC I →ₗ[ℚ] OC I := Finsupp.llift (OC I) ℚ ℚ (List I) bd0

@[simp] theorem bd_unit (w : List I) : bd (Finsupp.single w 1) = bd0 w := by
  classical
  simp [bd]
@[simp] theorem prepend_unit (a : I) (w : List I) : prepend a (Finsupp.single w 1) = Finsupp.single (a::w) 1 := by
  simp [prepend,Finsupp.mapDomain_single]

theorem unit_ext {M : Type*} [AddCommMonoid M] [Module ℚ M] {F G : OC I →ₗ[ℚ] M}
    (h : ∀ w, F (Finsupp.single w 1) = G (Finsupp.single w 1)) : F=G := by
  apply (Finsupp.llift M ℚ ℚ (List I)).symm.injective
  funext w
  simpa only [Finsupp.llift_symm_apply] using h w

/-- Actual horizontal contracting identity on admissible ordered labels. -/
theorem prepend_contracts (a : I) : bd.comp (prepend a) + (prepend a).comp bd = LinearMap.id := by
  apply unit_ext
  intro w
  change bd (prepend a (Finsupp.single w 1)) + prepend a (bd (Finsupp.single w 1)) = Finsupp.single w 1
  rw [prepend_unit,bd_unit,bd_unit]
  simp [bd0]

theorem contraction_sub (a : I) (x : OC I) : bd (prepend a x)=x-prepend a (bd x) := by
  have he := LinearMap.congr_fun (prepend_contracts a) x
  change bd (prepend a x)+prepend a (bd x)=x at he
  exact eq_sub_of_add_eq he

theorem bd_bd0 (w : List I) : bd (bd0 w)=0 := by
  induction w with
  | nil => simp [bd0]
  | cons a w ih =>
    rw [bd0,map_sub,bd_unit,contraction_sub,ih,map_zero,sub_zero,sub_self]

theorem bd_square : (bd : OC I →ₗ[ℚ] OC I).comp bd=0 := by
  apply unit_ext
  intro w
  change bd (bd (Finsupp.single w 1))=0
  rw [bd_unit,bd_bd0]

/-- Every actual cycle in this augmented horizontal complex, for one
fixed honest simplex and a genuinely admissible label, bounds. -/
theorem horizontal_exact (a : I) (x : OC I) (hx : bd x=0) : ∃ y : OC I, bd y=x := by
  exact ⟨prepend a x,by rw [contraction_sub,hx,map_zero,sub_zero]⟩
def Homog (n : ℕ) (x : OC I) : Prop := ∀ w, w.length≠n → x w=0

theorem prepend_grade (a:I) {n:ℕ} {x:OC I} (hx:Homog n x) : Homog (n+1) (prepend a x) := by
  classical
  intro t ht
  change Finsupp.mapDomain (List.cons a) x t=0
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨w,hw,rfl⟩
  exact (Finsupp.mem_support_iff.mp hw) (hx w (by simpa using ht))

#print axioms prepend_contracts
#print axioms bd_square
#print axioms horizontal_exact
#print axioms prepend_grade
end GSTNativeOrderedCechChains
