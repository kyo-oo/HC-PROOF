import GSTNativeCechHorizontalGrade
import GSTNativeCechActualVerticalSquare
open CategoryTheory Simplicial SSet
open scoped BigOperators
noncomputable section
namespace GSTNativeActualCechBicomplex
open GSTNativeDependentCechLabels GSTNativeDependentCechGrade GSTNativeCechHorizontalGrade
open GSTNativeActualCechFaces GSTNativeCechActualVerticalSquare
variable {X:SSet.{0}} {L:Type} (U:L→X.Subcomplex) (W:X.Subcomplex)

/-- Actual relative cover chains, in a fixed ordered-list degree and
actual singular degree. The index r=0 denotes the empty label list,
i.e. augmentation. -/
abbrev C (r k:ℕ) := grade (@labels X L U W k) r
def h (r k:ℕ) : C U W (r+1) k →ₗ[ℚ] C U W r k :=
  (step (@labels X L U W k)).restrict (step_lowers (@labels X L U W k) r)

theorem vertical_grade (r k:ℕ) :
    grade (@labels X L U W (k+1)) r≤(grade (@labels X L U W k) r).comap (vertical U W k) := by
  intro x hx
  change vertical U W k x∈grade (@labels X L U W k) r
  unfold vertical
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (actual_face_grade U W i r hx)

def d (r k:ℕ) : C U W r (k+1) →ₗ[ℚ] C U W r k :=
  (vertical U W k).restrict (vertical_grade U W r k)

theorem hh (r k:ℕ) (x:C U W (r+2) k) : h U W r k (h U W (r+1) k x)=0 := by
  apply Subtype.ext
  exact LinearMap.congr_fun (step_square (@labels X L U W k)) x.val

theorem dd (r k:ℕ) (x:C U W r (k+2)) : d U W r k (d U W r (k+1) x)=0 := by
  apply Subtype.ext
  exact LinearMap.congr_fun (actual_vertical_squared U W k) x.val

theorem hd (r k:ℕ) (x:C U W (r+1) (k+1)) :
    h U W r k (d U W (r+1) k x)=d U W r k (h U W r (k+1) x) := by
  apply Subtype.ext
  exact (LinearMap.congr_fun (vertical_commutes U W k) x.val).symm

theorem hex (r k:ℕ) (x:C U W (r+1) k) (hx:h U W r k x=0) :
    ∃ a:C U W (r+2) k,h U W (r+1) k a=x := by
  classical
  let choose (s:survivors U W k) : labels U W s :=
    ⟨Classical.choose s.property.1,Classical.choose_spec s.property.1⟩
  have hx' : step (@labels X L U W k) x.val=0 := congrArg Subtype.val hx
  obtain ⟨y,hy,he⟩:=grade_step_exact (@labels X L U W k) choose (r+1) x.val x.property hx'
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

#print axioms hh
#print axioms dd
#print axioms hd
#print axioms hex
end GSTNativeActualCechBicomplex
