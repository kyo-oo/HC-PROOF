import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-! Explicit two-grade codimension-gap transfer for nested genuine chain
subspaces. No long exact sequence or source existence is assumed. -/
noncomputable section
namespace GSTNativeStratumRelativeTransfer
variable {C D U : Type*} [AddCommGroup C] [Module ℚ C]
  [AddCommGroup D] [Module ℚ D] [AddCommGroup U] [Module ℚ U]
variable (d : D →ₗ[ℚ] C) (A B : Submodule ℚ C)
variable (e : U →ₗ[ℚ] D) (Bup : Submodule ℚ D)

/-- Surrounding relative chains at the critical grade can be changed by
an actual boundary to lie on the dense open stratum. -/
theorem representative_on_dense (c : C)
    (hfill : ∃ z : D, c-d z ∈ B) : ∃ b : B, ∃ z : D, c=b+d z := by
  obtain ⟨z,hz⟩ := hfill
  refine ⟨⟨c-d z,hz⟩,z,?_⟩
  simp

/-- If the surrounding relative chain vanishes one grade higher as well,
a boundary between dense representatives is already an actual dense
boundary. -/
theorem dense_boundary_lifts (b : B) (a : A) (x : D)
    (h : (b:C)=d x+a) (hde : ∀ y, d (e y)=0)
    (hfill : ∃ y : U, x-e y ∈ Bup) :
    ∃ z : Bup, (b:C)=d z+a := by
  obtain ⟨y,hy⟩ := hfill
  refine ⟨⟨x-e y,hy⟩,?_⟩
  change (b:C)=d (x-e y)+(a:C)
  rw [map_sub,hde,sub_zero,h]

#print axioms representative_on_dense
#print axioms dense_boundary_lifts
end GSTNativeStratumRelativeTransfer
