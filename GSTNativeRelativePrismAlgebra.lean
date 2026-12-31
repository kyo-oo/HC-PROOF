import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-! Actual chain identities needed to concatenate the owner's subdivision
and simplex-dependent prism. The complement coefficients are images of
real complement chains, not an assumed target-class zero. -/
noncomputable section
namespace GSTNativeRelativePrismAlgebra
variable {C D U : Type*} [AddCommGroup C] [Module ℚ C]
 [AddCommGroup D] [Module ℚ D] [AddCommGroup U] [Module ℚ U]
/-- If subdivision is relative-homotopic to identity and the actual
prism moves its chosen chain into the complement, it is a relative
boundary. The sign of the combined prism is explicit. -/
theorem relative_prism_fill (d:D→ₗ[ℚ] C) (i:U→ₗ[ℚ] C)
    (c Sc : C) (Hc Pc : D) (hη l q : U)
    (hS:c-Sc=d Hc+i hη) (hP:i l-Sc=d Pc+i q) :
    c-d (Hc-Pc)=i (l+hη-q) := by
  have h₁ : c-Sc-d Hc=i hη := by rw [hS]; abel
  have h₂ : Sc+d Pc=i l-i q := by
    apply eq_sub_iff_add_eq.mpr
    calc Sc+d Pc+i q=Sc+(d Pc+i q) := by abel
         _=Sc+(i l-Sc) := by rw [← hP]
         _=i l := by abel
  calc c-d (Hc-Pc)=(c-Sc-d Hc)+(Sc+d Pc) := by rw [map_sub]; abel
       _=i hη+(i l-i q) := by rw [h₁,h₂]
       _=i (l+hη-q) := by rw [map_sub,map_add]; abel
#print axioms relative_prism_fill
end GSTNativeRelativePrismAlgebra
