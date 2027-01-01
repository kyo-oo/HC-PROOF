import Mathlib.Tactic
import Mathlib.Algebra.Group.Subgroup.Lattice
namespace GSTNativeAlternateDeckReturn
variable {G V : Type*} [Group G] [MulAction G V]
theorem conjugate_escape (H : Subgroup G) (v : V)
    (hgen : Subgroup.closure {g : G | ∃ a h : G, h ∈ H ∧ g = a*h*a⁻¹} = ⊤)
    (hm : ∃ g : G, g • v ≠ v) :
    ∃ a h : G, h ∈ H ∧ h • (a • v) ≠ a • v := by
  classical
  by_contra! hn
  let S : Subgroup G := {
    carrier := {g | g • v = v}
    one_mem' := one_smul G v
    mul_mem' := by
      intro a b ha hb
      change a • v = v at ha
      change b • v = v at hb
      change (a*b) • v = v
      rw [mul_smul,hb,ha]
    inv_mem' := by
      intro a ha
      change a • v = v at ha
      change a⁻¹ • v = v
      calc
        a⁻¹ • v = a⁻¹ • (a • v) := congrArg (fun z : V => a⁻¹ • z) ha.symm
        _ = v := by rw [← mul_smul, inv_mul_cancel, one_smul] }
  have hs : Subgroup.closure {g : G | ∃ a h : G, h ∈ H ∧ g = a*h*a⁻¹} ≤ S := by
    apply (Subgroup.closure_le S).mpr
    rintro g ⟨a,h,hh,rfl⟩
    change (a*h*a⁻¹) • v = v
    rw [mul_smul,mul_smul,hn a⁻¹ h hh,← mul_smul,mul_inv_cancel,one_smul]
  rw [hgen] at hs
  obtain ⟨g,hg⟩ := hm
  exact hg (hs (show g ∈ (⊤ : Subgroup G) by simp))
variable {R : Type*} [CommRing R]
theorem primitive_cross_return (x y z : R) (hx : x^3=0) (hy:y^2=0) (hz:z^2=0) :
    (x+y+z)*(x^2-x*y-x*z+2*y*z)=0 := by
  calc
    _ = x^3-x*y^2-x*z^2+2*y^2*z+2*y*z^2 := by ring
    _ = 0 := by simp [hx,hy,hz]
theorem primitive_phase_contrast (a b c d : R) (ha:a^2=0) (hb:b^2=0) (hc:c^2=0) (hd:d^2=0) :
    (a+b+c+d)*((a-b)*(c-d))=0 := by
  calc
    _ = (a^2-b^2)*(c-d)+(a-b)*(c^2-d^2) := by ring
    _ = 0 := by simp [ha,hb,hc,hd]
end GSTNativeAlternateDeckReturn
