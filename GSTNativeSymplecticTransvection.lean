import Mathlib.Tactic
namespace GSTNativeSymplecticTransvection
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def transvection (Ω : V →ₗ[K] V →ₗ[K] K) (v : V) (c : K) (x : V) : V := x + (c * Ω x v) • v
theorem preserves (Ω : V →ₗ[K] V →ₗ[K] K) (hskew : ∀ x y, Ω x y = -Ω y x) (hdiag : ∀ x, Ω x x = 0) (v x y : V) (c : K) :
    Ω (transvection Ω v c x) (transvection Ω v c y) = Ω x y := by
  simp only [transvection, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hdiag v, hskew v y]
  ring
theorem direct_pair_send (Ω : V →ₗ[K] V →ₗ[K] K) (hdiag : ∀ x, Ω x x = 0) (u w : V) (h : Ω u w ≠ 0) :
    transvection Ω (w-u) (Ω u w)⁻¹ u = w := by
  have hh : Ω u (w-u) = Ω u w := by rw [map_sub,hdiag u,sub_zero]
  rw [transvection,hh,inv_mul_cancel₀ h,one_smul]
  abel
theorem fixes_orthogonal (Ω : V →ₗ[K] V →ₗ[K] K) (v x : V) (c : K) (h : Ω x v=0) :
    transvection Ω v c x = x := by simp [transvection,h]
end GSTNativeSymplecticTransvection
