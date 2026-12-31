import GSTNativeLinearAxisChart
import GSTNativeProjectiveOverlapJacobian

/-! Actual overlap maps for any two genuine linear axes. -/
namespace GSTNativeLinearAxisOverlap
set_option backward.isDefEq.respectTransparency false
open MvPolynomial HomogeneousLocalization GSTNativeLinearAxisChart
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [CommRing K]

abbrev Overlap (a b : MvPolynomial σ K) :=
  HomogeneousLocalization.Away (homogeneousSubmodule σ K) (a*b)
noncomputable def leftMap (a b : MvPolynomial σ K) (hb : b.IsHomogeneous 1) :
    Chart a →+* Overlap a b :=
  HomogeneousLocalization.awayMap (homogeneousSubmodule σ K) hb rfl
noncomputable def rightMap (a b : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    Chart b →+* Overlap a b :=
  HomogeneousLocalization.awayMap (homogeneousSubmodule σ K) ha (mul_comm _ _)
noncomputable def ratio (a b : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) :
    Overlap a b := leftMap a b hb (frac a ha 1 b hb)
noncomputable def ratioInv (a b : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) :
    Overlap a b := rightMap a b ha (frac b hb 1 a ha)

theorem ratio_mul_inv (a b : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) :
    ratio a b ha hb * ratioInv a b ha hb = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [ratio,ratioInv,leftMap,rightMap,frac,grade]
  rw [awayMap_mk, awayMap_mk]
  simp only [Away.val_mk,val_mul,val_one,Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  convert Localization.mk_self (⟨(a*b)^1,⟨1,rfl⟩⟩ *
    ⟨(a*b)^1,⟨1,rfl⟩⟩ : Submonoid.powers (a*b)) using 1
  simp only [Submonoid.coe_mul,Subtype.coe_mk,pow_one]
  ring

theorem section_transition (a b : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hb : b.IsHomogeneous 1) (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    leftMap a b hb (frac a ha n f hf) =
      ratio a b ha hb ^ n * rightMap a b ha (frac b hb n f hf) := by
  apply HomogeneousLocalization.val_injective
  simp only [ratio,leftMap,rightMap,frac,grade]
  rw [awayMap_mk, awayMap_mk, awayMap_mk]
  simp only [Away.val_mk,val_mul,val_pow,Localization.mk_mul,Localization.mk_pow,
    Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow,Subtype.coe_mk,pow_one]
  simp only [mul_pow]
  ring

theorem pullback_section_transition {R : Type*} [CommRing R]
    (a b : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1)
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n)
    (ρ : Overlap a b →+* R) :
    ∃ u v : R, u*v=1 ∧
      ρ (leftMap a b hb (frac a ha n f hf)) =
        u*ρ (rightMap a b ha (frac b hb n f hf)) := by
  refine ⟨(ρ (ratio a b ha hb))^n, (ρ (ratioInv a b ha hb))^n,?_,?_⟩
  · rw [← mul_pow,← map_mul,ratio_mul_inv,map_one,one_pow]
  · rw [section_transition,map_mul,map_pow]

end GSTNativeLinearAxisOverlap
