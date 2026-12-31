import GSTNativeProjectiveJetPadding
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! Genuine degree-one chart for a chosen linear form, not necessarily a
standard variable. The finite bank may choose a single common axis. -/
namespace GSTNativeLinearAxisChart
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [CommRing K]
abbrev grade := MvPolynomial.homogeneousSubmodule σ K
abbrev Chart (a : MvPolynomial σ K) :=
  HomogeneousLocalization.Away (grade (σ:=σ) (K:=K)) a
abbrev Loc (a : MvPolynomial σ K) := Localization.Away a

noncomputable def frac (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (d : ℕ) (p : MvPolynomial σ K) (hp : p.IsHomogeneous d) : Chart a :=
  HomogeneousLocalization.Away.mk _ ha d p (by
    change p.IsHomogeneous (d • (1 : ℕ)); simpa using hp)

noncomputable def invAxis (a : MvPolynomial σ K) : Loc a := IsLocalization.Away.invSelf a

theorem frac_val (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (d : ℕ) (p : MvPolynomial σ K) (hp : p.IsHomogeneous d) :
    (frac a ha d p hp).val = algebraMap (MvPolynomial σ K) (Loc a) p * (invAxis a)^d := by
  let M := algebraMap (MvPolynomial σ K) (Loc a)
  let u := invAxis a
  have hu : M a * u=1 := IsLocalization.Away.mul_invSelf a
  have h : (frac a ha d p hp).val * (M a)^d = M p := by
    change Localization.mk p (⟨a^d,⟨d,rfl⟩⟩ : Submonoid.powers a) *
      (algebraMap (MvPolynomial σ K) (Loc a) a)^d = _
    rw [Localization.mk_eq_mk'_apply, ← map_pow]
    exact IsLocalization.mk'_spec (M := Submonoid.powers a) (S := Loc a) p ⟨a^d,⟨d,rfl⟩⟩
  change (frac a ha d p hp).val = M p * u^d
  calc
    _ = (frac a ha d p hp).val*(M a*u)^d := by rw [hu,one_pow,mul_one]
    _ = _ := by rw [mul_pow,← mul_assoc,h]

noncomputable def degreeZeroC : K →+* grade (σ:=σ) (K:=K) 0 where
  toFun k := ⟨C k, isHomogeneous_C σ k⟩
  map_one' := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

noncomputable def chartScalar (a : MvPolynomial σ K) : K →+* Chart a :=
  (HomogeneousLocalization.fromZeroRingHom _ (Submonoid.powers a)).comp degreeZeroC
noncomputable def ratio (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (j : σ) : Chart a :=
  frac a ha 1 (X j) (isHomogeneous_X K j)
noncomputable def chartEval (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    MvPolynomial σ K →+* Chart a := MvPolynomial.eval₂Hom (chartScalar a) (ratio a ha)

theorem chartScalar_val (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (k : K) :
    (chartScalar a k).val = algebraMap (MvPolynomial σ K) (Loc a) (C k) := by
  change (frac a ha 0 (C k) (isHomogeneous_C σ k)).val = _
  rw [frac_val,pow_zero,mul_one]

theorem ratio_val (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (j : σ) :
    (ratio a ha j).val = invAxis a * algebraMap (MvPolynomial σ K) (Loc a) (X j) := by
  rw [ratio,frac_val,pow_one,mul_comm]

theorem chartEval_homogeneous (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (d : ℕ) (p : MvPolynomial σ K) (hp : p.IsHomogeneous d) :
    chartEval a ha p = frac a ha d p hp := by
  apply HomogeneousLocalization.val_injective
  let M := algebraMap (MvPolynomial σ K) (Loc a)
  let u := invAxis a
  let V := algebraMap (Chart a) (Loc a)
  change V (MvPolynomial.eval₂Hom (chartScalar a) (ratio a ha) p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hv : V.comp (chartScalar a) = M.comp C := by
    ext k
    exact chartScalar_val a ha k
  have hr : (fun j => V (ratio a ha j)) = fun j => u * M (X j) := by
    funext j
    exact ratio_val a ha j
  rw [hv,hr,GSTNativeProjectiveJetPadding.homogeneous_scaled_eval p d hp]
  have he : MvPolynomial.eval₂Hom (M.comp C) (fun j => M (X j)) = M := by
    ext <;> simp
  rw [he,frac_val]
  exact mul_comm _ _

theorem chartEval_surjective (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    Function.Surjective (chartEval a ha) := by
  intro y
  obtain ⟨d,p,hp,hy⟩ := HomogeneousLocalization.Away.mk_surjective
    (grade (σ:=σ) (K:=K)) ha y
  have h : p.IsHomogeneous d := by
    change p.IsHomogeneous (d • (1 : ℕ)) at hp
    simpa using hp
  refine ⟨p,?_⟩
  rw [chartEval_homogeneous a ha d p h]
  exact hy

theorem chartEval_axis (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) : chartEval a ha a = 1 := by
  rw [chartEval_homogeneous a ha 1 a ha]
  apply HomogeneousLocalization.val_injective
  rw [frac_val,pow_one,HomogeneousLocalization.val_one]
  exact IsLocalization.Away.mul_invSelf a

end GSTNativeLinearAxisChart
