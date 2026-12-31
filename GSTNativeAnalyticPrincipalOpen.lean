import GSTNativePresentationPointSpace
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual principal-open overlaps carry their canonical evaluation topology:
localizing at s gives exactly the complex points where s is nonzero. -/
noncomputable section
open Topology GSTNativePresentationPointSpace
open scoped GSTNativePresentationPointSpace
namespace GSTNativeAnalyticPrincipalOpen
variable {A L : Type*} [CommRing A] [Algebra ℂ A] [CommRing L]
  [Algebra A L] [Algebra ℂ L] [IsScalarTower ℂ A L]
variable (s : A) [IsLocalization.Away s L]

abbrev PrincipalOpen := {e : PointSpace A // e s ≠ 0}

def restrict (e : PointSpace L) : PrincipalOpen s :=
  ⟨e.comp (Algebra.algHom ℂ A L),
    (IsLocalization.Away.algebraMap_isUnit (S:=L) s).map e.toRingHom |>.ne_zero⟩

def extend (e : PrincipalOpen s) : PointSpace L :=
  IsLocalization.Away.liftAlgHom s (isUnit_iff_ne_zero.mpr e.2)

@[simp] theorem extend_eval (e : PrincipalOpen s) (a : A) :
    (extend (L:=L) s e) (algebraMap A L a) = e.1 a := by
  simp [extend]

theorem restrict_extend (e : PrincipalOpen s) : restrict s (extend (L:=L) s e) = e := by
  apply Subtype.ext
  apply AlgHom.ext
  intro a
  change (extend (L:=L) s e) (algebraMap A L a) = e.1 a
  exact extend_eval (L:=L) s e a

theorem extend_restrict (e : PointSpace L) : extend s (restrict s e) = e := by
  apply IsLocalization.algHom_ext (Submonoid.powers s)
  apply AlgHom.ext
  intro a
  change (extend (L:=L) s (restrict s e)) (algebraMap A L a) = e (algebraMap A L a)
  rw [extend_eval (L:=L)]
  rfl

def pointEquiv : PointSpace L ≃ PrincipalOpen s where
  toFun := restrict s
  invFun := extend s
  left_inv := extend_restrict s
  right_inv := restrict_extend s

theorem eval_continuous (a : A) : Continuous (fun e : PointSpace A => e a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem principal_open : IsOpen {e : PointSpace A | e s ≠ 0} := by
  exact isOpen_ne_fun (eval_continuous s) continuous_const

theorem extend_ratio (e : PrincipalOpen s) (z : L) (n : ℕ) (a : A)
    (h : z * algebraMap A L s ^ n = algebraMap A L a) :
    (extend (L:=L) s e) z = e.1 a / e.1 s ^ n := by
  apply (eq_div_iff (pow_ne_zero n e.2)).2
  have he := congrArg (extend (L:=L) s e) h
  simpa only [map_mul, map_pow, extend_eval] using he

def pointHomeomorph : PointSpace L ≃ₜ PrincipalOpen s where
  toEquiv := pointEquiv s
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro a
    exact eval_continuous (algebraMap A L a)
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro z
    obtain ⟨n,a,h⟩ := IsLocalization.Away.surj s z
    change Continuous (fun e : PrincipalOpen s => (extend (L:=L) s e) z)
    simp only [extend_ratio s _ z n a h]
    exact ((eval_continuous a).comp continuous_subtype_val).div
      (((eval_continuous s).comp continuous_subtype_val).pow n)
      (fun e => pow_ne_zero n e.2)

#print axioms pointEquiv
#print axioms pointHomeomorph
#print axioms principal_open
end GSTNativeAnalyticPrincipalOpen
