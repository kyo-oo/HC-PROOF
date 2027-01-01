import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-! The exact additive kernel of a genuine singular-fiber grade transfer.
The restriction, weighted cap projection, geometric regular-fiber splitting,
and supported divisor-bank receipts must be supplied independently. -/
namespace GSTNativeSingularFiberGradeTransfer
variable {A X U V B S : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup X] [Module ℚ X]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup S] [Module ℚ S]

/-- Genuine weighted cap projection gives the regular-base coefficient.
Normalization by the fixed positive fiber degree must be paid separately. -/
theorem exact_base_coefficient
    (rx : X →ₗ[ℚ] V) (ry : A →ₗ[ℚ] U)
    (pu : U →ₗ[ℚ] V) (cap : X →ₗ[ℚ] A) (capU : V →ₗ[ℚ] U)
    (hcap : ∀ x, ry (cap x) = capU (rx x))
    (hdegree : ∀ a, capU (pu a) = a)
    (bank : B →ₗ[ℚ] X) (x : X) (a : U) (b : B)
    (hregular : rx x = pu a + rx (bank b)) :
    ry (cap (x - bank b)) = a := by
  rw [hcap, map_sub, hregular, add_sub_cancel_right, hdegree]

/-- The corrected residual is literally supported away from the regular base,
not assumed to be a cycle class at this step. -/
theorem residual_restriction_zero
    (rx : X →ₗ[ℚ] V) (ry : A →ₗ[ℚ] U)
    (pull : A →ₗ[ℚ] X) (pu : U →ₗ[ℚ] V)
    (cap : X →ₗ[ℚ] A) (capU : V →ₗ[ℚ] U)
    (hpull : ∀ a, rx (pull a) = pu (ry a))
    (hcap : ∀ x, ry (cap x) = capU (rx x))
    (hdegree : ∀ a, capU (pu a) = a)
    (bank : B →ₗ[ℚ] X) (x : X) (a : U) (b : B)
    (hregular : rx x = pu a + rx (bank b)) :
    rx (x - bank b - pull (cap (x - bank b))) = 0 := by
  rw [map_sub, map_sub, hpull,
    exact_base_coefficient rx ry pu cap capU hcap hdegree bank x a b hregular,
    hregular, add_sub_cancel_right, sub_self]

/-- An independently authenticated support bank pays the final decomposition.
On grade one it is the actual top-degree fundamental-component bank of the
singular inverse image, via dual-cell incidence. No universal geometry is
inferred from these linear maps. -/
theorem singular_grade_decomposition
    (rx : X →ₗ[ℚ] V) (ry : A →ₗ[ℚ] U)
    (pull : A →ₗ[ℚ] X) (pu : U →ₗ[ℚ] V)
    (cap : X →ₗ[ℚ] A) (capU : V →ₗ[ℚ] U)
    (hpull : ∀ a, rx (pull a) = pu (ry a))
    (hcap : ∀ x, ry (cap x) = capU (rx x))
    (hdegree : ∀ a, capU (pu a) = a)
    (bank : B →ₗ[ℚ] X) (support : S →ₗ[ℚ] X)
    (hregular : ∀ x, ∃ a b, rx x = pu a + rx (bank b))
    (hsupport : ∀ x, rx x = 0 → ∃ s, x = support s) (x : X) :
    ∃ b s, x = bank b + pull (cap (x - bank b)) + support s := by
  obtain ⟨a,b,hr⟩ := hregular x
  have hz := residual_restriction_zero rx ry pull pu cap capU hpull hcap hdegree
    bank x a b hr
  obtain ⟨s,hs⟩ := hsupport _ hz
  refine ⟨b,s,?_⟩
  rw [← hs]
  abel

/-- A nonzero read must hit a genuine regular-fiber source, a base-pull
source, or a support source once those source banks are independently paid. -/
theorem singular_grade_read_exit
    (bank : B →ₗ[ℚ] X) (pull : A →ₗ[ℚ] X) (support : S →ₗ[ℚ] X)
    (q : X →ₗ[ℚ] ℚ)
    (x : X) (b : B) (a : A) (s : S)
    (h : x = bank b + pull a + support s) (hq : q x ≠ 0) :
    q (bank b) ≠ 0 ∨ q (pull a) ≠ 0 ∨ q (support s) ≠ 0 := by
  by_contra hn
  push_neg at hn
  rw [h, map_add, map_add, hn.1, hn.2.1, hn.2.2] at hq
  exact hq (by norm_num)

#print axioms exact_base_coefficient
#print axioms residual_restriction_zero
#print axioms singular_grade_decomposition
#print axioms singular_grade_read_exit
end GSTNativeSingularFiberGradeTransfer
