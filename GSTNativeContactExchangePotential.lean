import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A navigation potential on a genuine component-exchange ledger.
The geometric input is the independently calibrated contact divergence on
actual components; this theorem supplies the nonzero read, not the ledger. -/
open scoped BigOperators
noncomputable section
namespace GSTNativeContactExchangePotential
variable {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B]
variable (src dst : E → B) (w : E → ℚ)

def divg (b : B) : ℚ :=
  (∑ e : E, if dst e=b then w e else 0) -
  ∑ e : E, if src e=b then w e else 0

theorem potential_flux (P : B → ℚ) :
    (∑ b : B, P b * divg src dst w b) =
    ∑ e : E, w e * (P (dst e)-P (src e)) := by
  classical
  have hs (f : E → B) :
      (∑ b : B, P b * ∑ e : E, if f e=b then w e else 0) =
      ∑ e : E, w e * P (f e) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [mul_ite,eq_comm,mul_comm]
  unfold divg
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [hs dst,hs src,←Finset.sum_sub_distrib]

theorem monotone_exchange_hit (P : B → ℚ)
    (hw : ∀ e, 0 ≤ w e)
    (hP : ∀ e, P (src e) ≤ P (dst e))
    (e₀ : E) (hw₀ : 0 < w e₀) (hP₀ : P (src e₀) < P (dst e₀))
    (D : ℚ) (m q : B → ℚ)
    (hread : ∀ b, divg src dst w b=D*m b*q b) :
    ∃ b, q b ≠ 0 := by
  classical
  have hpos : 0 < ∑ e : E, w e * (P (dst e)-P (src e)) :=
    Finset.sum_pos' (fun e _ => mul_nonneg (hw e) (sub_nonneg.mpr (hP e)))
      ⟨e₀,Finset.mem_univ _,mul_pos hw₀ (sub_pos.mpr hP₀)⟩
  by_contra! hz
  have hg : ∀ b, divg src dst w b=0 := fun b => by rw [hread,hz,mul_zero]
  rw [←potential_flux src dst w P] at hpos
  simp [hg] at hpos

#print axioms potential_flux
#print axioms monotone_exchange_hit
end GSTNativeContactExchangePotential
