/-! Research draft: full imported dependency cone not yet Lean-checked; underlying native algebraic route separately audited. Do not treat as universal source proof. -/
import GSTNativeWeightedCarrier

/-! A degree-normalized old actual anchor and one actual primitive-corrected
carrier suffice for a forced-two order contrast. No q-hit is asserted. -/
namespace GSTNativeForcedTwoOrder
open GSTNativeWeightedCarrier
variable {A : Type*} [AddCommGroup A] [Module ℚ A]

def correction (d : A →ₗ[ℚ] ℚ) (s w : A) : A :=
  w - d w • s

theorem correction_degree (d : A →ₗ[ℚ] ℚ) (s w : A) (hs : d s = 1) :
    d (correction d s w) = 0 := by
  simp [correction, hs]

theorem correction_read (d q : A →ₗ[ℚ] ℚ) (s w : A) (hs : q s = 0) :
    q (correction d s w) = q w := by
  simp [correction, hs]

theorem anchor_order (d : A →ₗ[ℚ] ℚ) (s u : A)
    (hs : d s = 1) (hu : d u = 0) :
    shear d u (shear d s s) - shear d s (shear d u s) = u := by
  simp only [shear_apply, hs, hu, map_add, one_smul, add_zero, add_smul]
  abel

/-- The fixed anchor action is invertible. The coefficient -1/2 is the
explicit inverse correction to its forced doubling on the anchor. -/
theorem anchor_scale_inverse (d : A →ₗ[ℚ] ℚ) (s x : A) (hs : d s = 1) :
    shear d (-(1/2 : ℚ) • s) (shear d s x) = x ∧
      shear d s (shear d (-(1/2 : ℚ) • s) x) = x := by
  constructor
  · simp only [shear_apply, map_add, map_smul, hs, smul_eq_mul, mul_one, smul_smul]
    rw [add_assoc, ← add_smul]
    have hz : d x + (d x + d x) * (-(1/2 : ℚ)) = 0 := by ring
    rw [hz, zero_smul, add_zero]
  · simp only [shear_apply, map_add, map_smul, hs, smul_eq_mul, mul_one, smul_smul]
    rw [add_assoc, ← add_smul]
    have hz : d x * (-(1/2 : ℚ)) + (d x + d x * (-(1/2 : ℚ))) = 0 := by ring
    rw [hz, zero_smul, add_zero]

theorem anchor_order_residual (d q : A →ₗ[ℚ] ℚ) (s w : A)
    (hs : d s = 1) (hq : q s = 0) :
    q (shear d (correction d s w) (shear d s s) -
       shear d s (shear d (correction d s w) s)) = q w := by
  rw [anchor_order d s _ hs (correction_degree d s w hs)]
  exact correction_read d q s w hq

theorem anchor_order_natural {H : Type*} [AddCommGroup H] [Module ℚ H]
    (cl : A →ₗ[ℚ] H) (d q : H →ₗ[ℚ] ℚ) (s w : A)
    (hs : d (cl s) = 1) (hq : q (cl s) = 0) :
    q (cl (shear (d.comp cl) (correction (d.comp cl) s w)
            (shear (d.comp cl) s s) -
          shear (d.comp cl) s
            (shear (d.comp cl) (correction (d.comp cl) s w) s))) =
      q (cl w) := by
  exact anchor_order_residual (d.comp cl) (q.comp cl) s w hs hq

/-- A spectral annihilator commuting with the challengers yields a strict
prescribed-read blind channel even when the old orbit itself is escaped. -/
theorem annihilator_order_silent (P F G : Module.End ℚ A) (q : A →ₗ[ℚ] ℚ)
    (s : A) (hs : P s = 0)
    (hF : ∀ a, P (F a) = F (P a))
    (hG : ∀ a, P (G a) = G (P a))
    (hq : ∀ a, P a = 0 → q a = 0) :
    q (F (G s) - G (F s)) = 0 := by
  have hfg : P (F (G s)) = 0 := by
    rw [hF, hG, hs, map_zero, map_zero]
  have hgf : P (G (F s)) = 0 := by
    rw [hG, hF, hs, map_zero, map_zero]
  rw [map_sub, hq _ hfg, hq _ hgf, sub_self]

end GSTNativeForcedTwoOrder
