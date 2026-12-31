import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

namespace GSTNativeHighestSeamElimination

variable {A B E : ℕ → Type}
variable [∀ p, AddCommGroup (A p)] [∀ p, Module ℚ (A p)]
variable [∀ p, AddCommGroup (B p)] [∀ p, Module ℚ (B p)]
variable [∀ p, AddCommGroup (E p)] [∀ p, Module ℚ (E p)]

/-- One diagonal of the total Čech differential. Horizontal maps lower the
seam degree by one; vertical maps, already carrying their totalization
sign, preserve it. -/
def total (v : ∀ p, A p →ₗ[ℚ] B p) (h : ∀ p, A (p+1) →ₗ[ℚ] B p)
    (z : ∀ p, A p) : ∀ p, B p :=
  fun p => v p (z p) + h p (z (p+1))

theorem total_squared
    (v : ∀ p, A p →ₗ[ℚ] B p) (h : ∀ p, A (p+1) →ₗ[ℚ] B p)
    (u : ∀ p, E p →ₗ[ℚ] A p) (g : ∀ p, E (p+1) →ₗ[ℚ] A p)
    (vv : ∀ p x, v p (u p x) = 0)
    (hh : ∀ p x, h p (g (p+1) x) = 0)
    (vh : ∀ p x, v p (g p x) + h p (u (p+1) x) = 0)
    (w : ∀ p, E p) : total v h (total u g w) = 0 := by
  funext p
  simp only [total, map_add, vv, hh, zero_add, add_zero, vh, Pi.zero_apply]

/-- The actual alternating totalization sign converts commuting
vertical and horizontal face maps into the mixed cancellation identity. -/
theorem signed_total_squared
    (v : ∀ p, A p →ₗ[ℚ] B p) (h : ∀ p, A (p+1) →ₗ[ℚ] B p)
    (u : ∀ p, E p →ₗ[ℚ] A p) (g : ∀ p, E (p+1) →ₗ[ℚ] A p)
    (vv : ∀ p x, v p (u p x) = 0)
    (hh : ∀ p x, h p (g (p+1) x) = 0)
    (vh : ∀ p x, v p (g p x) = h p (u (p+1) x))
    (w : ∀ p, E p) :
    total (fun p => (-1 : ℚ)^p • v p) h
      (total (fun p => (-1 : ℚ)^p • u p) g w) = 0 := by
  apply total_squared
  · intro p x
    simp only [LinearMap.smul_apply, map_smul, vv, smul_zero]
  · exact hh
  · intro p x
    simp only [LinearMap.smul_apply, map_smul, vh, pow_succ,
      mul_neg, mul_one, neg_smul, LinearMap.neg_apply, map_neg, add_neg_cancel]

/-- For every strictly positive seam degree, its vertical homology must
vanish along the chosen total diagonal. Then every finite closed total
chain is homologous to a chain supported entirely at seam degree zero.
No vertical filling assumption is placed on degree zero itself. -/
theorem eliminate
    (v : ∀ p, A p →ₗ[ℚ] B p) (h : ∀ p, A (p+1) →ₗ[ℚ] B p)
    (u : ∀ p, E p →ₗ[ℚ] A p) (g : ∀ p, E (p+1) →ₗ[ℚ] A p)
    (sq : ∀ w, total v h (total u g w) = 0)
    (fill : ∀ p > 0, ∀ x : A p, v p x = 0 → ∃ y : E p, u p y = x)
    (n : ℕ) (z : ∀ p, A p) (hz : total v h z = 0)
    (bounded : ∀ p > n, z p = 0) :
    ∃ a : ∀ p, A p, ∃ w : ∀ p, E p,
      (∀ p > 0, a p = 0) ∧ total v h a = 0 ∧
      (∀ p > n, w p = 0) ∧ z = a + total u g w := by
  classical
  induction n generalizing z with
  | zero =>
    refine ⟨z, 0, bounded, hz, by simp, ?_⟩
    funext p
    simp [total]
  | succ n ih =>
    have htop : v (n+1) (z (n+1)) = 0 := by
      have hh := congrFun hz (n+1)
      simpa [total, bounded (n+1+1) (by omega)] using hh
    obtain ⟨y, hy⟩ := fill (n+1) (by omega) (z (n+1)) htop
    let w₀ : ∀ p, E p := fun p => if hp : p = n+1 then hp.symm ▸ y else 0
    have wc : w₀ (n+1) = y := by simp [w₀]
    have wz : ∀ p, p ≠ n+1 → w₀ p = 0 := by
      intro p hp
      simp [w₀, hp]
    let z₀ := z - total u g w₀
    have zclosed : total v h z₀ = 0 := by
      funext p
      have h₁ := congrFun hz p
      have h₂ := congrFun (sq w₀) p
      change v p (z p - total u g w₀ p) +
        h p (z (p+1) - total u g w₀ (p+1)) = 0
      simp only [map_sub]
      change v p (z p) + h p (z (p+1)) = 0 at h₁
      change v p (total u g w₀ p) + h p (total u g w₀ (p+1)) = 0 at h₂
      calc
        _ = (v p (z p) + h p (z (p+1))) -
            (v p (total u g w₀ p) + h p (total u g w₀ (p+1))) := by abel
        _ = 0 := by rw [h₁, h₂, sub_zero]
    have zb : ∀ p > n, z₀ p = 0 := by
      intro p hp
      by_cases he : p = n+1
      · subst p
        simp [z₀, total, wc, wz (n+1+1) (by omega), hy]
      · have hn : p > n+1 := by omega
        simp [z₀, total, bounded p hn, wz p he, wz (p+1) (by omega)]
    obtain ⟨a,w,ha,hac,hw,he⟩ := ih z₀ zclosed zb
    refine ⟨a, w + w₀, ha, hac, ?_, ?_⟩
    · intro p hp
      simp [hw p (by omega), wz p (by omega)]
    · funext p
      have hp := congrFun he p
      change z p - total u g w₀ p = a p + total u g w p at hp
      change z p = a p + (u p (w p + w₀ p) + g p (w (p+1) + w₀ (p+1)))
      simp only [map_add]
      rw [sub_eq_iff_eq_add] at hp
      rw [hp]
      simp only [total]
      abel

#print axioms total_squared
#print axioms signed_total_squared
#print axioms eliminate
end GSTNativeHighestSeamElimination
