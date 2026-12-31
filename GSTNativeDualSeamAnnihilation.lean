import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
namespace GSTNativeDualSeamAnnihilation
variable {A B E : ℕ → Type}
variable [∀ p, AddCommGroup (A p)] [∀ p, Module ℚ (A p)]
variable [∀ p, AddCommGroup (B p)] [∀ p, Module ℚ (B p)]
variable [∀ p, AddCommGroup (E p)] [∀ p, Module ℚ (E p)]
/-- Exact dual seam recurrence; genuine d^c-exact primitive receipts are independent. -/
theorem annihilate_of_dual_seam
    (v : ∀ p, A p →ₗ[ℚ] B p) (h : ∀ p, A (p+1) →ₗ[ℚ] B p)
    (u : ∀ p, E p →ₗ[ℚ] A p) (g : ∀ p, E (p+1) →ₗ[ℚ] A p)
    (hh : ∀ p x, h p (g (p+1) x) = 0)
    (vh : ∀ p x, v p (g p x) + h p (u (p+1) x) = 0)
    (V : ∀ p, Submodule ℚ (B p →ₗ[ℚ] ℚ))
    (φ : A 0 →ₗ[ℚ] ℚ) (hφ : ∀ e, φ (g 0 e) = 0)
    (seed : ∃ β : B 0 →ₗ[ℚ] ℚ, β ∈ V 0 ∧ ∀ a, β (v 0 a) = φ a)
    (extend : ∀ p (β : B p →ₗ[ℚ] ℚ), β ∈ V p →
      (∀ e, β (h p (u (p+1) e)) = 0) →
      ∃ γ : B (p+1) →ₗ[ℚ] ℚ, γ ∈ V (p+1) ∧
        ∀ a, γ (v (p+1) a) = -β (h p a))
    (N : ℕ) (z : ∀ p, A p)
    (hz : ∀ p, v p (z p) + h p (z (p+1)) = 0)
    (htop : z (N+1) = 0) : φ (z 0) = 0 := by
  have reach : ∀ p, ∃ β : B p →ₗ[ℚ] ℚ,
      β ∈ V p ∧ (∀ e, β (h p (u (p+1) e)) = 0) ∧
      φ (z 0) = β (v p (z p)) := by
    intro p
    induction p with
    | zero =>
      obtain ⟨β,hβ,hvβ⟩ := seed
      refine ⟨β,hβ,?_,(hvβ (z 0)).symm⟩
      intro e
      have he := congrArg (fun x => β x) (vh 0 e)
      rw [map_add, map_zero, hvβ, hφ, zero_add] at he
      exact he
    | succ p ih =>
      obtain ⟨β,hβ,hclosed,hread⟩ := ih
      obtain ⟨γ,hγ,hvγ⟩ := extend p β hβ hclosed
      refine ⟨γ,hγ,?_,?_⟩
      · intro e
        have he := congrArg (fun x => γ x) (vh (p+1) e)
        rw [map_add, map_zero, hvγ, hh, map_zero, neg_zero, zero_add] at he
        exact he
      · have he := congrArg (fun x => β x) (hz p)
        rw [map_add, map_zero] at he
        rw [hread, hvγ]
        linarith
  obtain ⟨β,_,_,hread⟩ := reach N
  have he := hz N
  rw [htop, map_zero, add_zero] at he
  rw [hread, he, map_zero]
#print axioms annihilate_of_dual_seam
end GSTNativeDualSeamAnnihilation
