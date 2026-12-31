import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeRelativeExactTower

/-- Actual nested chain ranges: finite tower transitivity in one degree.
Apply at M and M+1 for the dense normal stratum. -/
theorem exact_tower {B C D : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
    (b:B→ₗ[ℚ]C) (d:C→ₗ[ℚ]D)
    (U0:ℕ→Submodule ℚ D) (U1:ℕ→Submodule ℚ C) (U2:ℕ→Submodule ℚ B)
    (h0:Monotone U0) (h2:Monotone U2) (hdb:d.comp b=0)
    (hstep:∀ r x, x∈U1 (r+1)→d x∈U0 r→∃ y∈U2 (r+1), x-b y∈U1 r) :
    ∀r x, x∈U1 r→d x∈U0 0→∃ y∈U2 r,x-b y∈U1 0 := by
  intro r
  induction r with
  | zero =>
    intro x hx _
    exact ⟨0,zero_mem _,by simpa using hx⟩
  | succ r ih =>
    intro x hx hd
    obtain ⟨y,hy,hx'⟩:=hstep r x hx (h0 (Nat.zero_le r) hd)
    have hd' : d (x-b y)∈U0 0 := by
      rw [map_sub,show d (b y)=0 from LinearMap.congr_fun hdb y,sub_zero]
      exact hd
    obtain ⟨z,hz,hz'⟩:=ih (x-b y) hx' hd'
    refine ⟨y+z,(U2 (r+1)).add_mem hy (h2 (Nat.le_succ r) hz),?_⟩
    rw [map_add,←sub_sub]
    exact hz'

#print axioms exact_tower
end GSTNativeRelativeExactTower
