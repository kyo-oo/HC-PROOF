import Mathlib.Tactic
import Mathlib.LinearAlgebra.Pi
noncomputable section
namespace GSTNativePartialRamificationGate
open scoped BigOperators
variable {P G : Type*} [Fintype P] [DecidableEq P] [DecidableEq G]
def grouped (g : P → G) (w : P → ℚ) (a : G) : ℚ :=
  ∑ j, if g j = a then w j else 0
def kick (u v : P) (j : P) : ℚ := (if j=u then 1 else 0) - (if j=v then 1 else 0)
theorem grouped_add (g : P → G) (w z : P → ℚ) (a : G) :
    grouped g (fun i => w i + z i) a = grouped g w a + grouped g z a := by
  unfold grouped
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring
theorem grouped_smul (g : P → G) (s : ℚ) (w : P → ℚ) (a : G) :
    grouped g (fun i => s*w i) a = s*grouped g w a := by
  unfold grouped
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring
theorem grouped_kick (g : P → G) (u v : P) (a : G) :
    grouped g (kick u v) a = (if g u = a then 1 else 0) - (if g v = a then 1 else 0) := by
  unfold grouped kick
  calc
    _ = (∑ j : P, if j=u then (if g u = a then (1:ℚ) else 0) else 0) -
      (∑ j : P, if j=v then (if g v = a then (1:ℚ) else 0) else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hu : j=u <;> by_cases hv : j=v <;> subst_vars <;> by_cases hg : g j = a <;> simp [*]
    _ = _ := by simp
theorem aligned_kick_conserves_groups (g : P → G) (u v : P) (h : g u = g v)
    (w : P → ℚ) (s : ℚ) (a : G) :
    grouped g (fun j => w j + s*kick u v j) a = grouped g w a := by
  rw [grouped_add,grouped_smul,grouped_kick,h,sub_self,mul_zero,add_zero]
theorem kick_compose (u v w : P) :
    (fun j => kick u v j + kick v w j) = kick u w := by
  funext j
  unfold kick
  ring
theorem kick_sum_zero (u v : P) : ∑ j, kick u v j = 0 := by
  unfold kick
  simp [Finset.sum_sub_distrib]
/- Actual branch gates must first be geometrically authenticated. -/
variable {I : Type*} [Fintype I] [DecidableEq I]
def gateKernel (g : I → P → G) (i : I) : Submodule ℚ (P → ℚ) where
  carrier := {w | ∀ a, grouped (g i) w a = 0}
  zero_mem' := by intro a; simp [grouped]
  add_mem' := by
    intro x y hx hy a
    change grouped (g i) (fun j => x j + y j) a = 0
    rw [grouped_add, hx a, hy a, add_zero]
  smul_mem' := by intro s w hw a; change grouped (g i) (fun j => s*w j) a = 0; rw [grouped_smul, hw a, mul_zero]
theorem kick_in_gate (g : I → P → G) (i : I) (u v : P) (h : g i u = g i v) :
    kick u v ∈ gateKernel g i := by
  intro a
  rw [grouped_kick,h,sub_self]
theorem kick_in_total_gate (g : I → P → G) (u v : P)
    (h : Relation.ReflTransGen (fun x y => ∃ i, g i x = g i y) u v) :
    kick u v ∈ ⨆ i, gateKernel g i := by
  induction h with
  | refl =>
    have hz : kick u u = 0 := by funext j; simp [kick]
    rw [hz]; exact Submodule.zero_mem _
  | tail hxy hyz ih =>
    rename_i y z
    obtain ⟨i, hi⟩ := hyz
    have hp : kick y z ∈ ⨆ i, gateKernel g i :=
      (le_iSup (gateKernel g) i) (kick_in_gate g i y z hi)
    have hsum := Submodule.add_mem (⨆ i, gateKernel g i) ih hp
    exact (kick_compose u y z) ▸ hsum
theorem all_zero_sum_in_total_gate (g : I → P → G) (base : P)
    (h : ∀ v, Relation.ReflTransGen (fun x y => ∃ i, g i x = g i y) v base)
    (w : P → ℚ) (hz : ∑ j, w j = 0) :
    w ∈ ⨆ i, gateKernel g i := by
  have hk : ∀ i : P, w i • kick i base ∈ ⨆ i, gateKernel g i :=
    fun i => Submodule.smul_mem _ _ (kick_in_total_gate g i base (h i))
  have hs := Submodule.sum_mem (⨆ i, gateKernel g i) (fun i (_ : i ∈ Finset.univ) => hk i)
  have he : (∑ i : P, w i • kick i base) = w := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kick, mul_sub, Finset.sum_sub_distrib]
    have hfirst : (∑ x : P, w x * (if j = x then 1 else 0)) = w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hfirst, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  rwa [he] at hs
end GSTNativePartialRamificationGate
