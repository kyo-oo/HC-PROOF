import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
The actual cycle-action version of the phase return firewall. The linear
maps in a word must have genuine cycle-action receipts independently;
phase equivariance is an exact equality, not a label assignment. Any
equivariant finite D-fold word followed by a phase-invariant genuine
return kills every row-zero phase bank.
-/
namespace GSTNativePhaseWordReturn
open scoped BigOperators
variable {C D I G : Type*} [AddCommGroup C] [Module ℚ C]
  [AddCommGroup D] [Module ℚ D] [Fintype I] [Fintype G] [Zero G]

def run (W : List (C →ₗ[ℚ] C)) (z : C) : C :=
  W.foldl (fun v L => L v) z

theorem run_shift (W : List (C →ₗ[ℚ] C)) (S : C →ₗ[ℚ] C)
    (hc : ∀ L ∈ W, ∀ z, L (S z) = S (L z)) (z : C) :
    run W (S z) = S (run W z) := by
  induction W generalizing z with
  | nil => rfl
  | cons L W ih =>
    change run W (L (S z)) = S (run W (L z))
    rw [hc L (by simp)]
    exact ih (fun M h => hc M (by simp [h])) (L z)

/-- The evaluated return word is linear on the actual cycle module. -/
def wordMap (W : List (C →ₗ[ℚ] C)) : C →ₗ[ℚ] C :=
  match W with
  | [] => LinearMap.id
  | L :: T => (wordMap T).comp L

theorem wordMap_apply (W : List (C →ₗ[ℚ] C)) (z : C) :
    wordMap W z = run W z := by
  induction W generalizing z with
  | nil => rfl
  | cons L W ih => exact ih (L z)

/-- A phase-invariant return sees the same underlying geometric cycle
in every row after ANY genuinely equivariant sequence of cycle actions.
Consequently every signed zero-row-sum contrast is killed. -/
theorem equivariant_word_return_zero (W : List (C →ₗ[ℚ] C))
    (shift : G → C →ₗ[ℚ] C) (R : C →ₗ[ℚ] D)
    (bank : I → G → C) (w : I → G → ℚ)
    (hbank : ∀ i g, shift g (bank i 0) = bank i g)
    (hc : ∀ g L, L ∈ W → ∀ z, L (shift g z) = shift g (L z))
    (hR : ∀ g z, R (shift g z) = R z)
    (hw : ∀ i, ∑ g, w i g = 0) :
    R (wordMap W (∑ i, ∑ g, w i g • bank i g)) = 0 := by
  classical
  have hsame (i : I) (g : G) :
      R (wordMap W (bank i g)) = R (wordMap W (bank i 0)) := by
    rw [← hbank i g, wordMap_apply, run_shift W (shift g)
      (fun L h => hc g L h), hR, ← wordMap_apply]
  simp only [map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [hsame i]
  rw [← Finset.sum_smul, hw, zero_smul]

/-- Any genuine algebraic-cycle return into the original cycle module
preserves global detector blindness, independently of the intermediate
geometry. This is the exact obstruction to functorial transfer alone. -/
theorem globally_blind_return {B H : Type*}
    [AddCommGroup B] [Module ℚ B]
    [AddCommGroup H] [Module ℚ H]
    (returnMap : B →ₗ[ℚ] C) (cl : C →ₗ[ℚ] H) (q : H →ₗ[ℚ] ℚ)
    (hblind : ∀ z, q (cl z) = 0) (z : B) :
    q (cl (returnMap z)) = 0 := hblind _

#print axioms run_shift
#print axioms equivariant_word_return_zero
#print axioms globally_blind_return
end GSTNativePhaseWordReturn
