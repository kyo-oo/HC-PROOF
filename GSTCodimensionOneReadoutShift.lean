import Mathlib.LinearAlgebra.Span.Basic

/-!
A GST fold needs no probe for its terminal channel. A family of r dual
readouts on r+1 source channels gives a single nilpotent successor.
The geometry (existence of an individually realized letter for each
rank-one term) is separate; see the strict pencil construction.
-/

open scoped BigOperators
open Function

namespace GSTCodimensionOneReadoutShift

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

noncomputable def fold (r : ℕ) (v : Fin (r + 1) → V)
    (probe : Fin r → V →ₗ[R] R) : V →ₗ[R] V :=
  ∑ j, (probe j).smulRight (v j.succ)

theorem fold_step (r : ℕ) (v : Fin (r + 1) → V)
    (probe : Fin r → V →ₗ[R] R)
    (hprobe : ∀ i j : Fin r, probe j (v i.castSucc) = if j = i then 1 else 0)
    (i : Fin r) :
    fold r v probe (v i.castSucc) = v i.succ := by
  classical
  unfold fold
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hprobe]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

theorem fold_terminal (r : ℕ) (v : Fin (r + 1) → V)
    (probe : Fin r → V →ₗ[R] R)
    (hprobe : ∀ j : Fin r, probe j (v (Fin.last r)) = 0) :
    fold r v probe (v (Fin.last r)) = 0 := by
  classical
  simp only [fold, LinearMap.sum_apply, LinearMap.smulRight_apply, hprobe,
    zero_smul, Finset.sum_const_zero]

theorem iterate_eq_channel (r : ℕ) (v : Fin (r + 1) → V)
    (probe : Fin r → V →ₗ[R] R)
    (hprobe : ∀ i j : Fin r, probe j (v i.castSucc) = if j = i then 1 else 0)
    (i : Fin (r + 1)) :
    ((fold r v probe : V → V)^[i.val]) (v 0) = v i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change ((fold r v probe : V → V)^[j.val + 1]) (v 0) = v j.succ
    change ((fold r v probe : V → V)^[j.val]) (v 0) = v j.castSucc at ih
    rw [Function.iterate_succ_apply', ih]
    exact fold_step r v probe hprobe j

theorem orbit_spans (r : ℕ) (v : Fin (r + 1) → V)
    (probe : Fin r → V →ₗ[R] R)
    (hprobe : ∀ i j : Fin r, probe j (v i.castSucc) = if j = i then 1 else 0)
    (hspan : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span R
      (Set.range (fun n : ℕ => ((fold r v probe : V → V)^[n]) (v 0))) = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.val, iterate_eq_channel r v probe hprobe i⟩

#print axioms fold_step
#print axioms fold_terminal
#print axioms orbit_spans

end GSTCodimensionOneReadoutShift
