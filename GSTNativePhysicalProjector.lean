import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators


/-!
# Native class-silent physical projector
Actual incidence payers must be independently supplied as same-chart cycles.
This file proves the exact native Program repair, not realized-word license.
Research draft; not yet locally compiled.
-/
namespace GSTNativePhysicalProjector
variable {A H K R : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup K] [Module ℚ K]
  [AddCommGroup R] [Module ℚ R]

def repair (C : K →ₗ[ℚ] A) (B : A →ₗ[ℚ] K) : A →ₗ[ℚ] A :=
  LinearMap.id - C.comp B

theorem repair_apply (C : K →ₗ[ℚ] A) (B : A →ₗ[ℚ] K) (x : A) :
    repair C B x = x - C (B x) := by rfl

def debt (Q : K →ₗ[ℚ] K) (L : H →ₗ[ℚ] K) (y : H) : K :=
  L y - Q (L y)

theorem class_keep (F : A →ₗ[ℚ] H) (C : K →ₗ[ℚ] A)
    (B : A →ₗ[ℚ] K) (hFC : ∀ k, F (C k) = 0) (x : A) :
    F (repair C B x) = F x := by
  rw [repair_apply, map_sub, hFC, sub_zero]

theorem closed_fixed (C : K →ₗ[ℚ] A) (B : A →ₗ[ℚ] K)
    (x : A) (hx : B x = 0) : repair C B x = x := by
  rw [repair_apply, hx, map_zero, sub_zero]

theorem repair_twice (C : K →ₗ[ℚ] A) (B : A →ₗ[ℚ] K)
    (Q : K →ₗ[ℚ] K) (hBC : ∀ k, B (C k) = Q k)
    (hCQ : ∀ k, C (Q k) = C k) (x : A) :
    repair C B (repair C B x) = repair C B x := by
  have hz : C (B (repair C B x)) = 0 := by
    rw [repair_apply, map_sub, hBC, map_sub, hCQ, sub_self]
  rw [repair_apply C B (repair C B x), hz, sub_zero]

theorem boundary_debt (F : A →ₗ[ℚ] H) (C : K →ₗ[ℚ] A)
    (B : A →ₗ[ℚ] K) (Q : K →ₗ[ℚ] K) (L : H →ₗ[ℚ] K)
    (Rread : A →ₗ[ℚ] R) (M : R →ₗ[ℚ] K)
    (hBC : ∀ k, B (C k) = Q k)
    (hB : ∀ x, B x = M (Rread x) + L (F x))
    (hQM : ∀ r, Q (M r) = M r) (x : A) :
    B (repair C B x) = debt Q L (F x) := by
  rw [repair_apply, map_sub, hBC, hB x, map_add, hQM, debt]
  abel

theorem same_class_closed_iff (F : A →ₗ[ℚ] H) (C : K →ₗ[ℚ] A)
    (B : A →ₗ[ℚ] K) (Q : K →ₗ[ℚ] K) (L : H →ₗ[ℚ] K)
    (hFC : ∀ k, F (C k) = 0)
    (hBP : ∀ x, B (repair C B x) = debt Q L (F x)) (x : A) :
    (∃ z, F z = F x ∧ B z = 0) ↔ debt Q L (F x) = 0 := by
  constructor
  · rintro ⟨z, hz, hb⟩
    rw [← hz, ← hBP z, closed_fixed C B z hb, hb]
  · intro h
    exact ⟨repair C B x, class_keep F C B hFC x, (hBP x).trans h⟩

def correctedFold (P N : A →ₗ[ℚ] A) : A →ₗ[ℚ] A := P.comp (N.comp P)

theorem correctedFold_class (F : A →ₗ[ℚ] H) (P N : A →ₗ[ℚ] A)
    (T : H →ₗ[ℚ] H) (hFP : ∀ x, F (P x) = F x)
    (hFN : ∀ x, F (N x) = T (F x)) (x : A) :
    F (correctedFold P N x) = T (F x) := by
  change F (P (N (P x))) = T (F x)
  rw [hFP, hFN, hFP]

theorem correctedFold_closed (F : A →ₗ[ℚ] H) (C : K →ₗ[ℚ] A)
    (B : A →ₗ[ℚ] K) (Q : K →ₗ[ℚ] K) (L : H →ₗ[ℚ] K)
    (N : A →ₗ[ℚ] A) (T : H →ₗ[ℚ] H)
    (hFC : ∀ k, F (C k) = 0)
    (hBP : ∀ x, B (repair C B x) = debt Q L (F x))
    (hFN : ∀ x, F (N x) = T (F x))
    (hT : ∀ y, debt Q L y = 0 → debt Q L (T y) = 0)
    (x : A) (hx : B x = 0) :
    B (correctedFold (repair C B) N x) = 0 := by
  have hpay : debt Q L (F x) = 0 :=
    (same_class_closed_iff F C B Q L hFC hBP x).mp ⟨x, rfl, hx⟩
  change B (repair C B (N (repair C B x))) = 0
  rw [hBP, hFN, class_keep F C B hFC]
  exact hT _ hpay

end GSTNativePhysicalProjector
