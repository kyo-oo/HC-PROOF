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

open scoped BigOperators

/-!
# Native finite signed source certificate
Independently authenticated separating homology probes read the whole actual
class. Exact finite ledgers give positive certificates, not effective
discovery time or a universal existence assumption.
Research draft; not yet locally compiled.
-/
namespace GSTNativeSignedSourceCertificate
variable {A H I : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H]

def Separating (read : I → (H →ₗ[ℚ] ℚ)) : Prop :=
  ∀ z, (∀ i, read i z = 0) → z = 0

theorem determined (read : I → (H →ₗ[ℚ] ℚ))
    (sep : Separating read) (x y : H) (h : ∀ i, read i x = read i y) :
    x = y := by
  apply sub_eq_zero.mp
  apply sep (x-y)
  intro i
  rw [map_sub, h i, sub_self]

theorem ledger_specialization (F : A →ₗ[ℚ] H)
    (read : I → (H →ₗ[ℚ] ℚ)) (sep : Separating read)
    (x y : A) (s t : I → ℚ)
    (hx : ∀ i, read i (F x) = s i)
    (hy : ∀ i, read i (F y) = t i)
    (he : ∀ i, s i = t i) : F x = F y := by
  apply determined read sep
  intro i
  rw [hx i, hy i, he i]

theorem finite_source_certificate {J : Type*}
    (F : A →ₗ[ℚ] H) (read : I → (H →ₗ[ℚ] ℚ)) (sep : Separating read)
    (bank : J → A) (q : J → ℚ) (s : Finset J) (x : H)
    (hit : ∀ i, read i x = ∑ j ∈ s, q j * read i (F (bank j))) :
    F (∑ j ∈ s, q j • bank j) = x := by
  apply determined read sep
  intro i
  simp only [map_sum, map_smul, smul_eq_mul]
  exact (hit i).symm

theorem specialize_sum {J : Type*} (F : A →ₗ[ℚ] H)
    (old fresh : J → A) (s : Finset J) (q : J → ℚ)
    (h : ∀ j ∈ s, F (fresh j) = F (old j)) :
    F (∑ j ∈ s, q j • fresh j) = F (∑ j ∈ s, q j • old j) := by
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j hj]

theorem certificate_has_prefix (s : Finset ℕ) : ∃ N, ∀ j ∈ s, j ≤ N := by
  exact ⟨s.sup id, fun j hj => Finset.le_sup (f := id) hj⟩

/-- Physical closure is independently tested on the actual certificate. -/
theorem checked_physical_certificate {J K : Type*}
    [AddCommGroup K] [Module ℚ K]
    (F : A →ₗ[ℚ] H) (B : A →ₗ[ℚ] K)
    (read : I → (H →ₗ[ℚ] ℚ)) (sep : Separating read)
    (bank : J → A) (q : J → ℚ) (s : Finset J) (x : H)
    (hit : ∀ i, read i x = ∑ j ∈ s, q j * read i (F (bank j)))
    (physical : (∑ j ∈ s, q j • B (bank j)) = 0) :
    ∃ z : A, F z = x ∧ B z = 0 := by
  refine ⟨∑ j ∈ s, q j • bank j,
    finite_source_certificate F read sep bank q s x hit, ?_⟩
  simpa only [map_sum, map_smul] using physical

end GSTNativeSignedSourceCertificate
