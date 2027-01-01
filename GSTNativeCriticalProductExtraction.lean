import GSTNativeRelativeDetectorDecomposition
import Mathlib.Tactic.Ring

/-! An independently nonzero actual supported cochain read on a single
genuine detector is transferred to at least one actual calibrated
component, by exact signed contact debts. The hypotheses are genuine
disk/branch class receipts, not guessed target-visible atoms. -/
noncomputable section
namespace GSTNativeCriticalProductExtraction
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration GSTNativeRelativeDetectorDecomposition
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {I J : Type} [Fintype J]

theorem actual_contact_extraction (X : TopCat) (W : Set X) (n : ℕ)
    (q : singularCohomologyOf X n →ₗ[ℚ] ℚ) (z : cycles X n)
    (hdet : ∀ φ : cocycles X n, q (classOfCocycle X n φ) = φ.val.hom z)
    (ψ : cocycles X n) (θ : J → cocycles X n) (α : J → singularCohomologyOf X n)
    (hclass : ∀ j, classOfCocycle X n (θ j) = α j)
    (hzψ : ∀ a, ψ.val.hom (complementChain X W n a) = 0)
    (hzθ : ∀ j a, (θ j).val.hom (complementChain X W n a) = 0)
    (S : Finset I) (disk : I → (singularChainsOf X).X n)
    (w : I → ℚ) (sgn : I → ℤ) (branch : I → J) (ell : J → ℚ)
    (hθ : ∀ j i, i∈S → (θ j).val.hom (disk i) = ((if branch i=j then sgn i else 0 : ℤ) : ℚ))
    (hψ : ∀ i∈S, ψ.val.hom (disk i) = ell (branch i) * (sgn i : ℚ))
    (η : (singularChainsOf (TopCat.of ↥Wᶜ)).X n) (b : (singularChainsOf X).X (n+1))
    (hrel : z.val = (∑ i∈S,w i • disk i) + complementChain X W n η + (singularChainsOf X).d (n+1) n b)
    (hn : q (classOfCocycle X n ψ) ≠ 0) :
    q (classOfCocycle X n ψ) = ∑ j, ell j * q (α j) ∧ ∃ j, q (α j) ≠ 0 := by
  classical
  have hb (j : J) : q (α j) = ∑ i∈S,w i * ((if branch i=j then sgn i else 0 : ℤ) : ℚ) :=
    relative_detector_sum X W n q z hdet (θ j) (α j) (hclass j) (hzθ j) S disk w (fun i => if branch i=j then sgn i else 0) (hθ j) η b hrel
  have hp : q (classOfCocycle X n ψ) = ∑ i∈S,w i * (ell (branch i) * (sgn i : ℚ)) := by
    rw [hdet,hrel,map_add,map_add,hzψ,cocycle_boundary_vanishes,add_zero,add_zero,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,hψ i hi]
    rfl
  have he : q (classOfCocycle X n ψ) = ∑ j, ell j * q (α j) := by
    simp_rw [hb,Finset.mul_sum]
    rw [hp,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (branch i)]
    · simp <;> ring
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  refine ⟨he,?_⟩
  by_contra h
  push_neg at h
  apply hn
  rw [he]
  simp [h]

#print axioms actual_contact_extraction
end GSTNativeCriticalProductExtraction
