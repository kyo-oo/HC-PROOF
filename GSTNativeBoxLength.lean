import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators

namespace GSTNativeBoxLength
open scoped BigOperators
open MvPolynomial
variable {ι K : Type*} [Fintype ι] [Field K]

noncomputable def expBox (w : ι → ℕ) (a : ∀ i, Fin (w i)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

theorem expBox_apply (w : ι → ℕ) (a : ∀ i, Fin (w i)) (i : ι) :
    expBox w a i = (a i).val := rfl

theorem expBox_injective (w : ι → ℕ) : Function.Injective (expBox w) := by
  intro a b h
  funext i
  apply Fin.ext
  exact congrArg (fun e : ι →₀ ℕ => e i) h

noncomputable def boxIdeal (w : ι → ℕ) : Ideal (MvPolynomial ι K) :=
  Ideal.span ((fun s : ι →₀ ℕ => monomial s (1 : K)) ''
    Set.range (fun i => Finsupp.single i (w i)))

theorem boxIdeal_eq_axisPowers (w : ι → ℕ) :
    boxIdeal (K := K) w = Ideal.span (Set.range fun i => (X i : MvPolynomial ι K) ^ w i) := by
  unfold boxIdeal
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨s, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, X_pow_eq_monomial⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Finsupp.single i (w i), ⟨i,rfl⟩, X_pow_eq_monomial.symm⟩

noncomputable def boxCoeffs (w : ι → ℕ) : MvPolynomial ι K →ₗ[K] ((∀ i, Fin (w i)) → K) where
  toFun p a := coeff (expBox w a) p
  map_add' p q := by funext a; exact coeff_add _ _ _
  map_smul' c p := by funext a; exact coeff_smul _ _ _

theorem boxCoeffs_surjective (w : ι → ℕ) : Function.Surjective (boxCoeffs (K := K) w) := by
  classical
  intro f
  refine ⟨∑ a : (∀ i, Fin (w i)), monomial (expBox w a) (f a), ?_⟩
  funext b
  change coeff (expBox w b) (∑ a : (∀ i, Fin (w i)), monomial (expBox w a) (f a)) = f b
  rw [coeff_sum]
  simp only [coeff_monomial, (expBox_injective w).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem boxCoeffs_ker (w : ι → ℕ) :
    LinearMap.ker (boxCoeffs (K := K) w) = (boxIdeal (K := K) w).restrictScalars K := by
  classical
  ext p
  change boxCoeffs w p = 0 ↔ p ∈ boxIdeal w
  rw [boxIdeal, mem_ideal_span_monomial_image]
  constructor
  · intro hp e he
    by_contra hn
    have hlt : ∀ i, e i < w i := by
      intro i
      by_contra h
      apply hn
      exact ⟨Finsupp.single i (w i), ⟨i,rfl⟩, Finsupp.single_le_iff.mpr (Nat.le_of_not_gt h)⟩
    let a : ∀ i, Fin (w i) := fun i => ⟨e i,hlt i⟩
    have heq : expBox w a = e := by ext i; rfl
    have hz : coeff (expBox w a) p = 0 := congrFun hp a
    rw [heq] at hz
    exact (mem_support_iff.mp he) hz
  · intro hp
    funext a
    change coeff (expBox w a) p = 0
    by_contra hn
    obtain ⟨s, ⟨i,rfl⟩, hle⟩ := hp _ (mem_support_iff.mpr hn)
    have h := Finsupp.single_le_iff.mp hle
    exact (Nat.not_le_of_gt (a i).isLt) h

noncomputable def boxQuotEquiv (w : ι → ℕ) :
    (MvPolynomial ι K ⧸ boxIdeal w) ≃ₗ[K] ((∀ i, Fin (w i)) → K) := by
  have e := (boxCoeffs (K := K) w).quotKerEquivOfSurjective (boxCoeffs_surjective (K := K) w)
  rw [boxCoeffs_ker] at e
  exact (Submodule.Quotient.restrictScalarsEquiv K (boxIdeal w)).symm.trans e

theorem boxQuot_finrank (w : ι → ℕ) :
    Module.finrank K (MvPolynomial ι K ⧸ boxIdeal w) = ∏ i, w i := by
  classical
  rw [(boxQuotEquiv (K := K) w).finrank_eq, Module.finrank_pi, Fintype.card_pi]
  simp
end GSTNativeBoxLength
