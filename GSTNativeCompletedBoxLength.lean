import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import GSTNativeBoxLength
import GSTNativeJacobianPulse

/-! Formal multi-axis completed normal model. This is an actual quotient
dimension result for formal series; the comparison with a genuine
geometric stalk remains a separate obligation. -/
namespace GSTNativeCompletedBoxLength
open scoped BigOperators
set_option maxHeartbeats 1000000
open MvPowerSeries GSTNativeBoxLength
variable {ι K : Type*} [Fintype ι] [Field K]

noncomputable def completedIdeal (w : ι → ℕ) : Ideal (MvPowerSeries ι K) :=
  Ideal.span (Set.range fun i => (X i : MvPowerSeries ι K)^w i)

noncomputable def completedCoeffs (w : ι → ℕ) :
    MvPowerSeries ι K →ₗ[K] ((∀ i, Fin (w i)) → K) where
  toFun f a := coeff (expBox w a) f
  map_add' f g := by funext a; exact map_add _ _ _
  map_smul' c f := by funext a; exact map_smul _ _ _

theorem completedCoeffs_surjective (w : ι → ℕ) :
    Function.Surjective (completedCoeffs (K := K) w) := by
  classical
  intro f
  refine ⟨∑ a : (∀ i, Fin (w i)), monomial (expBox w a) (f a), ?_⟩
  funext b
  change coeff (expBox w b) (∑ a : (∀ i, Fin (w i)), monomial (expBox w a) (f a)) = f b
  rw [map_sum]
  simp [coeff_monomial, (expBox_injective w).eq_iff, eq_comm]

noncomputable def seriesPart (w : ι → ℕ) (f : MvPowerSeries ι K) (i : ι) :
    MvPowerSeries ι K := by
  classical
  exact fun e => if h : ∃ j, w j ≤ e j then
    if Classical.choose h = i then coeff e f else 0 else 0

theorem part_dvd (w : ι → ℕ) (f : MvPowerSeries ι K) (i : ι) :
    (X i : MvPowerSeries ι K)^w i ∣ seriesPart w f i := by
  classical
  rw [X_pow_dvd_iff]
  intro e he
  change (if h : ∃ j, w j ≤ e j then
    if Classical.choose h = i then coeff e f else 0 else 0) = 0
  by_cases h : ∃ j, w j ≤ e j
  · have hc := Classical.choose_spec h
    have hn : Classical.choose h ≠ i := by
      intro hi
      rw [hi] at hc
      exact (Nat.not_le_of_lt he) hc
    simp [h,hn]
  · simp [h]

theorem completedCoeffs_ker (w : ι → ℕ) :
    LinearMap.ker (completedCoeffs (K := K) w) =
      (completedIdeal (K := K) w).restrictScalars K := by
  classical
  ext f
  change completedCoeffs w f = 0 ↔ f ∈ completedIdeal w
  constructor
  · intro hf
    have hsum : (∑ i, seriesPart w f i) = f := by
      ext e
      rw [map_sum]
      by_cases h : ∃ j, w j ≤ e j
      · simp [seriesPart, coeff_apply, h, eq_comm]
      · have he : ∀ i, e i < w i := by
          intro i
          by_contra hn
          exact h ⟨i,Nat.le_of_not_gt hn⟩
        let a : ∀ i, Fin (w i) := fun i => ⟨e i, he i⟩
        have heq : expBox w a = e := by ext i; rfl
        have hz : coeff (expBox w a) f = 0 := congrFun hf a
        rw [heq] at hz
        rw [hz]
        apply Finset.sum_eq_zero
        intro i hi
        change (if hc : ∃ j, w j ≤ e j then
          if Classical.choose hc = i then coeff e f else 0 else 0) = 0
        simp [h]
    rw [← hsum]
    apply Submodule.sum_mem
    intro i hi
    obtain ⟨g,hg⟩ := part_dvd w f i
    rw [hg, mul_comm]
    exact (completedIdeal w).mul_mem_left g (Ideal.subset_span ⟨i,rfl⟩)
  · intro hf
    unfold completedIdeal at hf
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
    funext a
    change coeff (expBox w a) (∑ i, c i * X i ^ w i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    apply (X_pow_dvd_iff.mp ?_ ) _ (a i).isLt
    exact ⟨c i, mul_comm _ _⟩

noncomputable def completedQuotEquiv (w : ι → ℕ) :
    (MvPowerSeries ι K ⧸ completedIdeal (K := K) w) ≃ₗ[K] ((∀ i, Fin (w i)) → K) := by
  have e := (completedCoeffs (K := K) w).quotKerEquivOfSurjective (completedCoeffs_surjective (K := K) w)
  rw [completedCoeffs_ker] at e
  exact (Submodule.Quotient.restrictScalarsEquiv K (completedIdeal (K := K) w)).symm.trans e

theorem completedQuot_finrank (w : ι → ℕ) :
    Module.finrank K (MvPowerSeries ι K ⧸ completedIdeal (K := K) w) = ∏ i, w i := by
  classical
  rw [(completedQuotEquiv (K := K) w).finrank_eq, Module.finrank_pi, Fintype.card_pi]
  simp

section Diagonal
variable [CharZero K]
open GSTNativeJacobianPulse

theorem completed_diagonal_ideal (w : ι → ℕ) :
    jacIdeal (∑ i, (X i : MvPowerSeries ι K) ^ (w i+1))
      (fun i => ((w i+1 : ℕ) : MvPowerSeries ι K) * X i ^ w i) =
        completedIdeal (K := K) w := by
  have hv : ∀ i : ι,
      ((w i+1 : ℕ) : MvPowerSeries ι K) *
        MvPowerSeries.C (((w i+1 : ℕ) : K)⁻¹) = 1 := by
    intro i
    have hn : ((w i+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (w i)
    calc
      _ = MvPowerSeries.C (((w i+1 : ℕ) : K) * (((w i+1 : ℕ) : K)⁻¹)) := by
        rw [map_mul, map_natCast]
      _ = 1 := by rw [mul_inv_cancel₀ hn, map_one]
  have h := diagonal_potential_jacIdeal
    (fun i : ι => (X i : MvPowerSeries ι K))
    (fun i => w i+1)
    (fun i => MvPowerSeries.C (((w i+1 : ℕ) : K)⁻¹))
    (by intro i; omega) hv
  simpa only [Nat.add_sub_cancel, completedIdeal] using h

theorem completed_diagonal_finrank (w : ι → ℕ) :
    Module.finrank K (MvPowerSeries ι K ⧸
      jacIdeal (∑ i, (X i : MvPowerSeries ι K) ^ (w i+1))
        (fun i => ((w i+1 : ℕ) : MvPowerSeries ι K) * X i ^ w i)) =
        ∏ i, w i := by
  rw [completed_diagonal_ideal]
  exact completedQuot_finrank (K := K) w

/-- Transport the exact length to an independently identified completed
normal chart. The algebra equivalence and derivative-row comparison are
geometric receipts, not consequences of this algebra lemma. -/
theorem transported_completed_jacobian_finrank
    {A : Type*} [CommRing A] [Algebra K A]
    (e : A ≃ₐ[K] MvPowerSeries ι K) (f : A) (g : ι → A)
    (w : ι → ℕ)
    (hf : e f = ∑ i, (X i : MvPowerSeries ι K) ^ (w i+1))
    (hg : ∀ i, e (g i) =
      ((w i+1 : ℕ) : MvPowerSeries ι K) * X i ^ w i) :
    Module.finrank K (A ⧸ jacIdeal f g) = ∏ i, w i := by
  have hm : Ideal.map (e : A →+* MvPowerSeries ι K) (jacIdeal f g) =
      completedIdeal (K := K) w := by
    rw [map_jacIdeal]
    change jacIdeal (e f) (fun i => e (g i)) = _
    rw [hf]
    have hrow : (fun i => e (g i)) =
      fun i => ((w i+1 : ℕ) : MvPowerSeries ι K) * X i ^ w i := funext hg
    rw [hrow]
    exact completed_diagonal_ideal w
  exact (Ideal.quotientEquivAlg (jacIdeal f g) (completedIdeal (K := K) w)
    e hm.symm).toLinearEquiv.finrank_eq.trans (completedQuot_finrank (K := K) w)

end Diagonal

end GSTNativeCompletedBoxLength
