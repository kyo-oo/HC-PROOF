import GSTNativeCompletedBoxLength
import GSTNativeFiniteJetDescent
import GSTNativeBoxNilpotence

/-! Native finite-depth comparison of actual Jacobian quotient with exact
completed-axis box. Only a finite truncation receipt is needed. -/
namespace GSTNativeCompletedJetJacobian
open GSTNativeJacobianPulse GSTNativeCompletedBoxLength GSTNativeFiniteJetDescent
open scoped BigOperators
open MvPowerSeries
variable {A ι K : Type*} [CommRing A] [Fintype ι] [Field K] [Algebra K A] [CharZero K]

theorem finite_jet_diagonal_jacobian_finrank
    (φ : A →ₐ[K] MvPowerSeries ι K) (f : A) (g : ι → A) (w : ι → ℕ)
    (Q : Ideal (MvPowerSeries ι K))
    (hs : Function.Surjective ((Ideal.Quotient.mk Q).comp φ.toRingHom))
    (hcon : Ideal.comap φ.toRingHom Q ≤ jacIdeal f g)
    (hQ : Q ≤ completedIdeal (K := K) w)
    (hf : φ f = ∑ i, (X i : MvPowerSeries ι K)^(w i+1))
    (hg : ∀ i, φ (g i) = ((w i+1 : ℕ) : MvPowerSeries ι K)*X i^w i) :
    Module.finrank K (A ⧸ jacIdeal f g) = ∏ i, w i := by
  have hm : Ideal.map φ.toRingHom (jacIdeal f g) = completedIdeal (K := K) w := by
    rw [map_jacIdeal]
    change jacIdeal (φ f) (fun i => φ (g i)) = _
    rw [hf]
    have hr : (fun i => φ (g i)) = fun i => ((w i+1 : ℕ) : MvPowerSeries ι K)*X i^w i := funext hg
    rw [hr]
    exact completed_diagonal_ideal w
  have hQ' : Q ≤ Ideal.map φ.toRingHom (jacIdeal f g) := by rwa [hm]
  calc
    _ = Module.finrank K (MvPowerSeries ι K ⧸ Ideal.map φ.toRingHom (jacIdeal f g)) :=
      finiteJet_finrank φ (jacIdeal f g) Q hs hcon hQ'
    _ = ∏ i, w i := by rw [hm]; exact completedQuot_finrank (K := K) w

theorem completed_normal_depth (w : ι → ℕ) :
    (Ideal.span (Set.range fun i => (X i : MvPowerSeries ι K))) ^ (1 + ∑ i, (w i - 1)) ≤
      completedIdeal (K := K) w := by
  apply GSTNativeBoxNilpotence.generated_axis_depth_any
  intro i
  exact Ideal.subset_span ⟨i,rfl⟩

end GSTNativeCompletedJetJacobian
