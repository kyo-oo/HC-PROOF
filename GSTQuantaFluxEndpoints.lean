import GSTQuantaFluxSourceLaw
import GSTComponentCohomologyZero
import GSTClassicalHodgeCodimensionZeroFundamentalCycle

/-! Research draft; full Hodge spine compilation pending. Honest endpoint
receipts remain separate from arbitrary bare records. Degree-zero actual
component indicator and above-dimension vanishing cannot be assumed just
from finite codimension cycle support. -/
noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation GSTComponentCohomologyZero
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTGlobalPulseSeparation GSTQuantaFluxSourceLaw
open scoped BigOperators
namespace GSTQuantaFluxEndpoints
variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V)
def DetectAt (P : ∀ p : ℕ, Set (codimensionCycles V.X p)) (p : ℕ) : Prop :=
  ∀ (ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (alpha : RationalSingularCohomology H.analytification (2*p)),
    alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ell alpha ≠ 0 →
    ∃ Z ∈ P p, ell (H.cycleClass p Z) ≠ 0

theorem zero_component_pulse (P : ∀ p : ℕ, Set (codimensionCycles V.X p))
    (hc : ∀ c : ZerothHomotopy ↥H.analytification.space,
      ∃ x : CodimensionPoint V.X 0, codimensionPointCycle V.X 0 x ∈ P 0 ∧
        componentCohomologyZeroEquiv H.analytification (H.cycleClass 0 (codimensionPointCycle V.X 0 x)) c = 1 ∧
        ∀ z, z ≠ c → componentCohomologyZeroEquiv H.analytification (H.cycleClass 0 (codimensionPointCycle V.X 0 x)) z = 0) :
    DetectAt H P 0 := by
  classical
  choose x hx hdiag hoff using hc
  letI : Finite (CodimensionPoint V.X 0) := Set.finite_coe_iff.mp (finite_coheight_zero V)
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    have h := hdiag a
    rw [hab, hoff b a hne] at h
    exact zero_ne_one h
  letI : Finite (ZerothHomotopy ↥H.analytification.space) := Finite.of_injective x hinj
  letI : Fintype (ZerothHomotopy ↥H.analytification.space) := Fintype.ofFinite _
  intro ell alpha _ hsee
  let E := componentCohomologyZeroEquiv H.analytification
  have he : alpha = ∑ c, E alpha c • H.cycleClass 0 (codimensionPointCycle V.X 0 (x c)) := by
    apply E.injective
    rw [map_sum]
    funext d
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single d]
    · change E alpha d = E alpha d • componentCohomologyZeroEquiv H.analytification (H.cycleClass 0 (codimensionPointCycle V.X 0 (x d))) d
      rw [hdiag d, smul_eq_mul, mul_one]
    · intro j hj hne
      change E alpha j • componentCohomologyZeroEquiv H.analytification (H.cycleClass 0 (codimensionPointCycle V.X 0 (x j))) d = 0
      rw [hoff j d (Ne.symm hne), smul_zero]
    · simp
  by_contra hnone
  apply hsee
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro c hc'
  have h0 : ell (H.cycleClass 0 (codimensionPointCycle V.X 0 (x c))) = 0 := by
    by_contra hn
    exact hnone ⟨_,hx c,hn⟩
  simp [h0]

theorem detect_of_vanishing (P : ∀ p : ℕ, Set (codimensionCycles V.X p)) (p : ℕ)
    (hdead : Subsingleton (RationalSingularCohomology H.analytification (2*p))) : DetectAt H P p := by
  intro ell alpha ha hn
  have hz : alpha = 0 := hdead.elim _ _
  exact False.elim (hn (by rw [hz,map_zero]))

theorem source_of_positive_bounded_and_endpoints (P : ∀ p : ℕ, Set (codimensionCycles V.X p)) (d : ℕ)
    (hzero : DetectAt H P 0) (hmid : ∀ p, 0<p → p≤d → DetectAt H P p)
    (hvanish : ∀ p, d<p → Subsingleton (RationalSingularCohomology H.analytification (2*p))) : SourceLaw H P := by
  intro p
  by_cases h0 : p=0
  · subst p; exact hzero
  · by_cases hp : p≤d
    · exact hmid p (Nat.pos_of_ne_zero h0) hp
    · exact detect_of_vanishing H P p (hvanish p (Nat.lt_of_not_ge hp))
end GSTQuantaFluxEndpoints
