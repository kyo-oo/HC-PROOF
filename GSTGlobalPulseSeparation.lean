import GSTHodgeProofSpine
import GSTClassicalHodgeAtomicAnnihilator

/-! # Native global pulse separation (GPS)

A source-consumption adapter only. Instantiate P with independently
authenticated actual global grade-p pulse cycles and verified endpoint
collections. No witness of GPS is asserted in this file; in particular
P is not defined to contain a prescribed Hodge class. The imported
annihilator lemma is only rational linear separation, not a geometric
source theorem. The original GSTHypothesis and its implication remain
unchanged.
-/
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeExactClayStatement GSTClassicalHodgeAtomicAnnihilator

namespace GSTGlobalPulseSeparation
variable {V : SmoothProjectiveComplexScheme}
variable (H : HodgeBigradedBettiData V)

def GPS (P : ∀ p : Nat, Set (codimensionCycles V.X p)) : Prop :=
  ∀ (p : Nat) (ell : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (alpha : RationalSingularCohomology H.analytification (2*p)),
    alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) → ell alpha ≠ 0 →
      ∃ Z ∈ P p, ell (H.cycleClass p Z) ≠ 0

theorem gps_pulseSpan (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (h : GPS H P) (p : Nat) :
    rationalHodgeSubspace (H.hodgeBigrading p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' P p) := by
  classical
  intro alpha ha
  by_contra hnot
  obtain ⟨ell, hkill, hsee⟩ :=
    exists_linearFunctional_separating_submodule
      (Submodule.span ℚ ((H.cycleClass p) '' P p)) alpha hnot
  obtain ⟨Z,hZ,hz⟩ := h p ell alpha ha hsee
  exact hz (hkill _ (Submodule.subset_span ⟨Z,hZ,rfl⟩))

theorem gps_to_hodge (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (h : GPS H P) : EveryHodgeClassIsRationalAlgebraic H := by
  classical
  intro p alpha ha
  by_cases hm : alpha ∈ LinearMap.range (H.cycleClass p)
  · rcases hm with ⟨Z, hZ⟩
    exact ⟨Z, hZ⟩
  · obtain ⟨ell, hkill, hsee⟩ :=
      exists_linearFunctional_separating_submodule
        (LinearMap.range (H.cycleClass p)) alpha hm
    obtain ⟨Z, _, hz⟩ := h p ell alpha ha hsee
    exact False.elim (hz (hkill _ ⟨Z, rfl⟩))

def FamilyPulseCollection := ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
  Set (codimensionCycles V.X p)

theorem gps_family_to_hodge (data : GSTHodgeProofSpine.HodgeDataFamily)
    (P : FamilyPulseCollection) (h : ∀ V, GPS (data V) (P V)) :
    GSTHodgeProofSpine.HodgeConclusion data := by
  intro V
  have hc := gps_to_hodge (data V) (P V) (h V)
  exact ⟨hc, (rationalAlgebraic_iff_finiteRationalCombination (data V)).mp hc⟩

#print axioms gps_pulseSpan
#print axioms gps_family_to_hodge

end GSTGlobalPulseSeparation
