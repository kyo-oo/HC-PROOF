import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! GST-native common-grade mask as actual ideal-sheaf support.
This is a global coherent ideal pulse, not a hypersurface Jacobian of one section. -/
noncomputable section
open AlgebraicGeometry
namespace GSTNativeCoherentIdealPulse
open TopologicalSpace

def closurePulse (X : Scheme) (x : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩

theorem closurePulse_support (X : Scheme) (x : X) :
    (closurePulse X x).support = ⟨closure {x}, isClosed_closure⟩ := by
  ext y
  simp [closurePulse]

set_option backward.isDefEq.respectTransparency false in
theorem closurePulse_chart (X : Scheme) (U : X.affineOpens)
    (P : PrimeSpectrum Γ(X,U)) :
    (closurePulse X (U.2.fromSpec P)).ideal U = P.asIdeal := by
  rw [closurePulse, Scheme.IdealSheafData.vanishingIdeal_ideal]
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' closure {U.2.fromSpec P}) = P.asIdeal
  rw [U.2.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      U.2.fromSpec.continuous]
  rw [show U.2.fromSpec ⁻¹' ({U.2.fromSpec P} : Set X) = {P} by
      ext q
      simp [U.2.fromSpec.isOpenEmbedding.injective.eq_iff]]
  rw [PrimeSpectrum.vanishingIdeal_closure, PrimeSpectrum.vanishingIdeal_singleton]

theorem closurePulse_chart_unit (X : Scheme) (U : X.affineOpens)
    (P : PrimeSpectrum Γ(X,U)) :
    Ideal.map (algebraMap _ (Localization.AtPrime P.asIdeal))
      ((closurePulse X (U.2.fromSpec P)).ideal U) =
    IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) := by
  rw [closurePulse_chart, IsLocalization.AtPrime.map_eq_maximalIdeal]

end GSTNativeCoherentIdealPulse

#print axioms GSTNativeCoherentIdealPulse.closurePulse_support
#print axioms GSTNativeCoherentIdealPulse.closurePulse_chart
#print axioms GSTNativeCoherentIdealPulse.closurePulse_chart_unit
