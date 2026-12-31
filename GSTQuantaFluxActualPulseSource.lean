import GSTQuantaFluxSourceLaw
import GSTNativeComplexGlobalEncoder
/-! Draft glue to the existing QFSL/Hodge semantics. Its full legacy
import cone has not yet been directly checked. The all-grade geometry
certificate is independently verified; no Hodge source is assumed. -/
noncomputable section
namespace GSTQuantaFluxActualPulseSource
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation
open GSTNativeAllGradePulseEncoder GSTNativeComplexGlobalEncoder
open GSTGeometricRealizationStage2G GSTQuantaFluxSourceLaw
open GSTClassicalHodgeExactClayStatement
attribute [local instance] MvPolynomial.gradedAlgebra
variable (V : SmoothProjectiveComplexScheme)
local instance : IsClosedImmersion V.projective.immersion := V.projective.closedImmersion
local instance : V.X.IsSeparated := by
  constructor
  rw [← CategoryTheory.Limits.terminal.comp_from V.projective.immersion]
  infer_instance

/-- This set is defined by a true homogeneous polynomial and true local
Jacobian lengths, not by the desired Hodge read. -/
def PulseCollection (p : ℕ) : Set (codimensionCycles V.X p) :=
  { Z | ActualGradePulse (e:=V.projective.immersion) (g:=V.structureMap)
    p (Z : AlgebraicCycle V.X ℚ) }

theorem atom_mem (p : ℕ) (x : CodimensionPoint V.X p) :
    codimensionPointCycle V.X p x ∈ PulseCollection V p :=
  actual_original_X_atom V x.1 p x.2

theorem actual_pulse_range_cover (H : HodgeBigradedBettiData V) :
    ∀ p, LinearMap.range (H.cycleClass p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' PulseCollection V p) :=
  rangeCover_of_atom_classes H (PulseCollection V)
    (fun p x => ⟨codimensionPointCycle V.X p x, atom_mem V p x, rfl⟩)

theorem actual_source_iff_hodge (H : HodgeBigradedBettiData V) :
    SourceLaw H (PulseCollection V) ↔ EveryHodgeClassIsRationalAlgebraic H :=
  source_iff_hodge_of_atom_classes H (PulseCollection V)
    (fun p x => ⟨codimensionPointCycle V.X p x, atom_mem V p x, rfl⟩)

end GSTQuantaFluxActualPulseSource
