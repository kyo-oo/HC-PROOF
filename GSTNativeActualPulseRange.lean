import GSTNativeStalkPacket
import GSTCompactNativeCyclePresentation
import GSTNativeComplexGlobalEncoder

/-! Independent native cycle-range bridge with no Hodge-spine dependency.
The actual global geometric encoder covers every existing native atom,
so finite native packets and the span of authentic whole pulse reads have
exactly the same image under any independently supplied cycle read. -/
noncomputable section
namespace GSTNativeActualPulseRange
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTNativeStalkPacket GSTNativeAllGradePulseEncoder GSTNativeComplexGlobalEncoder
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable (V : SmoothProjectiveComplexScheme)
local instance : IsClosedImmersion V.projective.immersion := V.projective.closedImmersion
local instance : V.X.IsSeparated := by
  constructor
  rw [← CategoryTheory.Limits.terminal.comp_from V.projective.immersion]
  infer_instance
local instance : CompactSpace V.X := smoothProjectiveCompactSpace V

def pulseSet (p : ℕ) : Set (codimensionCycles V.X p) :=
  { Z | ActualGradePulse (e:=V.projective.immersion) (g:=V.structureMap)
    p (Z : AlgebraicCycle V.X ℚ) }

theorem genuine_atom_mem (p : ℕ) (x : CodimensionPoint V.X p) :
    codimensionPointCycle V.X p x ∈ pulseSet V p :=
  actual_original_X_atom V x.1 p x.2

/-- Reuse the established native stalk read to reconstruct the entire
actual compact codimension packet, without importing the semantic Hodge
normal-form layer. -/
theorem packet_roundtrip (p : ℕ) (Z : codimensionCycles V.X p) :
    realizeFiniteCodimensionPresentation V.X p (presentationOfNativeCycle V.X p Z) = Z := by
  apply Subtype.ext
  ext y
  by_cases hy : Order.coheight y = p
  · let x : CodimensionPoint V.X p := ⟨y,hy⟩
    change pointRead x (realizeFiniteCodimensionPresentation V.X p
      (presentationOfNativeCycle V.X p Z)) = pointRead x Z
    rw [pointRead_realize]
    rfl
  · have hz : (Z : AlgebraicCycle V.X ℚ) y = 0 := by
      by_contra h
      exact hy (Z.2 h)
    have hnew : (realizeFiniteCodimensionPresentation V.X p
      (presentationOfNativeCycle V.X p Z) : AlgebraicCycle V.X ℚ) y = 0 := by
      by_contra h
      exact hy ((realizeFiniteCodimensionPresentation V.X p
        (presentationOfNativeCycle V.X p Z)).2 h)
    rw [hz,hnew]

theorem actual_pulse_range_eq {M : Type} [AddCommGroup M] [Module ℚ M]
    (p : ℕ) (cl : codimensionCycles V.X p →ₗ[ℚ] M) :
    LinearMap.range cl = Submodule.span ℚ (cl '' pulseSet V p) := by
  apply le_antisymm
  · rintro _ ⟨Z,rfl⟩
    rw [← packet_roundtrip V p Z, linearMap_realizeFiniteCodimensionPresentation]
    unfold Finsupp.sum
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨codimensionPointCycle V.X p x,genuine_atom_mem V p x,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨Z,_,rfl⟩
    exact ⟨Z,rfl⟩

#print axioms genuine_atom_mem
#print axioms packet_roundtrip
#print axioms actual_pulse_range_eq
end GSTNativeActualPulseRange
