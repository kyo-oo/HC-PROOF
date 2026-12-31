import GSTProjectiveOverC
import GSTNativeAllGradePulseEncoder
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! Actual bundled smooth projective complex variety specialization of the
native global pencil encoder. The projective witness is the original one,
not a reconstructed carrier. -/
noncomputable section
namespace GSTNativeComplexGlobalEncoder
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open GSTProjectiveOverC GSTNativeGlobalPencilEncoder
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable (V : SmoothProjectiveComplexScheme)
local instance : Uncountable ℂ := Complex.ofReal_injective.uncountable

local instance : IsClosedImmersion V.projective.immersion := V.projective.closedImmersion

local instance : V.X.IsSeparated := by
  constructor
  rw [← terminal.comp_from V.projective.immersion]
  infer_instance

/-- The actual owner's bundled over-base equation is the genuine scalar
receipt in the global encoder. -/
theorem original_over_base :
    V.projective.immersion ≫ GSTNativeProjectiveScalar.projectiveBase = V.structureMap :=
  V.projective.over_base

-- The unconditional global finite-bank theorem is imported from the exact
-- point-matrix construction and uses no Hodge source assumption.
theorem actual_original_X_bank_encoder (S : Finset V.X) (p : ℕ) (hp : 0 < p)
    (hgrade : ∀ x ∈ S, Order.coheight x = p) :
    ExactBankEncoder (e:=V.projective.immersion) (g:=V.structureMap) S p := by
  exact actual_global_bank_encoder S p hp hgrade (original_over_base V)

theorem actual_original_X_atom (x : V.X) (p : ℕ) (hx : Order.coheight x = p) :
    GSTNativeAllGradePulseEncoder.ActualGradePulse (e:=V.projective.immersion) (g:=V.structureMap)
      p (Function.locallyFinsuppWithin.single x (1 : ℚ)) :=
  GSTNativeAllGradePulseEncoder.actual_grade_atom x p hx (original_over_base V)

#print axioms actual_original_X_bank_encoder
#print axioms actual_original_X_atom
end GSTNativeComplexGlobalEncoder
