import GSTNativePhaseReturnCore
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-! Specialization of the genuine weighted finite-support return to
Mathlib's actual algebraic cycle pushforward, with grade-matched residue
degree coefficients. No cohomological naturality premise. -/
noncomputable section
namespace GSTNativePhaseReturnFirewall
open scoped BigOperators
open AlgebraicGeometry CategoryTheory
attribute [local instance] Classical.decEq Classical.propDecidable

variable {X Y : Scheme.{0}} {I G : Type*} [Fintype I] [Fintype G]

abbrev signedBank (x : I × G → X) (w : I × G → ℚ) : AlgebraicCycle X ℚ :=
  GSTNativePhaseReturnCore.signedBank x w

theorem actual_return_eval (f : X ⟶ Y) [QuasiCompact f]
    {N : Type*} [DecidableEq N] (wx : X → N) (wy : Y → N)
    (x : I × G → X) (hx : Function.Injective x)
    (w : I × G → ℚ) (y : Y) :
    AlgebraicCycle.map f wx wy (signedBank x w) y =
      ∑ t, if f.base (x t) = y then
        w t * (AlgebraicCycle.mapCoeff f wx wy (x t) : ℚ) else 0 :=
  GSTNativePhaseReturnCore.actual_return_eval f f.isSpectralMap
    (fun u => (AlgebraicCycle.mapCoeff f wx wy u : ℚ)) x hx w y

theorem actual_phase_return_zero (f : X ⟶ Y) [QuasiCompact f]
    {N : Type*} [DecidableEq N] (wx : X → N) (wy : Y → N)
    (x : I × G → X) (hx : Function.Injective x)
    (w : I × G → ℚ) (dest : I → Y) (d : I → ℕ)
    (hdest : ∀ i g, f.base (x (i,g)) = dest i)
    (hdeg : ∀ i g, AlgebraicCycle.mapCoeff f wx wy (x (i,g)) = d i)
    (hw : ∀ i, ∑ g, w (i,g) = 0) :
    AlgebraicCycle.map f wx wy (signedBank x w) = 0 := by
  exact GSTNativePhaseReturnCore.actual_phase_return_zero f f.isSpectralMap
    (fun u => (AlgebraicCycle.mapCoeff f wx wy u : ℚ))
    x hx w dest (fun i => (d i : ℚ)) hdest
    (fun i g => by rw [hdeg i g]) hw

theorem actual_return_forces_geometric_phase_break (f : X ⟶ Y) [QuasiCompact f]
    {N : Type*} [DecidableEq N] (wx : X → N) (wy : Y → N)
    (x : I × G → X) (hx : Function.Injective x)
    (w : I × G → ℚ) (dest : I → Y) (d : I → ℕ)
    (hw : ∀ i, ∑ g, w (i,g) = 0)
    (q : AlgebraicCycle Y ℚ →+ ℚ)
    (hread : q (AlgebraicCycle.map f wx wy (signedBank x w)) ≠ 0) :
    (∃ i g, f.base (x (i,g)) ≠ dest i) ∨
    (∃ i g, AlgebraicCycle.mapCoeff f wx wy (x (i,g)) ≠ d i) := by
  classical
  by_contra! h
  apply hread
  rw [actual_phase_return_zero f wx wy x hx w dest d h.1 h.2 hw, map_zero]

#print axioms actual_return_eval
#print axioms actual_phase_return_zero
#print axioms actual_return_forces_geometric_phase_break
end GSTNativePhaseReturnFirewall
