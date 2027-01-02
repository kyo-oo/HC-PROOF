import GLMProposed.GLMS38W06
import GSTClassicalHodgeFiniteClosedCorrespondenceOperator
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-!
# GLM-PROPOSED — LEAN-UNCHECKED (session 039, integrator)
GLMS39W00.lean — the scalar test of one letter on the original `X` (BOSS's smaller problem).

* `scalarTest z q R` — the single scalar `∑ i, q i (cl (R.geometry.nativeOperator p (z i)))`.
* `ScalarHit z q` — there is ONE realized carrier `R` with a nonzero scalar.
* `cycleClass_nativeOperator` — THE BRIDGE: the native side of a realized carrier computes its
  cohomology operator on EVERY actual codimension-`p` cycle (point realization + linearity +
  the owner's finite presentation of cycles; no assumption on the cycle class).
* `scalarTest_of_line`, `cohomologyOperator_B`, `ne_zero_of_scalar` — when the word of `R` sends
  every bank class into the line `ℚ • y`, the scalar is the coefficient of that word's output on
  `B = ∑ i, q i y • z i` along `y`; a nonzero scalar means the word does not kill `B`.

No placeholders, no decision procedures, no new axiom. The target is not touched.
-/

open GSTProjectiveOverC
open AlgebraicGeometry
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeCoherentNativeDescent
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTPermanentDivision.S

namespace GLMS39W00

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ} {n : ℕ}

/-- **The scalar test.** For a bank `z` of native cycles, functionals `q` on the cohomology and
ONE realized carrier `R` on the original `X`: the sum of the readings of the native images of
the bank under `R`. -/
def scalarTest (z : Fin n → codimensionCycles V.X p)
    (q : Fin n → (RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ))
    (R : RealizedFiniteClosedCorrespondence V H p) : ℚ :=
  ∑ i, q i (H.cycleClass p (R.geometry.nativeOperator p (z i)))

/-- **The hit:** some realized carrier has a nonzero scalar. -/
def ScalarHit (z : Fin n → codimensionCycles V.X p)
    (q : Fin n → (RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)) : Prop :=
  ∃ R : RealizedFiniteClosedCorrespondence V H p, scalarTest z q R ≠ 0

/-- **THE BRIDGE.** For a realized carrier `R`, the class of the native image of ANY actual
codimension-`p` cycle is the image of its class under `R`'s cohomology operator. Proof: the
owner's `nativeOperator_point` gives this on unit point cycles, `R.realizes_on_points` is exactly
that statement, and the unit point cycles span every actual cycle (`GLMS38W06.points_span_top`). -/
theorem cycleClass_nativeOperator (R : RealizedFiniteClosedCorrespondence V H p)
    (Z : codimensionCycles V.X p) :
    H.cycleClass p (R.geometry.nativeOperator p Z) =
      R.cohomologyOperator (H.cycleClass p Z) := by
  have key : ∀ y : codimensionCycles V.X p,
      H.cycleClass p (R.geometry.nativeOperator p y) =
        R.cohomologyOperator (H.cycleClass p y) := by
    intro y
    have hy : y ∈ Submodule.span ℚ (Set.range (codimensionPointCycle V.X p)) :=
      Submodule.eq_top_iff'.mp (GLMS38W06.points_span_top V p) y
    induction hy using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨w, rfl⟩ := hx
        rw [FiniteClosedCorrespondence.nativeOperator_point]
        exact R.realizes_on_points w
    | zero => simp
    | add x z _ _ hx hz =>
        simp only [map_add]
        rw [hx, hz]
    | smul a x _ hx =>
        simp only [map_smul]
        rw [hx]
  exact key Z

/-- **The scalar is a cohomological scalar.** It equals `∑ i, q i (T (cl (z i)))` for the
cohomology operator `T` of `R`. -/
theorem scalarTest_eq (z : Fin n → codimensionCycles V.X p)
    (q : Fin n → (RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ))
    (R : RealizedFiniteClosedCorrespondence V H p) :
    scalarTest z q R =
      ∑ i, q i (R.cohomologyOperator (H.cycleClass p (z i))) :=
  Finset.sum_congr rfl fun i _ => by rw [cycleClass_nativeOperator]

/-- **Line case.** If the word of `R` sends every bank class into the line `ℚ • cl c`
(`T (cl (z i)) = a i • cl c`), the scalar is `∑ i, a i * q i (cl c)`. -/
theorem scalarTest_of_line (z : Fin n → codimensionCycles V.X p)
    (q : Fin n → (RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ))
    (R : RealizedFiniteClosedCorrespondence V H p) (c : codimensionCycles V.X p)
    (a : Fin n → ℚ)
    (hline : ∀ i, R.cohomologyOperator (H.cycleClass p (z i)) = a i • H.cycleClass p c) :
    scalarTest z q R = ∑ i, a i * q i (H.cycleClass p c) := by
  rw [scalarTest_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hline i, map_smul]
  simp

/-- **The word's output on `B`.** With `B := ∑ i, q i (cl c) • z i`, the word of `R` sends
`cl B` into the line with coefficient exactly the scalar. -/
theorem cohomologyOperator_B (z : Fin n → codimensionCycles V.X p)
    (q : Fin n → (RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ))
    (R : RealizedFiniteClosedCorrespondence V H p) (c : codimensionCycles V.X p)
    (a : Fin n → ℚ)
    (hline : ∀ i, R.cohomologyOperator (H.cycleClass p (z i)) = a i • H.cycleClass p c) :
    R.cohomologyOperator (H.cycleClass p (∑ i, q i (H.cycleClass p c) • z i)) =
      scalarTest z q R • H.cycleClass p c := by
  rw [map_sum]
  have hterm : ∀ i : Fin n,
      R.cohomologyOperator (H.cycleClass p (q i (H.cycleClass p c) • z i)) =
        (a i * q i (H.cycleClass p c)) • H.cycleClass p c := by
    intro i
    rw [map_smul, hline i, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.smul_sum,
    scalarTest_of_line z q R c a hline]
  simp

/-- **A nonzero scalar defeats the silence.** In the line case, if `cl c ≠ 0` and the scalar is
nonzero, the word of `R` does NOT kill `B`: its output on `B` is nonzero. -/
theorem ne_zero_of_scalar (z : Fin n → codimensionCycles V.X p)
    (q : Fin n → (RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ))
    (R : RealizedFiniteClosedCorrespondence V H p) (c : codimensionCycles V.X p)
    (a : Fin n → ℚ)
    (hline : ∀ i, R.cohomologyOperator (H.cycleClass p (z i)) = a i • H.cycleClass p c)
    (hy : H.cycleClass p c ≠ 0) (hS : scalarTest z q R ≠ 0) :
    R.cohomologyOperator (H.cycleClass p (∑ i, q i (H.cycleClass p c) • z i)) ≠ 0 := by
  rw [cohomologyOperator_B z q R c a hline]
  exact smul_ne_zero hS hy

end GLMS39W00

#print axioms GLMS39W00.cycleClass_nativeOperator
#print axioms GLMS39W00.scalarTest_eq
#print axioms GLMS39W00.scalarTest_of_line
#print axioms GLMS39W00.cohomologyOperator_B
#print axioms GLMS39W00.ne_zero_of_scalar
