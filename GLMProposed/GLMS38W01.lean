import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
import GSTClassicalHodgeCoherentNativeDescent

/-!
# GLM-PROPOSED — LEAN-UNCHECKED (session 038, W1)

The typed target of session 038 on the ORIGINAL `X = V.X`, with the owner's cycle and
pair definitions, plus the linear-extension lemma "point identities suffice".

* `codimensionCycles V.X p` is a `Submodule ℚ (AlgebraicCycle V.X ℚ)` (Stage 2D :42);
  its elements are actual native rational cycles supported on coheight-`p` points.
* An ACTUAL codimension-`p` point is `x : CodimensionPoint V.X p` (a coheight-`p` point
  of `V.X`, Stage 2D-presentation :33) with unit cycle `codimensionPointCycle V.X p x`.
* By the owner's `finiteNativeEquiv V p` the unit point cycles span the whole submodule,
  so identities on point cycles extend to EVERY actual codimension-`p` cycle (no
  off-range statement is made anywhere).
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

namespace GLMS38W01

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- **The point identity** of one read `r` and one realized word `W` with the output
cycle `c` (owner's `RealizedCorrespondenceWord`): at EVERY actual codimension-`p` point
of `V.X`, the word's cohomology operator sends the unit point class to `r (·) • cl c`. -/
def PointIdentity (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p) (W : RealizedCorrespondenceWord V H p) : Prop :=
  ∀ x : CodimensionPoint V.X p,
    (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
      r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c

/-- **The deliverable for FIXED actual cycles** `B`, `c` (BOSS's quantifier order: fix
`B` and `c`, then produce ONE read and ONE word): one read `r` that sees `B`, and one
realized word `W` with the point identity for the output cycle `c`. -/
def DeliverableFor (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) (B c : codimensionCycles V.X p)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (W : RealizedCorrespondenceWord V H p) : Prop :=
  r (H.cycleClass p B) ≠ 0 ∧ PointIdentity V H p r c W

/-- **The typed target** (session 038), as a proposition (identical to W6's
`DeliverableHolds`). On the original `X = V.X`: for EVERY pair of actual cycles `B c`
with `cl B ≠ 0`, `cl c ≠ 0`, `cl c` Hodge there are ONE read `r` and ONE realized word
`W` (owner's `RealizedCorrespondenceWord`) such that `r (cl B) ≠ 0` and the point
identity holds at EVERY actual codimension-`p` point of `V.X`. -/
def DeliverableHolds (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∀ B c : codimensionCycles V.X p, H.cycleClass p B ≠ 0 → H.cycleClass p c ≠ 0 →
    H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
    ∃ r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
      ∃ W : RealizedCorrespondenceWord V H p, DeliverableFor V H p B c r W

/-- Every actual codimension-`p` cycle is a finite ℚ-combination of genuine unit
point cycles: the unit point cycles span the whole Stage-2D submodule (owner's
compact presentation equivalence `finiteNativeEquiv V p`). -/
theorem pointCycles_span (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    codimensionCycles V.X p ≤
      Submodule.span ℚ
        (Set.range fun x : CodimensionPoint V.X p =>
          (codimensionPointCycle V.X p x : AlgebraicCycle V.X ℚ)) := by
  intro Z hZ
  obtain ⟨φ, hφ⟩ := (finiteNativeEquiv V p).surjective ⟨Z, hZ⟩
  have hco : ((finiteNativeEquiv V p φ : codimensionCycles V.X p) : AlgebraicCycle V.X ℚ) = Z :=
    congrArg (fun z : codimensionCycles V.X p => (z : AlgebraicCycle V.X ℚ)) hφ
  have heq : finiteNativeEquiv V p φ = realizeFiniteCodimensionPresentation V.X p φ := rfl
  rw [← hco, heq]
  simp only [realizeFiniteCodimensionPresentation, Finsupp.sum, Submodule.coe_sum,
    Submodule.coe_smul]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **The unit point cycles span the whole Stage-2D submodule from inside**: owner's
`finiteNativeEquiv V p`, applied to an element of `codimensionCycles V.X p`. -/
theorem points_span_top (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    Submodule.span ℚ (Set.range (codimensionPointCycle V.X p)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨φ, hφ⟩ := (finiteNativeEquiv V p).surjective y
  have heq : finiteNativeEquiv V p φ = realizeFiniteCodimensionPresentation V.X p φ := rfl
  rw [← hφ, heq]
  simp only [realizeFiniteCodimensionPresentation, Finsupp.sum]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **Point identities suffice.** If a ℚ-linear operator `T` (e.g. the cohomology
operator of a realized word) and a read `r` satisfy the point identity at every
genuine codimension-`p` point, they satisfy it on EVERY actual codimension-`p` cycle. -/
theorem point_identity_extends
    (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p))
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hpoint : ∀ x : CodimensionPoint V.X p,
      T (H.cycleClass p (codimensionPointCycle V.X p x)) =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c)
    (Z : codimensionCycles V.X p) :
    T (H.cycleClass p Z) = r (H.cycleClass p Z) • H.cycleClass p c := by
  have key : ∀ y : codimensionCycles V.X p,
      T (H.cycleClass p y) = r (H.cycleClass p y) • H.cycleClass p c := by
    intro y
    have hy : y ∈ Submodule.span ℚ (Set.range (codimensionPointCycle V.X p)) :=
      Submodule.eq_top_iff'.mp (points_span_top V p) y
    induction hy using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        exact hpoint z
    | zero => simp
    | add x z _ _ hx hz =>
        simp only [map_add]
        rw [add_smul, hx, hz]
    | smul a x _ hx =>
        simp only [map_smul, hx, smul_smul, smul_eq_mul]
  exact key Z

/-- On a realized word the point identity extends to all actual cycles. -/
theorem realizedWord_point_identity_extends
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p) (W : RealizedCorrespondenceWord V H p)
    (hpoint : ∀ x : CodimensionPoint V.X p,
      (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c)
    (Z : codimensionCycles V.X p) :
    (realizedWordPair W).cohomologyOperator (H.cycleClass p Z) =
      r (H.cycleClass p Z) • H.cycleClass p c :=
  point_identity_extends (realizedWordPair W).cohomologyOperator r c hpoint Z

/-- The delivered word agrees with `r (·) • cl c` on the WHOLE cycle-class range. -/
theorem on_range (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p) (W : RealizedCorrespondenceWord V H p)
    (hpoint : PointIdentity V H p r c W) (Z : codimensionCycles V.X p) :
    (realizedWordPair W).cohomologyOperator (H.cycleClass p Z) =
      r (H.cycleClass p Z) • H.cycleClass p c :=
  realizedWord_point_identity_extends r c W hpoint Z

/-- Corollary (d): the delivered word reads `B` with a NONZERO Hodge output
`r (cl B) • cl c`, although `r ⊗ cl c` is realized on the whole cycle-class range.
The hypothesis `hc` (`cl c ≠ 0`) is the former structure field `Deliverable.hc`. -/
theorem cohomologyOutput_ne_zero (B c : codimensionCycles V.X p)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (W : RealizedCorrespondenceWord V H p) (hc : H.cycleClass p c ≠ 0)
    (h : DeliverableFor V H p B c r W) :
    (realizedWordPair W).cohomologyOperator (H.cycleClass p B) ≠ 0 := by
  rw [on_range r c W h.2 B]
  intro h0
  apply hc
  have hscale : (r (H.cycleClass p B))⁻¹ •
      (r (H.cycleClass p B) • H.cycleClass p c) = H.cycleClass p c := by
    rw [smul_smul, inv_mul_cancel₀ h.1, one_smul]
  rw [← hscale, h0, smul_zero]

#print axioms pointCycles_span
#print axioms points_span_top
#print axioms point_identity_extends
#print axioms realizedWord_point_identity_extends
#print axioms on_range
#print axioms cohomologyOutput_ne_zero

end GLMS38W01
