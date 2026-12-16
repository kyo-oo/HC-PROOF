import GSTHodgeTriangularDischarge
import GSTHodgeOrbitFrontier
import GSTNativeCurvaturePath

/-! The owner GST one-curvature recurrence instantiated in the unchanged
strict correspondence certificate. The cyclic word and seed must be
actual; an abstract N-hole operator alone cannot populate this record. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional GSTClassicalHodgeExactClayStatement

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- A native instance of the owner all-N nearest-neighbor curvature
law gives the original one-word declaration. -/
theorem curvature_path_discharges_weight
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (g : ℕ → ℚ) (v : ℕ → ClassicalHodgeFiber V H p) (r : ℕ)
    (hzero : v 0 = 0) (hseed : v 1 = C.seed)
    (hgap : ∀ k, k < r → g (k + 1) ≠ 0)
    (hedge : ∀ k, k < r → C.hodgeOperator (v (k + 1)) =
      g (k + 1) • v (k + 2) - g k • v k)
    (hcover : GSTTriangularNativeOrbit.channelPrefix (fun k => v (k + 1)) (r + 1) = ⊤) :
    ∃ C' : RealizedCorrespondenceKrylovCertificate V H p, C'.IsKrylovCyclic := by
  exact ⟨C, GSTNativeCurvaturePath.curvature_orbit_spans C.hodgeOperator g v C.hodgeOrbit r
    hzero hseed (fun _ => rfl) hgap hedge hcover⟩

#print axioms curvature_path_discharges_weight

end GSTHodgeProofSpine

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- Fuse different actual GST edge words into one original strict word.
There is no assumption that one of the original words is already cyclic,
no commutator composition of finite relations, and no later native source. -/
theorem weight_of_native_pivot_fusion
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (S : Submodule ℚ (Module.End ℚ (ClassicalHodgeFiber V H p)))
    (hS : S ≤ Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))))
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (v : ℕ → ClassicalHodgeFiber V H p) (r : ℕ)
    (hseed : v 0 = ⟨H.cycleClass p Z, hZ⟩)
    (htri : ∀ T : S, ∀ k : Fin r, ∃ a : ℚ,
      T.1 (v k.val) - a • v (k.val + 1) ∈
        GSTTriangularNativeOrbit.channelPrefix v (k.val + 1))
    (hvisible : ∀ k : Fin r, ∃ T : S,
      T.1 (v k.val) ∉ GSTTriangularNativeOrbit.channelPrefix v (k.val + 1))
    (hcover : GSTTriangularNativeOrbit.channelPrefix v (r + 1) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨T, ht⟩ := GSTNativeCurvaturePath.simultaneous_native_pivots S v r htri hvisible
  let orbit : ℕ → ClassicalHodgeFiber V H p := fun n => (T.1 ^ n) (v 0)
  have hzero : orbit 0 = ⟨H.cycleClass p Z, hZ⟩ := by
    simpa [orbit] using hseed
  have hstep : ∀ n, orbit (n + 1) = T.1 (orbit n) := by
    intro n
    simp only [orbit, pow_succ', Module.End.mul_apply]
  have hspan : Submodule.span ℚ (Set.range orbit) = ⊤ := by
    apply GSTTriangularNativeOrbit.span_orbit_eq_top T.1 orbit v (r + 1) hstep _ _ hcover
    · simp [orbit]
    · intro k hk
      exact ht ⟨k, by omega⟩
  exact weight_of_realized_span_cyclic_fold R hR Z hZ T.1 (hS T.2) orbit hzero hstep hspan

#print axioms weight_of_native_pivot_fusion

end GSTHodgeProofSpine
