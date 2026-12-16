import GSTOwnerExoticStage2G
import GSTOwnerExoticObservableSeam

/-! A directly scoped geometric chart using only the observable seam
and the existing original cycleClass. Different target vectors may
choose different packet repairs and different readout rows. -/
noncomputable section
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTOwnerNumericalStage2G
open GSTOwnerDefectAmplification GSTOwnerExoticMixedReceipt
namespace GSTOwnerObservableStage2G

variable {V : SmoothProjectiveComplexScheme}

/-- Exact original-X source birth from the read-specific quotient
of a genuine auxiliary seam. In particular no globally
surjective auxiliary Hodge-to-native map is needed. -/
theorem chart_of_observable_packets
    (H : HodgeBigradedBettiData V) (p : ℕ)
    (hclass : ∀ z, H.cycleClass p z ∈ Fiber H p)
    (aux : SmoothProjectiveComplexScheme) (G : HodgeBigradedBettiData aux) (q : ℕ)
    (gclass : ∀ z, G.cycleClass q z ∈ Fiber G q)
    {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup K] [Module ℚ K]
    (e : I → Fiber H p →ₗ[ℚ] Fiber G q)
    (r : J → Fiber G q →ₗ[ℚ] Fiber H p)
    (R : J → codimensionCycles aux.X q →ₗ[ℚ] codimensionCycles V.X p)
    (hnat : ∀ j a, nativeClass H p hclass (R j a) = r j (nativeClass G q gclass a))
    (M : J → I → ℚ)
    (hM : ∀ j i x, r j (e i x) = M j i • x)
    (B : K →ₗ[ℚ] Fiber G q) (W : J → Submodule ℚ K)
    (hrepair : ∀ j k, k ∈ W j → ∃ z, nativeClass H p hclass z = r j (B k))
    (F : Fiber H p → (I → ℚ) → codimensionCycles aux.X q)
    (D : Fiber H p → (I → ℚ) →ₗ[ℚ] K)
    (hglue : ∀ x c, targetWave e x c = nativeClass G q gclass (F x c) + B (D x c))
    (hrank : ∀ x : Fiber H p, x ∉ LinearMap.range (nativeClass H p hclass) →
      ∃ (j : J) (row : (I → ℚ) →ₗ[ℚ] ℚ),
        (∀ c, row c = receipt M c j) ∧
        Module.finrank ℚ (LinearMap.range ((W j).mkQ.comp (D x))) <
          Module.finrank ℚ (LinearMap.range (((W j).mkQ.comp (D x)).prod row))) :
    Fiber H p ≤ LinearMap.range (H.cycleClass p) := by
  intro a ha
  let x : Fiber H p := ⟨a,ha⟩
  have hx : x ∈ LinearMap.range (nativeClass H p hclass) := by
    by_contra hn
    obtain ⟨j,row,hrow,hj⟩ := hrank x hn
    obtain ⟨c,z,_,_,_,hz⟩ :=
      GSTOwnerExoticObservableSeam.native_birth_of_observable_joint_rank
        (nativeClass G q gclass) (nativeClass H p hclass)
        M e r R hnat hM x j (F x) B (D x) (W j) (hglue x)
        (hrepair j) row hrow hj
    exact hn ⟨_,hz⟩
  obtain ⟨z,hz⟩ := hx
  exact ⟨z,congrArg Subtype.val hz⟩

#print axioms chart_of_observable_packets
end GSTOwnerObservableStage2G
