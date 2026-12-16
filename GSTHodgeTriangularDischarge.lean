import GSTHodgeProofSpine
import GSTTriangularNativeOrbit

/-! The original-X discharge route. The seed is a real cycle on X, the
operator is the same realized GST word, and there is no twelve-point carrier,
model projection, or assumption that the individual Hodge channels have
native cycle preimages. The triangular equations propagate the one native
seed through the ordered channels. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTClassicalHodgeFiberedCosmology
open GSTNativeCodimensionCyclePresentation GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeRankFreeArsenalIrreducibility GSTClassicalHodgeAtomicSpan
open GSTHodgeSingleHypothesisConditional GSTClassicalHodgeExactClayStatement

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

structure GSTTriangularFrame (C : RealizedCorrespondenceKrylovCertificate V H p) where
  size : ℕ
  channel : ℕ → ClassicalHodgeFiber V H p
  seed_eq : channel 0 = C.seed
  pivot : ∀ n, n + 1 < size → ∃ a : ℚ, a ≠ 0 ∧
    C.hodgeOperator (channel n) - a • channel (n + 1) ∈
      GSTTriangularNativeOrbit.channelPrefix channel (n + 1)
  covers : GSTTriangularNativeOrbit.channelPrefix channel size = ⊤

theorem GSTTriangularFrame.cyclic
    {C : RealizedCorrespondenceKrylovCertificate V H p} (G : GSTTriangularFrame C) :
    C.IsKrylovCyclic :=
  GSTTriangularNativeOrbit.span_orbit_eq_top C.hodgeOperator C.hodgeOrbit G.channel G.size
    (fun _ => rfl) G.seed_eq G.pivot G.covers

/-- Every channel reached by the pivot equations already has a native cycle
on the original variety. This does not wait for full-fiber coverage. -/
theorem GSTTriangularFrame.channel_has_native_cycle
    {C : RealizedCorrespondenceKrylovCertificate V H p} (G : GSTTriangularFrame C)
    (n : ℕ) (hn : n < G.size) :
    ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = (G.channel n).1 := by
  have hspan : Submodule.span ℚ (Set.range C.hodgeOrbit) ≤ AlgebraicHodgeSubspace V H p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact C.hodgeOrbit_algebraic j
  have hclass := hspan (GSTTriangularNativeOrbit.channels_mem_orbitSpan
    C.hodgeOperator C.hodgeOrbit G.channel G.size (fun _ => rfl) G.seed_eq G.pivot n hn)
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hclass
  exact hclass

/-- Zero-weight-space constructor, without any assumption about the dimension
of the variety or about the numerical value of its codimension. -/
noncomputable def zeroWordCertificate (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) :
    RealizedCorrespondenceKrylovCertificate V H p where
  word := []
  word_hodge := by
    intro alpha
    have hz :
        (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator
          (alpha : RationalSingularCohomology H.analytification (2 * p)) = 0 := by
      simp [realizedWordPair, CycleClassOperatorPair.zero]
    rw [hz]
    exact Submodule.zero_mem _
  seedCycle := 0
  seed_hodge := by
    rw [map_zero]
    exact Submodule.zero_mem _

/-- Exact replacement for the fixed live seed route. No seed is required on
a zero fiber. A nonzero fiber can use any realized original-X word and seed
for which GST produces the triangular equations. -/
def GSTTriangularAt (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  Subsingleton (ClassicalHodgeFiber V H p) ∨
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, Nonempty (GSTTriangularFrame C)

theorem GSTTriangularAt.native
    (h : GSTTriangularAt V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  rcases h with hzero | ⟨C, ⟨G⟩⟩
  · letI := hzero
    refine ⟨zeroWordCertificate V H p, ?_⟩
    apply top_unique
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  · exact ⟨C, G.cyclic⟩

theorem gst_of_triangular (h : ∀ p, GSTTriangularAt V H p) :
    NativeGSTSingleFoldOrbitLaw V H :=
  fun p => (h p).native

theorem stage2G_of_triangular (data : HodgeDataFamily)
    (h : ∀ V p, GSTTriangularAt V (data V) p) :
    ∀ V, BigradedBettiHodgeStatement V (data V) :=
  stage2G_of_GST data (fun V => gst_of_triangular (h V))

#print axioms GSTTriangularFrame.cyclic
#print axioms GSTTriangularFrame.channel_has_native_cycle
#print axioms GSTTriangularAt.native
#print axioms stage2G_of_triangular

end GSTHodgeProofSpine
