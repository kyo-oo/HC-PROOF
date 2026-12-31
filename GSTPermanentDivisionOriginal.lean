import GSTPermanentDivisionLanding
import GSTPermanentGeometryReserve
import GSTClassicalHodgeGeometricCycleClassSpine
import GSTClassicalHodgeFiberedCosmology

/-!
# Original chart instantiation

The target basis is the handwritten Hodge basis. The source is the global
dependent sum of scheme-point addresses. Every output packet starts at
zero and uses only the requests recorded in Wired. The geometric spine
is used only for the Hodge type of an arbitrary native class.
-/

noncomputable section
open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeGeometricCycleClassSpine
open GSTPersistentDFoldGraph GSTPermanentGeometryReserve
open GSTPermanentDivision

namespace GSTPermanentDivisionOriginal

variable (k : Chart) (H : HodgeBigradedBettiData k.1)
  (G : GeometricCycleClassSpine k.1 H)

abbrev Fiber := ClassicalHodgeFiber k.1 H k.2

def onFiber (G : GeometricCycleClassSpine k.1 H) :
    codimensionCycles k.1.X k.2 →ₗ[ℚ] Fiber k H :=
  (H.cycleClass k.2).codRestrict _ (G.algebraic_is_hodge k.2)

abbrev readPacket (G : GeometricCycleClassSpine k.1 H) :
    PermanentSigma →ₗ[ℚ] Fiber k H :=
  (onFiber k H G).comp (birth k)

theorem original_wave (alpha : Fiber k H) (R N start depth : ℕ) :
    let b := classicalHodgeBasis k.1 H k.2
    let S := (b.repr alpha).support
    ∃ (T : Finset (ClassicalHodgeBasisIndex k.1 H k.2))
      (U : Finset Address) (L B : Fiber k H →ₗ[ℚ] PermanentSigma)
      (chart : GSTGraphV2NonEuclidean.SevenAxes → Address) (n : ℕ) (s : PermanentSigma),
      Landing (readPacket k H G) b.coord S alpha T U L ∧
      Wired (readPacket k H G) b.coord S alpha T.card L B ∧
      (L alpha).support.card ≤ S.card ∧
      (GraphWave.node (program k H) chart R N start depth (s,0,0) n).2.2.2 =
        birth k (L alpha) ∧
      (∀ t : ℕ, (defect (readPacket k H G) B)^[T.card+t] alpha =
        alpha - onFiber k H G (birth k (L alpha))) ∧
      Outcome (birth k) (onFiber k H G) b S alpha T (birth k (L alpha)) := by
  let b := classicalHodgeBasis k.1 H k.2
  obtain ⟨T,U,L,B,h,w,cost,_,_,stable,out⟩ :=
    source_wave (birth k) (onFiber k H G) b (b.repr alpha).support alpha
      (fun _ hmem => hmem)
  obtain ⟨chart,n,s,hs⟩ :=
    every_native_cycle_is_actual_graph_wave k H (birth k (L alpha)) R N start depth
  exact ⟨T,U,L,B,chart,n,s,h,w,cost,hs,stable,out⟩

/-- On a full finite chart, the exact equality tested here is in the
original ambient Betti space. No packet representing alpha is an input. -/
theorem original_finite {I : Type*} [Fintype I] (b : Module.Basis I ℚ (Fiber k H))
    (alpha : Fiber k H) :
    ∃ (T : Finset I) (U : Finset Address) (L B : Fiber k H →ₗ[ℚ] PermanentSigma),
      Landing (readPacket k H G) b.coord Finset.univ alpha T U L ∧
      Wired (readPacket k H G) b.coord Finset.univ alpha T.card L B ∧
      (∀ t : ℕ, (defect (readPacket k H G) B)^[T.card+t] alpha = 0 ↔
        H.cycleClass k.2 (birth k (L alpha)) = alpha.1) ∧
      (H.cycleClass k.2 (birth k (L alpha)) = alpha.1 ↔
        ∃ Z : codimensionCycles k.1.X k.2, H.cycleClass k.2 Z = alpha.1) := by
  obtain ⟨T,U,L,B,h,w,st,ex⟩ := all_channels (birth k) (onFiber k H G) b alpha
  refine ⟨T,U,L,B,h,w,?_,?_,?_⟩
  · intro t
    rw [st t]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  · exact fun e => ⟨birth k (L alpha),e⟩
  · rintro ⟨Z,hZ⟩
    suffices heq : onFiber k H G (birth k (L alpha)) = alpha from
      congrArg Subtype.val heq
    apply ex.mpr
    refine ⟨encode k Z, ?_⟩
    rw [birth_encode]
    exact Subtype.ext hZ

/-- One wave handles every native cycle on the original scheme. Each
unpinned basis vector is missed by every such cycle. -/
theorem original_exhaustion {I : Type*} [Fintype I] (b : Module.Basis I ℚ (Fiber k H))
    (alpha : Fiber k H) :
    ∃ (T : Finset I) (U : Finset Address) (L B : Fiber k H →ₗ[ℚ] PermanentSigma),
      Landing (readPacket k H G) b.coord Finset.univ alpha T U L ∧
      Wired (readPacket k H G) b.coord Finset.univ alpha T.card L B ∧
      (∀ Z, (defect (readPacket k H G) B)^[T.card] (onFiber k H G Z) = 0) ∧
      (∀ i : I, i ∉ T → ∀ Z, H.cycleClass k.2 Z ≠ (b i).1) := by
  obtain ⟨T,U,L,B,h,w,kill,_,_,absent⟩ := simultaneous (birth k) (onFiber k H G) b alpha
  refine ⟨T,U,L,B,h,w,?_,?_⟩
  · intro Z
    have hz := kill (encode k Z)
    rw [birth_encode] at hz
    exact hz
  · intro i hi Z heq
    apply absent i hi (encode k Z)
    rw [birth_encode]
    exact Subtype.ext heq

#print axioms original_exhaustion
#print axioms original_wave
#print axioms original_finite
end GSTPermanentDivisionOriginal
