import GSTSRootReturn
import GSTSReverseFold
import GSTPermanentGeometryReserve
import GSTClassicalHodgeCycleOperatorNaturality

/-! Apply the silent-first permanent controller on the original chart.
Only the two independently supplied read windows must separate. -/
noncomputable section
open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTPermanentGeometryReserve

namespace GSTPermanentDivision.S

theorem original_return (k : Chart) (H : HodgeBigradedBettiData k.1)
    {I J K : Type*} [AddCommGroup K] [Module ℚ K]
    (B : PermanentSigma →ₗ[ℚ] K)
    (q : I → K →ₗ[ℚ] ℚ) (s : Finset I) (sep : Separates q s)
    (p : J → RationalSingularCohomology H.analytification (2*k.2) →ₗ[ℚ] ℚ)
    (t : Finset J) (det : Separates p t)
    (x : RationalSingularCohomology H.analytification (2*k.2)) :
    let F := (H.cycleClass k.2).comp (birth k)
    ∃ (U : K →ₗ[ℚ] PermanentSigma)
      (V : RationalSingularCohomology H.analytification (2*k.2) →ₗ[ℚ] PermanentSigma)
      (R : codimensionCycles k.1.X k.2 →ₗ[ℚ] codimensionCycles k.1.X k.2),
      Field B F U V ∧
      (∀ a, R (birth k a) = birth k (repair B F U V a)) ∧
      (∀ Z, R (R Z) = R Z) ∧
      (∀ Z, R Z = Z ↔ ∃ a, B a = 0 ∧ birth k a = Z) ∧
      (H.cycleClass k.2 (birth k (V x)) = x ↔
        ∃ Z, R Z = Z ∧ H.cycleClass k.2 Z = x) := by
  let F := (H.cycleClass k.2).comp (birth k)
  obtain ⟨U,V,h,hz⟩ := root_field (birth k) B (H.cycleClass k.2) q s sep p t det x
  let P := repair B F U V
  obtain ⟨R,hr⟩ := descend (birth k) P hz (encode k) (birth_encode k)
  have close (a : PermanentSigma) : B (P a) = 0 := (receipt B F U V h a).1
  have fixed (a : PermanentSigma) (ha : B a = 0) : R (birth k a) = birth k a :=
    (hr a).trans (congrArg (birth k) ((receipt B F U V h a).2.1 ha))
  have liftZ (Z : codimensionCycles k.1.X k.2) : birth k (P (encode k Z)) = R Z :=
    (hr (encode k Z)).symm.trans (congrArg R (birth_encode k Z))
  refine ⟨U,V,R,h,hr,?_,?_,?_⟩
  · intro Z
    rw [← liftZ Z]
    exact fixed _ (close _)
  · intro Z
    constructor
    · intro he
      exact ⟨P (encode k Z),close _,(liftZ Z).trans he⟩
    · rintro ⟨a,ha,rfl⟩
      exact fixed _ ha
  · constructor
    · intro he
      exact ⟨birth k (V x),fixed _ (h.closed x),he⟩
    · rintro ⟨Z,hZ,he⟩
      have e := h.keep _ (close (encode k Z))
      change F (V (H.cycleClass k.2 (birth k (P (encode k Z))))) =
        H.cycleClass k.2 (birth k (P (encode k Z))) at e
      rw [liftZ Z,hZ,he] at e
      exact e

#print axioms original_return

open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTClassicalHodgePointNormalForm GSTClassicalHodgeCycleOperatorNaturality

/-- Each link uses only genuine codimension points in this chart.
The output is an operator pair, with no assertion that a finite closed
correspondence word has been found for that pair. -/
theorem original_fixed_fold (k : Chart) (H : HodgeBigradedBettiData k.1)
    {I J K : Type*} [AddCommGroup K] [Module ℚ K]
    (B : codimensionCycles k.1.X k.2 →ₗ[ℚ] K)
    (q : I → K →ₗ[ℚ] ℚ) (s : Finset I)
    (sep : ∀ a, (∀ i ∈ s, q i (B a) = 0) → B a = 0)
    (p : J → RationalSingularCohomology H.analytification (2*k.2) →ₗ[ℚ] ℚ)
    (t : Finset J)
    (det : ∀ a, B a = 0 →
      (∀ i ∈ t, p i (H.cycleClass k.2 a) = 0) → H.cycleClass k.2 a = 0) :
    ∃ (n : ℕ) (C : CycleClassOperatorPair k.1 H k.2)
      (a : codimensionCycles k.1.X k.2),
      n ≤ t.card ∧ B a = 0 ∧ (∀ y, B (C.cycleOperator y) = 0) ∧
      C.cycleOperator^[n] a = 0 ∧
      (∀ i < n, C.cohomologyOperator^[i] (H.cycleClass k.2 a) ≠ 0) ∧
      (∀ m : ℕ, n ≤ m+1 →
        (∀ y, C.cycleOperator^[m+1] y = 0) ∧
        (∀ x, C.cohomologyOperator^[m+1] x = 0)) ∧
      ∀ P : Submodule ℚ (RationalSingularCohomology H.analytification (2*k.2)),
        (∀ i < n, C.cohomologyOperator^[i] (H.cycleClass k.2 a) ∈ P) ↔
        ∀ b, B b = 0 → H.cycleClass k.2 b ∈ P := by
  letI : CompactSpace k.1.X := smoothProjectiveCompactSpace k.1
  let G : Packet (CodimensionPoint k.1.X k.2) →ₗ[ℚ] codimensionCycles k.1.X k.2 :=
    { toFun := realizeFiniteCodimensionPresentation k.1.X k.2
      map_add' := realizeFiniteCodimensionPresentation_add k.1.X k.2
      map_smul' := realizeFiniteCodimensionPresentation_smul k.1.X k.2 }
  have present : Function.Surjective G :=
    fun Z => ⟨presentationOfNativeCycle k.1.X k.2 Z,
      realize_presentationOfNativeCycle k.1.X k.2 Z⟩
  obtain ⟨n,N,T,a,hc,ha,hb,hn,hz,hl,hd,hp⟩ :=
    native_orbit G present B (H.cycleClass k.2) q s sep p t det
  have natural : (H.cycleClass k.2).comp N = T.comp (H.cycleClass k.2) :=
    LinearMap.ext hn
  exact ⟨n,⟨N,T,natural⟩,a,hc,ha,hb,hz,hl,hd,hp⟩

#print axioms original_fixed_fold
end GSTPermanentDivision.S
end
