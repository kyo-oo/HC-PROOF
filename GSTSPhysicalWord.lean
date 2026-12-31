import GSTSOriginalWord
import GSTSExactSearch
import GSTSLocalChart

/-! Fixed geometric words whose actual native action preserves closure.
A class-level correction alone is never used as a correspondence. -/
noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale GSTHodgeProofSpine

namespace GSTPermanentDivision.S

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
  {K : Type*} [AddCommGroup K] [Module ℚ K]

theorem append_native (U W : RealizedCorrespondenceWord V H p) :
    (realizedWordPair (U ++ W)).cycleOperator =
      (realizedWordPair U).cycleOperator + (realizedWordPair W).cycleOperator := by
  induction U with
  | nil => simp [realizedWordPair,CycleClassOperatorPair.zero]
  | cons a U ih =>
    rcases a with ⟨q,R⟩
    simp only [List.cons_append,realizedWordPair,CycleClassOperatorPair.add,
      CycleClassOperatorPair.smul] at ih ⊢
    rw [ih,add_assoc]

variable (H) (p)
    (B : codimensionCycles V.X p →ₗ[ℚ] K)

def physicalWord (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) :
    Prop :=
  ∃ W : RealizedCorrespondenceWord V H p,
    (realizedWordPair W).cohomologyOperator = A ∧
    (∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
      A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)) ∧
    ∀ z, B z = 0 → B ((realizedWordPair W).cycleOperator z) = 0

theorem physical_sum
    (w : List (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (good : ∀ A ∈ w, physicalWord H p B A) : physicalWord H p B w.sum := by
  induction w with
  | nil =>
    exact ⟨[],rfl,fun _ _ => Submodule.zero_mem _,fun _ _ => map_zero B⟩
  | cons A w ih =>
    obtain ⟨U,hu,pu,bu⟩ := good A (by simp)
    obtain ⟨W,hw,pw,bw⟩ := ih (fun T ht => good T (List.mem_cons_of_mem _ ht))
    rw [List.sum_cons]
    refine ⟨U ++ W,?_,?_,?_⟩
    · rw [realizedWordPair_append_cohomology,hu,hw]
    · exact fun y hy => Submodule.add_mem _ (pu y hy) (pw y hy)
    · intro z hz
      rw [append_native,LinearMap.add_apply,map_add,bu z hz,bw z hz,add_zero]

/-- Both list lengths are exact, including empty and one-dimensional
fibers. B is tested on the actual iterates of the certificate. -/
theorem physical_joint [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (D : Set (codimensionCycles V.X p))
    (hd : ∀ z ∈ D, B z = 0 ∧ H.cycleClass p z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, physicalWord H p B A)
    (hit : ∃ z ∈ Submodule.span ℚ D, ∃ A ∈ Submodule.span ℚ S,
      Global.receipt (H.cycleClass p z) read A ≠ 0) :
    ∃ (v : List (codimensionCycles V.X p))
      (w : List (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
      (C : RealizedCorrespondenceKrylovCertificate V H p),
      v.length = Module.finrank ℚ (ClassicalHodgeFiber V H p) ∧
      w.length = ∑ j : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)), j.val ∧
      (∀ z ∈ v, z ∈ D) ∧ (∀ A ∈ w, A ∈ S) ∧ C.seedCycle = v.sum ∧
      (realizedWordPair C.word).cohomologyOperator = w.sum ∧
      (∀ n, B (C.nativeOrbit n) = 0) ∧ C.IsKrylovCyclic := by
  obtain ⟨v,w,hv,good,hw,letters,ok⟩ := (Global.exact_joint (H.cycleClass p) read D S).mp hit
  have seed : H.cycleClass p v.sum ∈ rationalHodgeSubspace (H.hodgeBigrading p) := by
    let P := (rationalHodgeSubspace (H.hodgeBigrading p)).comap (H.cycleClass p)
    exact P.list_sum_mem (fun a ha => (hd a (good a ha)).2)
  have closed : B v.sum = 0 :=
    (LinearMap.ker B).list_sum_mem (fun a ha => (hd a (good a ha)).1)
  obtain ⟨W,eq,pure,native⟩ := physical_sum H p B w (fun A ha => hs A (letters A ha))
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    ⟨W,fun y => by rw [eq]; exact pure _ y.2,v.sum,seed⟩
  refine ⟨v,w,C,hv,hw,good,letters,rfl,eq,?_,?_⟩
  · intro n
    induction n with
    | zero => exact closed
    | succ n ih => exact native _ ih
  · apply cyclic_read H p C read
    change Global.receipt (H.cycleClass p v.sum) read (realizedWordPair W).cohomologyOperator ≠ 0
    rw [eq]
    exact ok

/-- Negative control. A nonzero charge that factors through class cannot
be removed by any same-class payment, even with unrestricted support. -/
theorem degree_obstruction
    (q : K →ₗ[ℚ] ℚ)
    (d : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (measure : ∀ z, q (B z) = d (H.cycleClass p z))
    (a : codimensionCycles V.X p) (ha : d (H.cycleClass p a) ≠ 0) :
    ¬ ∃ z, H.cycleClass p z = H.cycleClass p a ∧ B z = 0 := by
  rintro ⟨z,he,hz⟩
  exact ha (by rw [← he,← measure z,hz,map_zero])

#print axioms physical_joint
#print axioms degree_obstruction
end GSTPermanentDivision.S
end
