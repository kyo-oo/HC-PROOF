import GSTPersistentDFoldCore
import GSTGeneralSpace
import GSTCardinalIndexedNativeHodge
import GSTCardinalConnectedNavigation
import GSTCardinalGradedIncidenceBirth
import waves.GSTNCohomologyV3
import GSTNativeCurvaturePath
import GSTNativeWorldtraceSourceReturn
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-! # GST persistent D-fold: Worldtrace and genuine chart realization.
The unchanged dimensionless wave definitions now live in GSTPersistentDFoldCore. -/

noncomputable section
open scoped BigOperators

namespace GSTPersistentDFold

open GSTGeneralSpace

universe u v w x

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

namespace Program

variable (P : Program I D A B cl)

/-- One common schedule, one terminal depth, ONE persistent packet.
The owner Worldtrace return synthesizes the exact output when the
actual response has every unit digit. It does not assume that each
Hodge basis vector has already been realized exactly as a cycle. -/
theorem exact_wave_source_of_unit_responses
    (schedule : ℕ → D) (n : ℕ)
    {J : Type*} [Fintype J] (b : Module.Basis J ℚ B)
    (hunit : ∀ j : J, ∃ (s : Sigma I) (d : J → ℤ),
      P.responseClass schedule n s =
        b j + (3 : ℚ) • GSTNativeWorldtraceSourceReturn.decode b d)
    (alpha : B) :
    ∃ s : Sigma I, cl (P.nativeRun schedule (s, 0, 0) n).2.2 = alpha := by
  have hs := GSTNativeWorldtraceSourceReturn.actual_source_of_unit_digit_sources
    (P.responseClass schedule n) b hunit
  obtain ⟨s, hs⟩ := hs alpha
  refine ⟨s, ?_⟩
  rw [response_eval]
  exact hs

/-- Source recovery targeted at the actual Hodge subspace, rather than
all Betti cohomology. There is no requirement to realize non-Hodge classes.
The range proof concerns only the explicitly constructed terminal cycles. -/
def hodgeResponse (schedule : ℕ → D) (n : ℕ) (W : Submodule ℚ B)
    (hW : ∀ s, P.responseClass schedule n s ∈ W) :
    Sigma I →ₗ[ℚ] W :=
  (P.responseClass schedule n).codRestrict W hW

theorem exact_hodge_wave_of_unit_responses
    (schedule : ℕ → D) (n : ℕ) (W : Submodule ℚ B)
    (hW : ∀ s, P.responseClass schedule n s ∈ W)
    {J : Type*} [Fintype J] (b : Module.Basis J ℚ W)
    (hunit : ∀ j : J, ∃ (s : Sigma I) (d : J → ℤ),
      P.hodgeResponse schedule n W hW s =
        b j + (3 : ℚ) • GSTNativeWorldtraceSourceReturn.decode b d)
    (alpha : W) :
    ∃ s : Sigma I, cl (P.nativeRun schedule (s, 0, 0) n).2.2 = (alpha : B) := by
  have hs := GSTNativeWorldtraceSourceReturn.actual_source_of_unit_digit_sources
    (P.hodgeResponse schedule n W hW) b hunit
  obtain ⟨s, hs⟩ := hs alpha
  refine ⟨s, ?_⟩
  rw [response_eval]
  exact congrArg (fun z : W => (z : B)) hs

/-- Exact forced-exit principle for a genuinely decreasing integer
wave potential. A residual is corrected by a complete wave readout,
not by selecting a cycle outside a previously constructed sector.
No assumption on the target's own algebraicity is used in the induction. -/
theorem source_of_forced_exit (schedule : ℕ → D) (n : ℕ)
    (rho : B → ℕ) (hz : ∀ x, rho x = 0 → x = 0)
    (hdesc : ∀ x, rho x ≠ 0 →
      ∃ s : Sigma I, rho (x - P.responseClass schedule n s) < rho x)
    (alpha : B) : ∃ s : Sigma I, P.responseClass schedule n s = alpha := by
  suffices h : ∀ k : ℕ, ∀ x : B, rho x = k →
      ∃ s : Sigma I, P.responseClass schedule n s = x by
    exact h (rho alpha) alpha rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx
    by_cases h0 : rho x = 0
    · exact ⟨0, by rw [hz x h0, map_zero]⟩
    · obtain ⟨s, hs⟩ := hdesc x h0
      obtain ⟨t, ht⟩ := ih (rho (x - P.responseClass schedule n s))
        (by rw [← hx]; exact hs) _ rfl
      refine ⟨s + t, ?_⟩
      rw [map_add, ht]
      abel

end Program

/-! ## Heterogeneous emergent chart navigation -/

universe a b c

open GSTCardinalIndexedNativeHodge GSTCardinalConnectedNavigation

/-- Permanent cardinal addresses may originate in distinct actual worlds.
Each wave chooses a typed route ending in one selected target chart. -/
structure CardinalLanding {K : Type a}
    (C : IndexedSpace.{a,b,c} K) (target : K)
    (I : Type u) (D : Type v) where
  origin : I → K
  seed : (i : I) → C.Native (origin i)
  route : (d : D) → (i : I) → Route C (origin i) target

namespace CardinalLanding

variable {K : Type a} {C : IndexedSpace.{a,b,c} K}
    {target : K} (L : CardinalLanding C target I D)

def nativeSource (d : D) (i : I) : C.Native target :=
  Route.native C (L.route d i) (L.seed i)

def hodgeSource (d : D) (i : I) : C.Hodge target :=
  Route.hodge C (L.route d i) (C.cycleClass (L.origin i) (L.seed i))

theorem source_square (d : D) (i : I) :
    C.cycleClass target (L.nativeSource d i) = L.hodgeSource d i :=
  Route.canonical_square C (L.route d i) (L.seed i)

end CardinalLanding

/-- At any emergent dimension a graded incidence atlas produces true
native source letters, all landing in the same target. The atlas's
degree law is independent of the size of the permanent carrier. -/
def gradedProgram
    (F : D → GSTCardinalGradedIncidenceBirth.GradedIncidenceAtlas I A B)
    (hcl : ∀ d, (F d).targetCycleClass = cl)
    (N : D → Module.End ℚ A) (T : D → Module.End ℚ B)
    (h : ∀ d z, cl (N d z) = T d (cl z)) :
    Program I D A B cl where
  nativeFold := N
  bettiFold := T
  source d i := (F d).landedNative i
  naturality := h

theorem gradedProgram_source_square
    (F : D → GSTCardinalGradedIncidenceBirth.GradedIncidenceAtlas I A B)
    (hcl : ∀ d, (F d).targetCycleClass = cl)
    (N : D → Module.End ℚ A) (T : D → Module.End ℚ B)
    (h : ∀ d z, cl (N d z) = T d (cl z)) (d : D) (i : I) :
    cl ((gradedProgram F hcl N T h).source d i) = (F d).landedHodge i := by
  change cl ((F d).landedNative i) = (F d).landedHodge i
  rw [← hcl d]
  exact (F d).landed_class i


/-! ## Genuine original-X interpretation: not an abstract Betti operator -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-- D-fold letters are strict realized correspondence words already
defined in the owner's repository. The source letters are actual
codimension-p cycles on the ORIGINAL X (including any genuine prior
cross-world push-pull landing). -/
def originalXProgram {V : SmoothProjectiveComplexScheme}
    (H : HodgeBigradedBettiData V) (p : ℕ)
    (words : D → RealizedCorrespondenceWord V H p)
    (sources : D → I → codimensionCycles V.X p) :
    Program I D (codimensionCycles V.X p)
      (RationalSingularCohomology H.analytification (2*p)) (H.cycleClass p) where
  nativeFold d := (realizedWordPair (words d)).cycleOperator
  bettiFold d := (realizedWordPair (words d)).cohomologyOperator
  source := sources
  naturality d z := (realizedWordPair (words d)).cycleClass_cycleOperator z

#print axioms Program.step_square
#print axioms Program.unfold_fold
#print axioms Program.fold_unfold
#print axioms Program.extract_source
#print axioms Program.birth_of_holePacket
#print axioms Program.source_permanent_path
#print axioms Program.run_square
#print axioms Program.run_permanent
#print axioms Program.response_eval
#print axioms Program.all_responses_zero_iff_births_zero
#print axioms Program.exact_wave_source_of_unit_responses
#print axioms Program.exact_hodge_wave_of_unit_responses
#print axioms Program.source_of_forced_exit
#print axioms CardinalLanding.source_square
#print axioms gradedProgram_source_square
#print axioms originalXProgram

end GSTPersistentDFold
