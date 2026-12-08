import GSTPermanentGeometryReserve
import GSTHodgeOrbitFrontier
import Mathlib

/-!
# Permanent GST D-fold: Hilbert return and exact native frame realization

The real chart is the finite Euclidean/Hilbert coordinate model of a
rational Hodge fiber. Its closure gives an exact rational return;
a rational point cannot appear from a missing native direction merely
by completion. An independently geometric dual source frame is compiled
into a single original strict correspondence with exact finite wave span.
Neither statement presupposes or proves universal source existence.
-/
open scoped BigOperators
noncomputable section
namespace GSTPersistentHilbertReturn
variable {B : Type*} [AddCommGroup B] [Module ℚ B]
/-- A single successor fold built from exact native rank-one probes. -/
def successorFold (d : ℕ) (v : Fin (d+1) → B)
    (ell : Fin (d+1) → B →ₗ[ℚ] ℚ) : Module.End ℚ B :=
  ∑ i : Fin (d+1), (ell i).smulRight
    (if h : i.val + 1 < d+1 then v ⟨i.val+1,h⟩ else 0)

theorem successorFold_apply (d : ℕ) (v : Fin (d+1) → B)
    (ell : Fin (d+1) → B →ₗ[ℚ] ℚ) (x : B) :
    successorFold d v ell x = ∑ i : Fin (d+1), ell i x •
      (if h : i.val + 1 < d+1 then v ⟨i.val+1,h⟩ else 0) := by
  classical
  simp [successorFold, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem successorFold_generator (d : ℕ) (v : Fin (d+1) → B)
    (ell : Fin (d+1) → B →ₗ[ℚ] ℚ)
    (hdual : ∀ i j, ell i (v j) = if i = j then 1 else 0)
    (j : Fin (d+1)) :
    successorFold d v ell (v j) =
      if h : j.val + 1 < d+1 then v ⟨j.val+1,h⟩ else 0 := by
  classical
  rw [successorFold_apply]
  rw [Finset.sum_eq_single j]
  · rw [hdual, if_pos rfl, one_smul]
  · intro i _ hij
    rw [hdual, if_neg hij, zero_smul]
  · simp

/-- The finite native frame need not be a basis of the entire Hodge
fiber. Every output of its dual successor fold lies in its own span. -/
theorem successorFold_range (d : ℕ) (v : Fin (d+1) → B)
    (ell : Fin (d+1) → B →ₗ[ℚ] ℚ) (x : B) :
    successorFold d v ell x ∈ Submodule.span ℚ (Set.range v) := by
  classical
  rw [successorFold_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  split
  · exact Submodule.subset_span (Set.mem_range_self _)
  · exact Submodule.zero_mem _

/-- The true orbit of one realized successor is exactly the finite
source frame and then zero. -/
theorem orbit_eq_frame (d : ℕ) (v : Fin (d+1) → B)
    (T : Module.End ℚ B) (o : ℕ → B)
    (hzero : o 0 = v 0) (hsucc : ∀ n, o (n+1) = T (o n))
    (hshift : ∀ j : Fin (d+1), T (v j) =
      if h : j.val + 1 < d+1 then v ⟨j.val+1,h⟩ else 0) :
    ∀ n, o n = if h : n < d+1 then v ⟨n,h⟩ else 0 := by
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    rw [hsucc, ih]
    split
    · rename_i hn
      rw [hshift]
    · rename_i hn
      rw [map_zero, dif_neg (by omega)]

theorem orbit_span_eq_frame (d : ℕ) (v : Fin (d+1) → B)
    (o : ℕ → B)
    (h : ∀ n, o n = if hn : n < d+1 then v ⟨n,hn⟩ else 0) :
    Submodule.span ℚ (Set.range o) = Submodule.span ℚ (Set.range v) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨n,rfl⟩
    rw [h]
    split
    · exact Submodule.subset_span (Set.mem_range_self _)
    · exact Submodule.zero_mem _
  · rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    refine ⟨i.val,?_⟩
    rw [h,dif_pos i.isLt]

#print axioms successorFold_generator
#print axioms successorFold_range
#print axioms orbit_eq_frame
#print axioms orbit_span_eq_frame


def realChart {d : ℕ} (b : Module.Basis (Fin d) ℚ B) (x : B) : Fin d → ℝ :=
  fun i => (b.repr x i : ℝ)

def realDetector {d : ℕ} (b : Module.Basis (Fin d) ℚ B)
    (ell : B →ₗ[ℚ] ℚ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (ell (b i) : ℝ) * x i

theorem realDetector_continuous {d : ℕ} (b : Module.Basis (Fin d) ℚ B)
    (ell : B →ₗ[ℚ] ℚ) :
    Continuous (realDetector b ell) := by
  unfold realDetector
  fun_prop

theorem realDetector_chart {d : ℕ} (b : Module.Basis (Fin d) ℚ B)
    (ell : B →ₗ[ℚ] ℚ) (x : B) :
    realDetector b ell (realChart b x) = (ell x : ℝ) := by
  have he := congrArg ell (b.sum_repr x)
  rw [map_sum] at he
  simp only [map_smul, smul_eq_mul] at he
  have he' := congrArg (fun q : ℚ => (q : ℝ)) he
  simp only [Rat.cast_sum, Rat.cast_mul] at he'
  unfold realDetector realChart
  rw [← he']
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every rational point in the real Hilbert closure of a native
rational subspace is already in that subspace. No infinite native
cycle or algebraicity hypothesis is needed. -/
theorem rationalChart_mem_closure_iff {d : ℕ} (b : Module.Basis (Fin d) ℚ B)
    (U : Submodule ℚ B) (x : B) :
    realChart b x ∈ closure (realChart b '' (U : Set B)) ↔ x ∈ U := by
  constructor
  · intro hx
    by_contra hnot
    obtain ⟨ell,hell,hne⟩ := GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule U x hnot
    have hclosed : IsClosed {y : Fin d → ℝ | realDetector b ell y = 0} :=
      isClosed_eq (realDetector_continuous b ell) continuous_const
    have hsub : realChart b '' (U : Set B) ⊆
        {y : Fin d → ℝ | realDetector b ell y = 0} := by
      rintro _ ⟨u,hu,rfl⟩
      change realDetector b ell (realChart b u) = 0
      rw [realDetector_chart,hell u hu]
      norm_cast
    have hz := closure_minimal hsub hclosed hx
    change realDetector b ell (realChart b x) = 0 at hz
    rw [realDetector_chart] at hz
    exact hne (by exact_mod_cast hz)
  · intro hx
    exact subset_closure ⟨x,hx,rfl⟩

#print axioms rationalChart_mem_closure_iff


/-- Exact return of a rational target from the Hilbert closure of
genuine original-X native classes, without an infinite Chow sum. -/
theorem nativeReturn_of_realClosure
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    {d : ℕ} (b : Module.Basis (Fin d) ℚ B) (cl : A →ₗ[ℚ] B)
    (x : B) (hx : realChart b x ∈ closure (Set.range (fun z => realChart b (cl z)))) :
    ∃ z : A, cl z = x := by
  apply (rationalChart_mem_closure_iff b (LinearMap.range cl) x).mp
  have he : realChart b '' (LinearMap.range cl : Set B) =
      Set.range (fun z => realChart b (cl z)) := by
    ext y
    constructor
    · rintro ⟨a,⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨cl z,⟨z,rfl⟩,rfl⟩
  rwa [he]

#print axioms nativeReturn_of_realClosure

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTPermanentGeometryReserve

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-- The Hilbert chart of a strict permanent orbit returns a rational
target into the same finite native orbit span. -/
theorem strictHilbertReturn
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {d : ℕ} (b : Module.Basis (Fin d) ℚ (ClassicalHodgeFiber V H p))
    (x : ClassicalHodgeFiber V H p)
    (hx : realChart b x ∈ closure (realChart b ''
      (Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)) :
        Set (ClassicalHodgeFiber V H p)))) :
    x ∈ Submodule.span ℚ (Set.range C.hodgeOrbit) := by
  have hm := (rationalChart_mem_closure_iff b _ x).mp hx
  rwa [forcedWave_span_eq_orbit C.hodgeOperator C.seed C.hodgeOrbit rfl (fun _ => rfl)] at hm

/-- Full Hilbert density of the same strict native wave is sufficient
for the original hypothesis at the specified weight, and necessary. -/
theorem strictHilbertDensity_iff_cyclic
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    {d : ℕ} (b : Module.Basis (Fin d) ℚ (ClassicalHodgeFiber V H p)) :
    (∀ x : ClassicalHodgeFiber V H p,
      realChart b x ∈ closure (realChart b ''
        (Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)) :
          Set (ClassicalHodgeFiber V H p)))) ↔ C.IsKrylovCyclic := by
  constructor
  · intro h
    unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic
    apply top_unique
    intro x _
    exact strictHilbertReturn C b x (h x)
  · intro h x
    have hw := (strictPermanent_cyclic_iff C).mpr h
    apply subset_closure
    exact ⟨x,by rw [hw]; trivial,rfl⟩

/-- Every rational Betti target in the Hilbert closure of actual native
classes has an actual cycle on X, and hence an exact D-fold birth. -/
theorem originalX_nativeReturn_of_realClosure
    {d : ℕ} (b : Module.Basis (Fin d) ℚ
      (RationalSingularCohomology H.analytification (2*p)))
    (alpha : RationalSingularCohomology H.analytification (2*p))
    (ha : realChart b alpha ∈ closure
      (Set.range (fun Z => realChart b (H.cycleClass p Z)))) :
    ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = alpha :=
  nativeReturn_of_realClosure b (H.cycleClass p) alpha ha

/-- Compile one exact finite native frame into the SAME strict
realized correspondence category. The frame is not assumed to span
the whole Hodge fiber. The word rank is exactly the supplied frame's
span, at finite depth and at infinite depth. -/
theorem strictNativeFrame
    (d : ℕ) (v : Fin (d+1) → ClassicalHodgeFiber V H p)
    (ell : Fin (d+1) → ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ)
    (hdual : ∀ i j, ell i (v j) = if i = j then 1 else 0)
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hT : successorFold d v ell ∈
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))))
    (Z : codimensionCycles V.X p) (hZ : H.cycleClass p Z = (v 0).1) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = Z ∧
      Submodule.span ℚ (Set.range (forcedWave C.hodgeOperator C.seed)) =
        Submodule.span ℚ (Set.range v) ∧
      wavePrefixSpan (forcedWave C.hodgeOperator C.seed) (d+2) =
        Submodule.span ℚ (Set.range v) ∧
      (C.IsKrylovCyclic ↔ Submodule.span ℚ (Set.range v) = ⊤) := by
  classical
  let T := successorFold d v ell
  obtain ⟨W,hW⟩ := GSTHodgeProofSpine.word_of_mem_realized_span R hR T hT
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    { word := W
      word_hodge := by
        intro x
        rw [hW]
        exact (T x).2
      seedCycle := Z
      seed_hodge := by rw [hZ]; exact (v 0).2 }
  have hOp (x : ClassicalHodgeFiber V H p) : C.hodgeOperator x = T x := by
    apply Subtype.ext
    exact hW x
  have hs : C.seed = v 0 := by
    apply Subtype.ext
    exact hZ
  have ho := orbit_eq_frame d v T C.hodgeOrbit hs
    (fun n => hOp (C.hodgeOrbit n)) (successorFold_generator d v ell hdual)
  have hspan := orbit_span_eq_frame d v C.hodgeOrbit ho
  have hw := forcedWave_span_eq_orbit C.hodgeOperator C.seed C.hodgeOrbit
    rfl (fun _ => rfl)
  have hprefix : wavePrefixSpan C.hodgeOrbit (d+1) =
      Submodule.span ℚ (Set.range v) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨n,hn,rfl⟩
      rw [ho,dif_pos hn]
      exact Submodule.subset_span (Set.mem_range_self _)
    · rintro _ ⟨i,rfl⟩
      apply Submodule.subset_span
      exact ⟨i.val,i.isLt,by rw [ho,dif_pos i.isLt]⟩
  refine ⟨C,rfl,hw.trans hspan,?_,?_⟩
  · rw [forcedWave_prefix_eq_orbit C.hodgeOperator C.seed C.hodgeOrbit
      rfl (fun _ => rfl)]
    exact hprefix
  · unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic
    rw [hspan]

#print axioms strictHilbertReturn
#print axioms strictHilbertDensity_iff_cyclic
#print axioms originalX_nativeReturn_of_realClosure
#print axioms strictNativeFrame

end GSTPersistentHilbertReturn
