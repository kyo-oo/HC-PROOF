import GSTClassicalHodgeGeometricPeriodDeterminant
import GSTSJointSearch
import GSTHodgeOrbitFrontier

/-! Apply the pulse construction to the entire alphabet of actual
finite closed correspondences on one scheme. -/

noncomputable section
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale GSTHodgeProofSpine

namespace GSTPermanentDivision.S

variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)

def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
  (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
  ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
    A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)

theorem licensed_zero : licensed H p 0 := ⟨⟨[],rfl⟩,fun _ _ => Submodule.zero_mem _⟩
theorem licensed_join : ∀ A B, licensed H p A → licensed H p B → ∀ q : ℚ,
      licensed H p (A + q • B) := by
    rintro A B ⟨⟨U,rfl⟩,hu⟩ ⟨⟨W,rfl⟩,hw⟩ q
    constructor
    · refine ⟨U ++ scaleRealizedWord q W,?_⟩
      rw [realizedWordPair_append_cohomology, scaleRealizedWord_cohomology]
    · intro y hy
      exact Submodule.add_mem _ (hu y hy) (Submodule.smul_mem _ q (hw y hy))

/-- Each request can use a different genuine word. A successful run
constructs a single certificate with the original seed. Failure singles
out one link that every order-respecting word misses. -/
theorem original_word (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (x : ℕ → RationalSingularCohomology H.analytification (2*p))
    (hx : x 0 = H.cycleClass p a) (m : ℕ) :
    (∃ i < m, ∀ A, licensed H p A → respects x m A → A (x i) ∈ past x i) ∨
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = a ∧
      respects x m (realizedWordPair C.word).cohomologyOperator ∧
      (∀ i < m, (realizedWordPair C.word).cohomologyOperator (x i) ∉ past x i) ∧
      ∀ i ≤ m, x i ∈ Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1)) := by
  rcases one_word x m (licensed H p) (licensed_zero H p) (licensed_join H p) with dead | ⟨A,⟨⟨W,rfl⟩,hw⟩,r,live⟩
  · exact Or.inl dead
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    ⟨W,fun y => hw _ y.2,a,ha⟩
  let P := Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1))
  refine Or.inr ⟨C,rfl,r,live,advance r live P ?_ ?_⟩
  · rw [hx]
    exact Submodule.subset_span ⟨0,rfl⟩
  · have h : P ≤ P.comap (realizedWordPair W).cohomologyOperator := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change (C.hodgeOrbit (j+1)).1 ∈ P
      exact Submodule.subset_span ⟨j+1,rfl⟩
    exact fun _ hy => h hy

/-- Grow the order from the full geometric alphabet on V. Every new
pulse has an actual native representative and leaves the earlier pulses.
The final word is fixed for the entire orbit. -/
theorem grow_original (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (budget : ℕ) :
    ∃ (n : ℕ) (x : ℕ → RationalSingularCohomology H.analytification (2*p))
      (C : RealizedCorrespondenceKrylovCertificate V H p),
      n ≤ budget ∧ x 0 = H.cycleClass p a ∧ C.seedCycle = a ∧
      respects x n (realizedWordPair C.word).cohomologyOperator ∧
      (∀ i < n, x (i+1) ∉ past x i) ∧
      (∀ i ≤ n, x i ∈ Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1))) ∧
      (∀ i ≤ n, ∃ Z, H.cycleClass p Z = x i) ∧
      (n = budget ∨ ∀ B, licensed H p B → respects x n B → B (x n) ∈ past x n) := by
  obtain ⟨n,x,A,hn,hx,ha',r,l,stop⟩ :=
    grow (H.cycleClass p a) (licensed H p) (licensed_zero H p) (licensed_join H p) budget
  rcases original_word H p a ha x hx n with ⟨i,hi,dead⟩ | ⟨C,hC,rc,_,span⟩
  · exact False.elim (l i hi (dead A ha' r))
  refine ⟨n,x,C,hn,hx,hC,rc,?_,span,?_,stop⟩
  · intro i hi he
    obtain ⟨q,hq⟩ := r i hi
    apply l i hi
    simpa only [sub_add_cancel] using (past x i).add_mem hq ((past x i).smul_mem q he)
  · have src : Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1)) ≤
        LinearMap.range (H.cycleClass p) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨C.nativeOrbit j,C.nativeOrbit_cycleClass j⟩
    exact fun i hi => src (span i hi)

/-- DOT's global search on licensed operators. The returned list gives
one actual correspondence certificate, with the original cycle seed. -/
theorem global_original (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    {r : ℕ} (read : Fin r → RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, licensed H p A) :
    (∃ A ∈ Submodule.span ℚ S, Global.receipt (H.cycleClass p a) read A ≠ 0) ↔
    ∃ (w : List (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
      (C : RealizedCorrespondenceKrylovCertificate V H p),
      w.length ≤ ∑ j : Fin r, j.val ∧ (∀ B ∈ w, B ∈ S) ∧
      C.seedCycle = a ∧ (realizedWordPair C.word).cohomologyOperator = w.sum ∧
      Global.receipt (H.cycleClass p a) read (realizedWordPair C.word).cohomologyOperator ≠ 0 := by
  rw [Global.global_test]
  have lists (w : List (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
      (good : ∀ B ∈ w, B ∈ S) : licensed H p w.sum := by
    induction w with
    | nil => exact licensed_zero H p
    | cons B w ih =>
      have ok := ih (fun T ht => good T (List.mem_cons_of_mem _ ht))
      rw [List.sum_cons]
      simpa only [one_smul] using
        licensed_join H p B w.sum (hs B (good B (by simp))) ok 1
  constructor
  · rintro ⟨w,len,good,h⟩
    obtain ⟨⟨W,eq⟩,hw⟩ := lists w good
    let C : RealizedCorrespondenceKrylovCertificate V H p :=
      ⟨W,fun y => by rw [eq]; exact hw _ y.2,a,ha⟩
    exact ⟨w,C,len,good,rfl,eq,by rw [← eq] at h; exact h⟩
  · rintro ⟨w,C,len,good,_,eq,h⟩
    exact ⟨w,len,good,by rw [← eq]; exact h⟩

open GSTClassicalHodgeGeometricPeriodDeterminant GSTClassicalHodgeGeometricMatrixRankLanding

theorem cyclic_read [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (ok : Global.receipt (H.cycleClass p C.seedCycle) read
      (realizedWordPair C.word).cohomologyOperator ≠ 0) :
    C.IsKrylovCyclic := by
  classical
  let a := C.seedCycle
  have seed : C.seedCycle = a := rfl
  let d := Module.finrank ℚ (ClassicalHodgeFiber V H p)
  let b := Module.finBasis ℚ (ClassicalHodgeFiber V H p)
  let z : Fin d → ClassicalHodgeFiber V H p := fun j => C.hodgeOrbit j.val
  let q : Fin d → ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ :=
    fun i => (read i).comp (rationalHodgeSubspace (H.hodgeBigrading p)).subtype
  let T := (realizedWordPair C.word).cohomologyOperator
  have tick (j : ℕ) : (C.hodgeOrbit j).1 = T^[j] (H.cycleClass p a) := by
    induction j with
    | zero =>
      change H.cycleClass p C.seedCycle = H.cycleClass p a
      rw [seed]
    | succ j ih =>
      rw [Function.iterate_succ_apply',← ih]
      rfl
  have he : periodMatrix z q = Matrix.of (fun i j : Fin d =>
      read i (T^[j.val] (H.cycleClass p a))) := by
    ext i j
    exact congrArg (read i) (tick j.val)
  have hdet : (periodMatrix z q).det ≠ 0 := by
    rw [he]
    exact ok
  let M := geometricCoordinateMatrix b z
  have hu : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (coordinate_det_ne_zero_of_period_det_ne_zero b z q hdet)
  refine top_unique ?_
  intro x _
  have e := geometric_matrix_right_inverse_reconstructs b z M⁻¹
    (Matrix.mul_nonsing_inv M hu) x
  rw [← e]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.val,rfl⟩)

/-- At the independently measured dimension, the finite unit-weight
test returns a cyclic certificate in the original hypothesis type.
The test is on the rational span. No realized word is supplied. -/
theorem global_cyclic_with_seed [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, licensed H p A)
    (hit : ∃ A ∈ Submodule.span ℚ S, Global.receipt (H.cycleClass p a) read A ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic := by
  classical
  obtain ⟨w,C,_,_,seed,_,ok⟩ := (global_original H p a ha read S hs).mp hit
  refine ⟨C,seed,cyclic_read H p C read ?_⟩
  rw [seed]
  exact ok

theorem global_cyclic [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, licensed H p A)
    (hit : ∃ A ∈ Submodule.span ℚ S, Global.receipt (H.cycleClass p a) read A ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨C,_,h⟩ := global_cyclic_with_seed H p a ha read S hs hit
  exact ⟨C,h⟩

/-- Finite search in both banks. A live test from rational spans
admits a seed made by adding at most d actual bank cycles, with no
supplied target columns. The very same seed is used by the certificate. -/
theorem joint_certificate [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (read : Fin (Module.finrank ℚ (ClassicalHodgeFiber V H p)) →
      RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ)
    (D : Set (codimensionCycles V.X p))
    (hd : ∀ z ∈ D, H.cycleClass p z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (S : Set (Module.End ℚ (RationalSingularCohomology H.analytification (2*p))))
    (hs : ∀ A ∈ S, licensed H p A)
    (hit : ∃ z ∈ Submodule.span ℚ D, ∃ A ∈ Submodule.span ℚ S,
      Global.receipt (H.cycleClass p z) read A ≠ 0) :
    ∃ (v : List (codimensionCycles V.X p))
      (C : RealizedCorrespondenceKrylovCertificate V H p),
      v.length ≤ Module.finrank ℚ (ClassicalHodgeFiber V H p) ∧
      (∀ a ∈ v, a ∈ D) ∧ C.seedCycle = v.sum ∧ C.IsKrylovCyclic := by
  obtain ⟨v,w,len,good,hw,letters,ok⟩ := (Global.joint_test (H.cycleClass p) read D S).mp hit
  have seed : H.cycleClass p v.sum ∈ rationalHodgeSubspace (H.hodgeBigrading p) := by
    let P := (rationalHodgeSubspace (H.hodgeBigrading p)).comap (H.cycleClass p)
    exact P.list_sum_mem (fun a ha => hd a (good a ha))
  have test := (Global.global_test (H.cycleClass p v.sum) read S).mpr ⟨w,hw,letters,ok⟩
  obtain ⟨C,hc,cyc⟩ := global_cyclic_with_seed H p v.sum seed read S hs test
  exact ⟨v,C,len,good,hc,cyc⟩

#print axioms joint_certificate
#print axioms global_cyclic
#print axioms global_original
#print axioms grow_original
#print axioms original_word
end GSTPermanentDivision.S
end
