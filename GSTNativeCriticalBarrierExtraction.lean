import GSTNativeDetectorBarrier

/-! Original-X obstruction is tested exactly by independently normalized
actual branch classes, when the native dual-flag geometry supplies the
relative detector decomposition. No chosen detector is used to define
the branch classes. -/
noncomputable section
namespace GSTNativeCriticalBarrierExtraction
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeRelativeDetectorDecomposition GSTNativeFiniteChainCalibration
open GSTNativeDetectorBarrier
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem branch_barrier_iff (X : TopCat) (W : Set X) (n : ℕ)
    (z : cycles X n)
    (disk : J → (singularChainsOf X).X n) (θ : J → cocycles X n)
    (hzero : ∀ j c, cochainRead X n (θ j) (complementChain X W n c)=0)
    (hnorm : ∀ i j, cochainRead X n (θ j) (disk i) = if i=j then 1 else 0)
    (w : J → ℚ)
    (hrel : z.val - (∑ i, w i • disk i) ∈ obstructionSpace X W n) :
    (∃ j, cochainRead X n (θ j) z.val ≠ 0) ↔ z.val ∉ obstructionSpace X W n := by
  have hann (j : J) : obstructionSpace X W n ≤ LinearMap.ker (cochainRead X n (θ j)) := by
    apply sup_le
    · rintro _ ⟨a,rfl⟩
      exact LinearMap.mem_ker.mpr (hzero j a)
    · rintro _ ⟨a,rfl⟩
      exact LinearMap.mem_ker.mpr (cocycle_boundary_vanishes X n (θ j) a)
  have hread (j : J) : cochainRead X n (θ j) z.val = w j := by
    have h := LinearMap.mem_ker.mp (hann j hrel)
    rw [map_sub, sub_eq_zero] at h
    rw [h,map_sum]
    simp only [map_smul,hnorm,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  constructor
  · rintro ⟨j,hj⟩ hz
    exact hj (LinearMap.mem_ker.mp (hann j hz))
  · intro hz
    by_contra hh
    push_neg at hh
    have hw : ∀ j,w j=0 := fun j => (hread j).symm.trans (hh j)
    apply hz
    simpa [hw] using hrel

theorem actual_detector_branch_iff (X : TopCat) (W : Set X) (n : ℕ)
    (q : singularCohomologyOf X n →ₗ[ℚ] ℚ) (z : cycles X n)
    (hdet : ∀ φ : cocycles X n, q (classOfCocycle X n φ) = φ.val.hom z)
    (disk : J → (singularChainsOf X).X n) (θ : J → cocycles X n)
    (hzero : ∀ j c, cochainRead X n (θ j) (complementChain X W n c)=0)
    (hnorm : ∀ i j, cochainRead X n (θ j) (disk i) = if i=j then 1 else 0)
    (w : J → ℚ)
    (hrel : z.val - (∑ i, w i • disk i) ∈ obstructionSpace X W n) :
    (∃ j, q (classOfCocycle X n (θ j)) ≠ 0) ↔ z.val ∉ obstructionSpace X W n := by
  have hb := branch_barrier_iff X W n z disk θ hzero hnorm w hrel
  constructor
  · rintro ⟨j,hj⟩
    apply hb.mp
    refine ⟨j,?_⟩
    rw [cochainRead_apply, ← hdet]
    exact hj
  · intro hz
    obtain ⟨j,hj⟩ := hb.mpr hz
    refine ⟨j,?_⟩
    rw [hdet, ← cochainRead_apply]
    exact hj

#print axioms branch_barrier_iff
#print axioms actual_detector_branch_iff
end GSTNativeCriticalBarrierExtraction
