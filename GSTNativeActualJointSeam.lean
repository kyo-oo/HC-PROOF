import GSTNativeJointSeamAcyclic
import GSTNativeActualComplementIntersection
import GSTNativeActualBarrierTransport

/-! Joint avoidance specialized to honest rational singular complement chains.
    Relative seam exactness is an independent geometric receipt, not a
    consequence of individual avoidance or of a formal GST label. -/
noncomputable section
namespace GSTNativeActualJointSeam

open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeRelativeDetectorDecomposition GSTNativeDetectorBarrier
open GSTNativeFixedActualSeamRead GSTNativeSharedSeamRead
open GSTNativeActualBarrierTransport GSTNativeActualComplementIntersection
open GSTNativeJointSeamObstruction GSTNativeJointSeamAcyclic

abbrev compRange (X:TopCat) (W:Set X) (n:ℕ) :=
    LinearMap.range (complementChain X W n).hom

abbrev bd (X:TopCat) (n:ℕ) :=
    ((singularChainsOf X).d (n+1) n).hom

/-- Boundaries of true complement simplices remain true complement chains. -/
theorem complement_boundary (X:TopCat) (W:Set X) (n:ℕ) :
    compRange X W (n+1) ≤ (compRange X W n).comap (bd X n) := by
  rintro c ⟨a,rfl⟩
  change bd X n (push (complementInclusion X W) (n+1) a) ∈ compRange X W n
  rw [←push_boundary]
  exact ⟨(singularChainsOf (TopCat.of ↥Wᶜ)).d (n+1) n a,rfl⟩

theorem complement_sum_boundary (X:TopCat) (W T:Set X) (n:ℕ) :
    compRange X W (n+1) ⊔ compRange X T (n+1) ≤
      (compRange X W n ⊔ compRange X T n).comap (bd X n) := by
  apply sup_le
  · exact (complement_boundary X W n).trans (Submodule.comap_mono le_sup_left)
  · exact (complement_boundary X T n).trans (Submodule.comap_mono le_sup_right)

theorem bd_sq_zero (X:TopCat) (n:ℕ) :
    (bd X n).comp (bd X (n+1))=0 := by
  ext a
  change (((singularChainsOf X).d (n+2) (n+1) ≫
    (singularChainsOf X).d (n+1) n).hom a) = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

/-- Exact degree n+1 relative acyclicity of the genuine sum of the two
    complement chain images. It is not asserted unconditionally. -/
def RelativeSeamExact (X:TopCat) (W T:Set X) (n:ℕ) : Prop :=
  ∀ b:Ch X (n+1), bd X n b ∈ compRange X W n ⊔ compRange X T n →
    ∃ e:Ch X (n+2), b-bd X (n+1) e ∈
      compRange X W (n+1) ⊔ compRange X T (n+1)

theorem actual_joint_avoidance_iff (X:TopCat.{0}) (W T:Set X) (n:ℕ)
    (z c1 c2:Ch X n) (b:Ch X (n+1))
    (h1:c1 ∈ compRange X W n) (h2:c2 ∈ compRange X T n)
    (hz1:z-c1 ∈ LinearMap.range (bd X n)) (hb:bd X n b=c1-c2) :
    z∈obstructionSpace X (W∪T) n ↔
      b∈(compRange X W n).comap (bd X n) ⊔
         (compRange X T n).comap (bd X n) := by
  have h := joint_avoidance_iff (bd X n) (compRange X W n)
    (compRange X T n) z c1 c2 b h1 h2 hz1 hb
  rw [actual_complement_range_inf X n W T] at h
  exact h

theorem actual_individual_avoidance_to_joint (X:TopCat.{0})
    (W T:Set X) (n:ℕ) (hex:RelativeSeamExact X W T n)
    (z:Ch X n) (hW:z∈obstructionSpace X W n)
    (hT:z∈obstructionSpace X T n) :
    z∈obstructionSpace X (W∪T) n := by
  have h := individual_avoidance_to_joint (bd X n) (bd X (n+1))
    (compRange X W n) (compRange X T n)
    (compRange X W (n+1)) (compRange X T (n+1))
    (complement_boundary X W n) (complement_boundary X T n)
    (bd_sq_zero X n) hex z hW hT
  rw [actual_complement_range_inf X n W T] at h
  exact h

/-- Under actual relative seam acyclicity, a union has no novel detector
    nonavoidance: a nonzero supported read forces a supported read on one
    of its genuine carriers. -/
theorem actual_union_supported_read_descends (X:TopCat.{0})
    (W T:Set X) (n:ℕ) (hex:RelativeSeamExact X W T n)
    (z:cycles X n)
    (h : z.val∉obstructionSpace X (W∪T) n) :
    (∃ φ:cocycles X n,
      (∀ a,cochainRead X n φ (complementChain X W n a)=0) ∧ cochainRead X n φ z.val=1)
      ∨ (∃ φ:cocycles X n,
      (∀ a,cochainRead X n φ (complementChain X T n a)=0) ∧ cochainRead X n φ z.val=1) := by
  classical
  by_cases hW : z.val∈obstructionSpace X W n
  · right
    apply (supported_unit_read_iff X T n z).mpr
    intro hT
    exact h (actual_individual_avoidance_to_joint X W T n hex z.val hW hT)
  · left
    exact (supported_unit_read_iff X W n z).mpr hW

#print axioms complement_boundary
#print axioms complement_sum_boundary
#print axioms bd_sq_zero
#print axioms actual_joint_avoidance_iff
#print axioms actual_individual_avoidance_to_joint
#print axioms actual_union_supported_read_descends
end GSTNativeActualJointSeam
