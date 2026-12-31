import GSTNativeCoherentBankPulse
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Noetherian

/-! Actual cross-grade incidence branch extraction.

The operands are genuine global coherent ideal sheaves on one original
scheme. Their closed intersection, including nonproper components, is
computed before any detector is supplied. We then collect precisely the
generic points of its irreducible components at a chosen coheight.
This is NOT a claim that their cohomology classes escape a known span.
-/
noncomputable section
namespace GSTNativeIncidenceBranchBank
open AlgebraicGeometry TopologicalSpace
attribute [local instance] Classical.decEq Classical.propDecidable
universe u
variable {X : Scheme.{u}}

/-- Intersection of actual closed support loci, not a support label. -/
def collision (I J : X.IdealSheafData) : Set X :=
  (I.support : Set X) ∩ (J.support : Set X)

theorem collision_closed (I J : X.IdealSheafData) : IsClosed (collision I J) :=
  I.support.isClosed.inter J.support.isClosed

/-- Grade filter after taking the irreducible components of the actual
intersection. The generic points are those of the subspace, not arbitrary
specializations in the ambient variety. -/
def branchSet (I J : X.IdealSheafData) (p : ℕ) : Set X :=
  {x | ∃ y : collision I J, y ∈ genericPoints (collision I J) ∧
    (y : X) = x ∧ Order.coheight x = p}

theorem branchSet_finite [IsNoetherian X] (I J : X.IdealSheafData) (p : ℕ) :
    (branchSet I J p).Finite := by
  have hf : (genericPoints (collision I J)).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  apply (hf.image (fun y : collision I J => (y : X))).subset
  rintro x ⟨y,hy,he,_⟩
  exact ⟨y,hy,he⟩

def branchBank [IsNoetherian X] (I J : X.IdealSheafData) (p : ℕ) : Finset X :=
  (branchSet_finite I J p).toFinset

theorem mem_branchBank [IsNoetherian X] (I J : X.IdealSheafData) (p : ℕ) (x : X) :
    x ∈ branchBank I J p ↔ x ∈ branchSet I J p :=
  Set.Finite.mem_toFinset _

theorem branch_in_collision (I J : X.IdealSheafData) (p : ℕ) (x : X)
    (hx : x ∈ branchSet I J p) : x ∈ collision I J := by
  obtain ⟨y,_,rfl,_⟩ := hx
  exact y.property

theorem branch_grade (I J : X.IdealSheafData) (p : ℕ) (x : X)
    (hx : x ∈ branchSet I J p) : Order.coheight x = p := by
  obtain ⟨_,_,_,he⟩ := hx
  exact he

/-- Same-grade support manipulation cannot create a new point label. It
must use intersecting inputs with lower-grade support, or a genuinely
different original-X geometric operation. -/
theorem same_grade_no_new_branch (I J : X.IdealSheafData) (p : ℕ)
    (S : Finset X) (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hsupport : (I.support : Set X) ⊆ ⋃ x ∈ S, closure ({x} : Set X))
    (x : X) (hx : x ∈ branchSet I J p) : x ∈ S := by
  have hI : x ∈ I.support := (branch_in_collision I J p x hx).1
  have h' := hsupport hI
  simp only [Set.mem_iUnion] at h'
  obtain ⟨y,hy,hxy⟩ := h'
  rwa [GSTNativeCoherentIdealPulse.eq_of_same_grade_mem_closure X p y x
    (hgrade y hy) (branch_grade I J p x hx) hxy]

/-- Every cross-grade branch with a strictly greater selected coheight
is a new geometric point relative to either input bank. No claim about
linear independence of the associated cohomology classes is made. -/
theorem cross_grade_new_point (I J : X.IdealSheafData) (p : ℕ) (S T : Finset X)
    (hS : ∀ y ∈ S, Order.coheight y < p) (hT : ∀ y ∈ T, Order.coheight y < p)
    (x : X) (hx : x ∈ branchSet I J p) : x ∉ S ∪ T := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have he := hS x h
    rw [branch_grade I J p x hx] at he
    exact (lt_irrefl _ he)
  · have he := hT x h
    rw [branch_grade I J p x hx] at he
    exact (lt_irrefl _ he)

/-- Collision selection is symmetric; reversing the two input supports
does not create a hidden seam curvature by an order of labels. -/
theorem branchSet_comm (I J : X.IdealSheafData) (p : ℕ) :
    branchSet I J p = branchSet J I p := by
  unfold branchSet collision
  rw [Set.inter_comm (I.support : Set X) (J.support : Set X)]

/-- When every irreducible collision component has the selected grade,
the finite branch bank recovers the entire actual closed intersection.
This includes nonproper incidence and disconnected ambient schemes. -/
theorem pure_collision_decomposes [IsNoetherian X]
    (I J : X.IdealSheafData) (p : ℕ)
    (hpure : ∀ y : collision I J, y ∈ genericPoints (collision I J) →
      Order.coheight (y : X) = p) :
    (⋃ x ∈ branchBank I J p, closure ({x} : Set X)) = collision I J := by
  apply le_antisymm
  · intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    have hc : x ∈ collision I J :=
      branch_in_collision I J p x ((mem_branchBank I J p x).mp hx)
    exact closure_minimal (Set.singleton_subset_iff.mpr hc) (collision_closed I J) hxy
  · intro y hy
    let D := collision I J
    letI : QuasiSober D := (collision_closed I J).isClosedEmbedding_subtypeVal.quasiSober
    let y' : D := ⟨y,hy⟩
    let C : irreducibleComponents D :=
      ⟨irreducibleComponent y', irreducibleComponent_mem_irreducibleComponents y'⟩
    let z : genericPoints D := genericPoints.ofComponent C
    have hz : y' ∈ closure ({(z : D)} : Set D) := by
      rw [(genericPoints.isGenericPoint_ofComponent C).def]
      exact mem_irreducibleComponent
    let x : X := ((z : D) : X)
    have hbank : x ∈ branchBank I J p := (mem_branchBank I J p x).mpr
      ⟨(z : D),z.property,rfl,hpure _ z.property⟩
    have hmap : (Subtype.val : D → X) '' closure ({(z : D)} : Set D) =
        closure ({x} : Set X) := by
      rw [← (collision_closed I J).isClosedEmbedding_subtypeVal.closure_image_eq,
        Set.image_singleton]
    simp only [Set.mem_iUnion]
    exact ⟨x,hbank,by rw [← hmap]; exact ⟨y',hz,rfl⟩⟩

#print axioms pure_collision_decomposes
#print axioms collision_closed
#print axioms branchSet_finite
#print axioms same_grade_no_new_branch
#print axioms cross_grade_new_point
#print axioms branchSet_comm
end GSTNativeIncidenceBranchBank
