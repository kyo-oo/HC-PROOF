import GSTNativeIncidenceBranchBank

/-! Actual support navigation in the owner's creation/destruction/survival
language. Cutting and deleting components are coherent, same-original-X
operations. Their order contrast can produce actual higher-coheight
incidence branches; mere pointwise coefficient permutations cannot.
-/
noncomputable section
namespace GSTNativeSupportIncidenceNavigation
open AlgebraicGeometry TopologicalSpace
open GSTNativeIncidenceBranchBank GSTNativeCoherentIdealPulse
universe u
variable {X : Scheme.{u}}

/-- The actual reduced intersection support, computed before the detector. -/
def cut (I C : X.IdealSheafData) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨collision I C, collision_closed I C⟩

/-- Remove the portion in the closed mask and take its actual closure.
This deletes components entirely trapped by the mask and preserves the
generic part of any escaping irreducible support. -/
def destroy (I C : X.IdealSheafData) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨closure ((I.support : Set X) \ (C.support : Set X)), isClosed_closure⟩

theorem support_cut (I C : X.IdealSheafData) :
    ((cut I C).support : Set X) = collision I C := by
  ext y
  simp [cut]

theorem support_destroy (I C : X.IdealSheafData) :
    ((destroy I C).support : Set X) =
      closure ((I.support : Set X) \ (C.support : Set X)) := by
  ext y
  simp [destroy]

/-- A genuine generic point outside the closed mask survives the deletion.
This holds before any cohomology read is known. -/
theorem survive_generic (x : X) (C : X.IdealSheafData)
    (hx : x ∉ C.support) :
    ((destroy (closurePulse X x) C).support : Set X) = closure ({x} : Set X) := by
  rw [support_destroy,closurePulse_support]
  change closure (closure ({x} : Set X) \ (C.support : Set X)) = closure ({x} : Set X)
  apply le_antisymm
  · exact closure_minimal Set.sdiff_subset isClosed_closure
  · apply closure_mono
    intro y hy
    have he : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨subset_closure (Set.mem_singleton x),hx⟩

/-- Destroy-after-cut is always the zero support, since the entire cut
lies inside the deletion mask. -/
theorem destroy_after_cut_empty (I C : X.IdealSheafData) :
    ((destroy (cut I C) C).support : Set X) = ∅ := by
  rw [support_destroy,support_cut,collision, Set.sdiff_eq_empty.mpr Set.inter_subset_right, closure_empty]

/-- On the original irreducible closure, cut-after-survival retains
the genuine incidence locus. This differs from destroy-after-cut
whenever the two actual input supports meet. -/
theorem cut_after_survival_incidence (x : X) (C : X.IdealSheafData)
    (hx : x ∉ C.support) :
    ((cut (destroy (closurePulse X x) C) C).support : Set X) =
      closure ({x} : Set X) ∩ (C.support : Set X) := by
  rw [support_cut,collision,survive_generic x C hx]

/-- Exact genuine geometric order asymmetry on a same-X support.
It is not a nonzero prescribed Hodge read. Independent class comparison
is still required for a selected incidence branch. -/
theorem support_order_asymmetry (x : X) (C : X.IdealSheafData)
    (hx : x ∉ C.support)
    (hmeet : (closure ({x} : Set X) ∩ (C.support : Set X)).Nonempty) :
    ((cut (destroy (closurePulse X x) C) C).support : Set X) ≠
      ((destroy (cut (closurePulse X x) C) C).support : Set X) := by
  rw [cut_after_survival_incidence x C hx,destroy_after_cut_empty]
  exact hmeet.ne_empty

/-- The two operations select an edge-local branch of the actual
intersection. This is the geometric support exposed by their order
contrast, not a preselected endpoint coefficient. -/
theorem selected_branch_on_order_contrast (x y : X) (C : X.IdealSheafData)
    (p : ℕ) (hx : x ∉ C.support)
    (hy : y ∈ branchSet (closurePulse X x) C p) :
    y ∈ (cut (destroy (closurePulse X x) C) C).support ∧
      y ∉ (destroy (cut (closurePulse X x) C) C).support := by
  constructor
  · change y ∈ ((cut (destroy (closurePulse X x) C) C).support : Set X)
    rw [cut_after_survival_incidence x C hx]
    have h := branch_in_collision (closurePulse X x) C p y hy
    rw [collision,closurePulse_support] at h
    exact h
  · change y ∉ ((destroy (cut (closurePulse X x) C) C).support : Set X)
    rw [destroy_after_cut_empty]
    simp

#print axioms support_order_asymmetry
#print axioms selected_branch_on_order_contrast
end GSTNativeSupportIncidenceNavigation
