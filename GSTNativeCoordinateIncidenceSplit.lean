import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Exact projective-coordinate incidence control for the product calibration.

Each coordinate of P¹ over an algebraically closed field is represented
by Option K (none is infinity). A linear homogeneous factor with finite
root a vanishes precisely at some a. The p rows of product sections have
distinct roots in each coordinate. Their common zero locus is therefore
the union of coordinate branches indexed by injections, and the
complementary coordinate slice meets each branch in one point or not at all.

This is the pointwise product-coordinate calculation; not a construction
of arbitrary-X Hodge data or a claim that every projective scheme splits
as a product. The geometric scheme-level interpretation requires the
actual product embedding, multihomogeneous sections and signed class
calibration independently established.
-/
noncomputable section
namespace GSTNativeCoordinateIncidenceSplit
open scoped BigOperators
variable {I J K : Type*}
variable (a : J → I → K)

def cutRow (x : I → Option K) (j : J) : Prop :=
  ∃ i : I, x i = some (a j i)

def commonCut (x : I → Option K) : Prop := ∀ j, cutRow a x j

def branch (f : J → I) (x : I → Option K) : Prop :=
  ∀ j, x (f j) = some (a j (f j))

/-- Two distinct roots in a fixed axis cannot occupy the same coordinate.
Thus each common cut point belongs to one genuinely injective branch. -/
theorem commonCut_iff_branches (hroots : ∀ i, Function.Injective (fun j => a j i))
    (x : I → Option K) :
    commonCut a x ↔ ∃ f : J → I, Function.Injective f ∧ branch a f x := by
  constructor
  · intro h
    have h' : ∀ j, ∃ i, x i = some (a j i) := h
    choose f hf using h'
    refine ⟨f, ?_, hf⟩
    intro j k hjk
    have he : some (a j (f j)) = some (a k (f j)) := by
      rw [← hf j, hjk, hf k]
    exact hroots (f j) (Option.some.inj he)
  · rintro ⟨f, _, h⟩ j
    exact ⟨f j, h j⟩

def slice (T : Set I) (c : I → K) (x : I → Option K) : Prop :=
  ∀ i, i ∉ T → x i = some (c i)

/-- The complementary coordinate slice's constants are chosen away
from every branch root. If a branch matches the slice's free axes,
their unique contact fixes every axis. Otherwise they cannot meet. -/
theorem branch_slice_iff (f : J → I) (c : I → K) (T : Set I)
    (haway : ∀ j i, c i ≠ a j i)
    (hf : Function.Injective f) :
    (∃ x : I → Option K, branch a f x ∧ slice T c x) ↔
    Set.range f ⊆ T := by
  classical
  constructor
  · rintro ⟨x, hx, hs⟩ _ ⟨j, rfl⟩
    by_contra hn
    exact haway j (f j) (Option.some.inj ((hs (f j) hn).symm.trans (hx j)))
  · intro hsub
    let x : I → Option K := fun i =>
      if h : i ∈ Set.range f then some (a (Classical.choose h) i) else some (c i)
    have hfix (j : J) : x (f j) = some (a j (f j)) := by
      have he : f j ∈ Set.range f := ⟨j, rfl⟩
      unfold x
      rw [dif_pos he]
      have hchoose : Classical.choose he = j := hf (Classical.choose_spec he)
      rw [hchoose]
    refine ⟨x, hfix, ?_⟩
    intro i hi
    have hnot : i ∉ Set.range f := fun h => hi (hsub h)
    change (if h : i ∈ Set.range f then some (a (Classical.choose h) i) else some (c i)) = some (c i)
    rw [dif_neg hnot]

/-- Exactly one global rational-point contact when the two complementary
coordinate axis sets match. In the corresponding genuine product local
coordinates the tangent spaces are complementary; every factor has
simple multiplicity. -/
theorem matching_branch_single_contact (f : J → I) (c : I → K)
    (haway : ∀ j i, c i ≠ a j i) (hf : Function.Injective f) :
    ∃! x : I → Option K, branch a f x ∧ slice (Set.range f) c x := by
  obtain ⟨x,hx,hs⟩ :=
    (branch_slice_iff a f c (Set.range f) haway hf).mpr (fun _ h => h)
  refine ⟨x, ⟨hx,hs⟩, ?_⟩
  intro y hy
  funext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hi
    rw [hy.1 j, hx j]
  · rw [hy.2 i hi, hs i hi]

/-- A mismatched slice cannot make an accidental contact elsewhere,
including at infinity. -/
theorem mismatched_branch_no_contact (f : J → I) (c : I → K) (T : Set I)
    (haway : ∀ j i, c i ≠ a j i) (hf : Function.Injective f)
    (hmis : ¬ Set.range f ⊆ T) :
    ¬ ∃ x : I → Option K, branch a f x ∧ slice T c x :=
  fun h => hmis ((branch_slice_iff a f c T haway hf).mp h)

#print axioms commonCut_iff_branches
#print axioms branch_slice_iff
#print axioms matching_branch_single_contact
#print axioms mismatched_branch_no_contact
end GSTNativeCoordinateIncidenceSplit
