import GSTNativeGlobalNavigationCocycle
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-! Exact rational phase-slice cancellation. A genuine slice homotopy
supplies the shift invariance; this module does not assert its geometric
existence or that every Hodge direction belongs to the resulting bank. -/
noncomputable section
namespace GSTNativePhaseSliceContrast
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Weights retained in one actual phase-translation orbit. -/
def cosetSum (H : AddSubgroup G) (w : G → ℚ) (q : G ⧸ H) : ℚ := by
  classical
  exact ∑ g ∈ Finset.univ.filter (fun g => QuotientAddGroup.mk' H g = q), w g

/-- The translation subgroup on which every genuine slice read is constant. -/
def invariantShifts (slice : G → V) : AddSubgroup G where
  carrier := {h | ∀ g, slice (g+h)=slice g}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb g
    rw [← add_assoc,hb,ha]
  neg_mem' := by
    intro a ha g
    have he := (ha (g + -a)).symm
    convert he using 1 <;> congr 1 <;> abel

/-- One phase homotopy gives every integral iterate of the shift. -/
theorem cyclic_shift_mem (slice:G→V) (s:G)
    (hs:∀ g,slice (g+s)=slice g) :
    AddSubgroup.zmultiples s ≤ invariantShifts slice := by
  rw [AddSubgroup.zmultiples_eq_closure]
  apply (AddSubgroup.closure_le _).mpr
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  subst a
  exact hs

theorem cyclic_shift_invariant (slice:G→V) (s:G)
    (hs:∀ g,slice (g+s)=slice g) (a:G)
    (ha:a∈AddSubgroup.zmultiples s) (g:G) : slice (g+a)=slice g :=
  cyclic_shift_mem slice s hs ha g

/-- Orbit-constant slice reads pair only with the total weight in each
orbit, independent of how the weight was redistributed inside it. -/
theorem coset_sum_kills_slice (H:AddSubgroup G) (w:G→ℚ)
    (slice:G→V) (hs:∀ a∈H,∀ g,slice (g+a)=slice g)
    (hw:∀ q:G ⧸ H,cosetSum H w q=0) :
    ∑ g,w g • slice g=0 := by
  classical
  letI : Fintype (G ⧸ H) := Fintype.ofSurjective (QuotientAddGroup.mk' H)
    (QuotientAddGroup.mk'_surjective H)
  let f:G→G ⧸ H := QuotientAddGroup.mk' H
  let r:(G ⧸ H)→G := fun q=>Classical.choose (QuotientAddGroup.mk'_surjective H q)
  have hr:∀ q,f (r q)=q := fun q=>Classical.choose_spec (QuotientAddGroup.mk'_surjective H q)
  have hf:∀ g,slice g=slice (r (f g)) := by
    intro g
    have he:QuotientAddGroup.mk' H g=QuotientAddGroup.mk' H (r (f g)) :=
      (hr (f g)).symm
    obtain ⟨a,ha,hea⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp he
    rw [← hea,hs a ha g]
  calc
    ∑ g,w g • slice g = ∑ q:(G ⧸ H), ∑ g∈Finset.univ.filter (fun g=>f g=q),w g • slice g := by
      rw [Finset.sum_fiberwise Finset.univ f]
    _ = ∑ q:(G ⧸ H), ∑ g∈Finset.univ.filter (fun g=>f g=q),w g • slice (r q) := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro g hg
      rw [hf g,(Finset.mem_filter.mp hg).2]
    _ = ∑ q:(G ⧸ H), cosetSum H w q • slice (r q) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [cosetSum,Finset.sum_smul]
    _ = 0 := by simp [hw]

/-- For all possible invariant rational reads, the coset-sum vanishing
test is also necessary; no assertion of geometric read independence. -/
theorem coset_sum_exact_universal_test (H:AddSubgroup G) (w:G→ℚ) :
    (∀ q:G ⧸ H,cosetSum H w q=0) ↔
      ∀ s:G→ℚ,(∀ a∈H,∀ g,s (g+a)=s g)→∑ g,w g • s g=0 := by
  constructor
  · intro hw s hs
    exact coset_sum_kills_slice H w s hs hw
  · intro h q
    classical
    let s:G→ℚ := fun g=>if QuotientAddGroup.mk' H g=q then 1 else 0
    have hs:∀ a∈H,∀ g,s (g+a)=s g := by
      intro a ha g
      have hz:QuotientAddGroup.mk' H a=0 :=
        (QuotientAddGroup.eq_zero_iff a).mpr ha
      change (if QuotientAddGroup.mk' H (g+a)=q then (1:ℚ) else 0) =
        (if QuotientAddGroup.mk' H g=q then 1 else 0)
      rw [map_add,hz,add_zero]
    have he := h s hs
    have hf: ∑ g,w g • s g = cosetSum H w q := by
      unfold cosetSum
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      change w g • (if QuotientAddGroup.mk' H g=q then (1:ℚ) else 0) =
        (if QuotientAddGroup.mk' H g=q then w g else 0)
      by_cases hg:QuotientAddGroup.mk' H g=q <;> simp only [hg,if_true,if_false,smul_eq_mul,mul_one,mul_zero]
    rw [← hf]
    exact he

/-- On a phase-transport family of middle-dimensional sources, each
column controls exactly its associated slice weight test. -/
def primitivePhaseWeights {I:Type*} (s:I→G) (w:G→ℚ) : Prop :=
  ∀ i,∀ q:G ⧸ AddSubgroup.zmultiples (s i),cosetSum (AddSubgroup.zmultiples (s i)) w q=0

theorem all_column_slices_cancel {I:Type*} (s:I→G) (w:G→ℚ)
    (slice:I→G→V) (hs:∀ i g,slice i (g+s i)=slice i g)
    (hw:primitivePhaseWeights s w) :
    ∀ i,∑ g,w g • slice i g=0 := by
  intro i
  apply coset_sum_kills_slice (AddSubgroup.zmultiples (s i)) w (slice i)
  · intro a ha g
    exact cyclic_shift_invariant (slice i) (s i) (hs i) a ha g
  · exact hw i

theorem polarization_slice_bank {I:Type*} [Fintype I]
    (s:I→G) (w:G→ℚ) (mult:I→ℚ) (slice:I→G→V)
    (hs:∀ i g,slice i (g+s i)=slice i g)
    (hw:primitivePhaseWeights s w) :
    ∑ i,mult i • (∑ g,w g • slice i g)=0 := by
  simp [all_column_slices_cancel s w slice hs hw]

/-- A primitive column generating the whole phase group requires only
the global zero-sum condition. -/
theorem generating_shift_zero_sum (s:G) (w:G→ℚ) (slice:G→V)
    (hs:∀ g,slice (g+s)=slice g)
    (hgen:AddSubgroup.zmultiples s=⊤) (hw:∑ g,w g=0) :
    ∑ g,w g • slice g=0 := by
  have hconst:∀ g,slice g=slice 0 := by
    intro g
    have hg:g∈AddSubgroup.zmultiples s := by rw [hgen]; exact AddSubgroup.mem_top g
    simpa using cyclic_shift_invariant slice s hs g hg 0
  calc
    ∑ g,w g • slice g = ∑ g,w g • slice 0 :=
      Finset.sum_congr rfl (fun g _=>by rw [hconst g])
    _ = (∑ g,w g) • slice 0 := by rw [Finset.sum_smul]
    _ = 0 := by rw [hw,zero_smul]

/-- A single cyclic phase unit generates all slices. -/
theorem one_zmod_generating (m:ℕ) [NeZero m] :
    AddSubgroup.zmultiples (1:ZMod m)=⊤ := by
  apply top_unique
  intro g _
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(g.val:ℤ),by
    simp [ZMod.natCast_zmod_val]⟩

theorem single_cyclic_phase_zero_sum (m:ℕ) [NeZero m]
    (w:ZMod m→ℚ) (slice:ZMod m→V)
    (hs:∀ g,slice (g+1)=slice g) (hw:∑ g,w g=0) :
    ∑ g,w g • slice g=0 :=
  generating_shift_zero_sum 1 w slice hs (one_zmod_generating m) hw

#print axioms cyclic_shift_mem
#print axioms coset_sum_kills_slice
#print axioms coset_sum_exact_universal_test
#print axioms all_column_slices_cancel
#print axioms polarization_slice_bank
#print axioms generating_shift_zero_sum
#print axioms one_zmod_generating
#print axioms single_cyclic_phase_zero_sum
end GSTNativePhaseSliceContrast
