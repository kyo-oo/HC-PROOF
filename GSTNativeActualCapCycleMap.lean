import GSTNativeActualCapDifferential

/-! Genuine cap takes actual cycles to actual cycles, and incoming
boundaries to incoming boundaries, for every closed cochain. This is
the chain-side half of the actual homology/cap comparison; the
geometric source and analytic Hodge type are independent. -/
noncomputable section
namespace GSTNativeActualCapCycleMap
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeActualCapDifferential
open scoped BigOperators

theorem capGen_zero_cochain (X : TopCat) (n k r : ℕ) (h:k+r≤n)
    (z:(singularChainsOf X).X n) : capGen X n k r h 0 z=0 := by
  obtain ⟨a,ha⟩:=chain_expansion X n z
  rw [ha,map_sum]
  simp only [map_smul,capGen_basis,LinearMap.zero_apply,zero_smul,smul_zero,Finset.sum_const_zero]

theorem delta_closed_zero (X:TopCat) (r:ℕ) (β:cocycles X r) :
    (cochainRead X r β).comp ((singularChainsOf X).d (r+1) r).hom=0 := by
  apply LinearMap.ext
  intro z
  exact cocycle_boundary_vanishes X r β z

theorem actual_cap_cycle_pos (X:TopCat) (a r:ℕ) (β:cocycles X r)
    (z:cycles X (a+r+1)) :
    capGen X (a+r+1) (a+1) r (by omega) (cochainRead X r β) z.val ∈ cycles X (a+1) := by
  have hz : (singularChainsOf X).d (a+r+1) (a+r) z.val=0 := by
    have hh := z.property
    change (singularChainsOf X).d (a+r+1) ((ComplexShape.up ℕ).prev (a+r+1)) z.val=0 at hh
    rw [CochainComplex.prev_nat_succ] at hh
    exact hh
  have H := capGen_diff X a r (cochainRead X r β) z.val
  rw [hz,map_zero,delta_closed_zero,capGen_zero_cochain,smul_zero,zero_sub,neg_eq_zero] at H
  change (singularChainsOf X).d (a+1) ((ComplexShape.up ℕ).prev (a+1))
    (capGen X (a+r+1) (a+1) r (by omega) (cochainRead X r β) z.val)=0
  rwa [CochainComplex.prev_nat_succ]

theorem actual_cap_boundary (X:TopCat) (k r:ℕ) (β:cocycles X r)
    (w:(singularChainsOf X).X (k+r+1)) :
    capGen X (k+r) k r le_rfl (cochainRead X r β)
      ((singularChainsOf X).d (k+r+1) (k+r) w) =
    (singularChainsOf X).d (k+1) k
      (capGen X (k+r+1) (k+1) r (by omega) (cochainRead X r β) w) := by
  have H:=capGen_diff X k r (cochainRead X r β) w
  rw [delta_closed_zero,capGen_zero_cochain,smul_zero,sub_eq_zero] at H
  exact H

/-- The actual cap map on positive-degree cycles. -/
def capPositiveCycle (X:TopCat) (a r:ℕ) (β:cocycles X r) :
    cycles X (a+r+1) →ₗ[ℚ] cycles X (a+1) where
  toFun z:=⟨capGen X (a+r+1) (a+1) r (by omega) (cochainRead X r β) z.val,
    actual_cap_cycle_pos X a r β z⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    exact map_smul _ _ _

#print axioms actual_cap_cycle_pos
#print axioms actual_cap_boundary
#print axioms capPositiveCycle
end GSTNativeActualCapCycleMap
