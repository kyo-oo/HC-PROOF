import GSTNativeActualLocalRelativeVanishing
import GSTNativeFiniteLocalZeroFill
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeRelativePrismFill GSTNativeActualChartBankBridge GSTNativeFiniteLocalRelativeFill
open GSTNativeCommonSubdivisionBank GSTNativeFiniteLocalZeroFill GSTNativeActualLocalRelativeVanishing
open SphereOddDegree SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace GSTNativeActualLocalZeroVanishing
variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}

theorem actual_zero_fill (V:Set (T×(Fin m→ℝ))) (hV:IsOpen V) (hm:0 < m) (c:SC V 0) :
    ∃ b:SC V 1,∃ l:SC (complement V) 0,
      c=(BC V 0).hom b+(IC (show complement V⊆V from fun _ h=>h.1) 0).hom l := by
  let W := complement V
  have hWV:W⊆V := fun _ h=>h.1
  obtain ⟨N,hcS⟩ := exists_iteratedSubdivision_chain_mem_smallChains
    (GSTNativeSafeBallCoverBridge.safeCover hV) ℚ 0 c
  let cS := barycentricSubdivisionIterLinearMap ℚ (TopCat.of ↥V) N 0 c
  obtain ⟨B,hB,hcb⟩ := small_actual_finite_bank hV 0 cS hcS
  obtain ⟨b,l,hfill⟩ := finite_zero_fill V hm B hB (toContained V 0 cS) hcb
  obtain ⟨b',hb'⟩ := toContained_surj V 1 b
  obtain ⟨l',hl'⟩ := toContained_surj W 0 l
  have hfill' : cS=(BC V 0).hom b'+(IC hWV 0).hom l' := by
    apply toContained_inj V 0
    rw [map_add,toContained_boundary,toContained_inclusion,hb',hl']
    exact hfill
  let Hc := barycentricSubdivisionIterHomotopyLinearMap ℚ (TopCat.of ↥V) N 0 c
  have hh := barycentricSubdivisionIter_boundary_formula ℚ (TopCat.of ↥V) N 0 c
  rw [barycentricSubdivisionIterHomotopyBoundaryTerm_zero,add_zero] at hh
  change c-cS=(BC V 0).hom Hc at hh
  refine ⟨Hc+b',l',?_⟩
  change c=(BC V 0).hom (Hc+b')+(IC hWV 0).hom l'
  rw [map_add]
  rw [hfill'] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (by abel)

#print axioms actual_zero_fill
end GSTNativeActualLocalZeroVanishing
