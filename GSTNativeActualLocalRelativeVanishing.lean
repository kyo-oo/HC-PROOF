import GSTNativeActualChartBankBridge

/-! Relative chain exactness below the actual normal dimension, using
one native subdivision exponent, true safe banks, a single tiny normal
shift, and the signed rational chart prism. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedRationalPrism GSTNativeSafeRelativePrismFill
open GSTNativeActualChartBankBridge GSTNativeFiniteLocalRelativeFill GSTNativeCommonSubdivisionBank
open GSTNativeIteratedSubdivisionNaturality
open SphereOddDegree SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
namespace GSTNativeActualLocalRelativeVanishing
variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}

theorem open_complement {V:Set (T×(Fin m→ℝ))} (hV:IsOpen V) : IsOpen (complement V) :=
  hV.inter (isOpen_ne_fun continuous_snd continuous_const)

theorem actual_relative_fill (V:Set (T×(Fin m→ℝ))) (hV:IsOpen V) (n:ℕ) (hn:n+1 < m)
    (c:SC V (n+1)) (η:SC (complement V) n)
    (hc:(BC V n).hom c=(IC (show complement V⊆V from fun _ h=>h.1) n).hom η) :
    ∃ b:SC V (n+2),∃ l:SC (complement V) (n+1),
      c=(BC V (n+1)).hom b+(IC (show complement V⊆V from fun _ h=>h.1) (n+1)).hom l := by
  let W := complement V
  have hWV : W⊆V := fun _ h=>h.1
  obtain ⟨N,hcS,hηS⟩ := common_small (GSTNativeSafeBallCoverBridge.safeCover hV)
    (GSTNativeSafeBallCoverBridge.safeCover (open_complement hV)) (n+1) n c η
  let cS := barycentricSubdivisionIterLinearMap ℚ (TopCat.of ↥V) N (n+1) c
  let ηS := barycentricSubdivisionIterLinearMap ℚ (TopCat.of ↥W) N n η
  have hbdS : (BC V n).hom cS=(IC hWV n).hom ηS := by
    change (singularBoundary ℚ (TopCat.of ↥V) n).hom (barycentricSubdivisionIterLinearMap ℚ (TopCat.of ↥V) N (n+1) c)=_
    rw [barycentricSubdivisionIterLinearMap_commutes_boundary,hc]
    exact (sdIter_nat ℚ (incl hWV) N n η).symm
  obtain ⟨B,hB,hcb⟩ := small_actual_finite_bank hV (n+1) cS hcS
  obtain ⟨D,hD,hηb⟩ := small_actual_finite_bank (open_complement hV) n ηS hηS
  have hbd : (TD V n).hom (toContained V (n+1) cS) =
      (TI hWV n).hom (toContained W n ηS) := by
    rw [←toContained_boundary,hbdS,toContained_inclusion]
  obtain ⟨b,l,hfill⟩ := finite_local_fill V n hn B D hB hD (toContained V (n+1) cS)
    (toContained W n ηS) hcb hηb hbd
  obtain ⟨b',hb'⟩ := toContained_surj V (n+2) b
  obtain ⟨l',hl'⟩ := toContained_surj W (n+1) l
  have hfill' : cS=(BC V (n+1)).hom b'+(IC hWV (n+1)).hom l' := by
    apply toContained_inj V (n+1)
    rw [map_add,toContained_boundary,toContained_inclusion,hb',hl']
    exact hfill
  let Hc := barycentricSubdivisionIterHomotopyLinearMap ℚ (TopCat.of ↥V) N (n+1) c
  let Hη := barycentricSubdivisionIterHomotopyLinearMap ℚ (TopCat.of ↥W) N n η
  have hh := barycentricSubdivisionIter_boundary_formula ℚ (TopCat.of ↥V) N (n+1) c
  change c-cS=(BC V (n+1)).hom Hc+
    barycentricSubdivisionIterHomotopyLinearMap ℚ (TopCat.of ↥V) N n ((BC V n).hom c) at hh
  rw [hc,←HIter_nat ℚ (incl hWV) N n] at hh
  refine ⟨Hc+b',Hη+l',?_⟩
  change c=(BC V (n+1)).hom (Hc+b')+(IC hWV (n+1)).hom (Hη+l')
  rw [map_add,map_add]
  rw [hfill'] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (by abel)

#print axioms actual_relative_fill
end GSTNativeActualLocalRelativeVanishing
