import GSTNativeActualLocalZeroVanishing
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeRelativePrismFill GSTNativeActualChartBankBridge GSTNativeFiniteLocalRelativeFill
open GSTNativeActualLocalRelativeVanishing GSTNativeActualLocalZeroVanishing
noncomputable section
namespace GSTNativeContainedRelativeVanishing
variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem contained_fill (V:Set (T×(Fin m→ℝ))) (hV:IsOpen V) (n:ℕ) (hn:n+1 < m)
    (c:TCh V (n+1)) (η:TCh (complement V) n)
    (hc:(TD V n).hom c=(TI (show complement V⊆V from fun _ h=>h.1) n).hom η) :
    ∃ b:TCh V (n+2),∃ l:TCh (complement V) (n+1),
      c=(TD V (n+1)).hom b+(TI (show complement V⊆V from fun _ h=>h.1) (n+1)).hom l := by
  let W:=complement V
  have hWV : W⊆V := fun _ h=>h.1
  obtain ⟨c',hc'⟩:=toContained_surj V (n+1) c
  obtain ⟨η',hη'⟩:=toContained_surj W n η
  have hbd : (BC V n).hom c'=(IC hWV n).hom η' := by
    apply toContained_inj V n
    rw [toContained_boundary,toContained_inclusion,hc',hη']
    exact hc
  obtain ⟨b,l,hb⟩:=actual_relative_fill V hV n hn c' η' hbd
  refine ⟨toContained V (n+2) b,toContained W (n+1) l,?_⟩
  have hh:=congrArg (toContained V (n+1)) hb
  rw [map_add,toContained_boundary,toContained_inclusion,hc'] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
theorem contained_zero_fill (V:Set (T×(Fin m→ℝ))) (hV:IsOpen V) (hm:0 < m) (c:TCh V 0) :
    ∃ b:TCh V 1,∃ l:TCh (complement V) 0,
      c=(TD V 0).hom b+(TI (show complement V⊆V from fun _ h=>h.1) 0).hom l := by
  let W:=complement V
  obtain ⟨c',hc'⟩:=toContained_surj V 0 c
  obtain ⟨b,l,hb⟩:=actual_zero_fill V hV hm c'
  refine ⟨toContained V 1 b,toContained W 0 l,?_⟩
  have hh:=congrArg (toContained V 0) hb
  rw [map_add,toContained_boundary,toContained_inclusion,hc'] at hh
  exact hh

#print axioms contained_fill
#print axioms contained_zero_fill
end GSTNativeContainedRelativeVanishing
