import GSTNativeChartRelativeTransfer
import GSTNativeActualLocalZeroVanishing
import Mathlib.Topology.OpenPartialHomeomorph.Basic
open CategoryTheory AlgebraicTopology
open GSTNativeActualChartBankBridge GSTNativeFiniteLocalRelativeFill
noncomputable section
namespace GSTNativeChartRelativeTransfer
variable {Z:Type} [TopologicalSpace Z]
variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}
abbrev E := T×(Fin m→ℝ)

def chartIncl {s t:Set Z} (h:t⊆s): TopCat.of ↥t ⟶ TopCat.of ↥s :=
  TopCat.ofHom ⟨fun x=>⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

def flattenComplement {s r:Set Z} {V:Set (E (T:=T) (m:=m))}
    (e:s ≃ₜ V) (he:∀ x:s,x.val∉r ↔ (e x).val.2≠0) :
    ↥(s\r) ≃ₜ ↥(complement V) where
  toFun x := ⟨(e ⟨x.val,x.property.1⟩).val,(e ⟨x.val,x.property.1⟩).property,
    (he ⟨x.val,x.property.1⟩).mp x.property.2⟩
  invFun y := ⟨(e.symm ⟨y.val,y.property.1⟩).val,(e.symm ⟨y.val,y.property.1⟩).property,
    (he (e.symm ⟨y.val,y.property.1⟩)).mpr (by simpa using y.property.2)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
  continuous_toFun := by
    exact (continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := by
    exact (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem flatten_square {s r:Set Z} {V:Set (E (T:=T) (m:=m))}
    (e:s ≃ₜ V) (he:∀ x:s,x.val∉r ↔ (e x).val.2≠0) :
    chartIncl (show s\r⊆s from Set.sdiff_subset) ≫ (TopCat.isoOfHomeo e).hom =
      (TopCat.isoOfHomeo (flattenComplement e he)).hom ≫ incl (show complement V⊆V from fun _ h=>h.1) := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem chart_relative_fill {s r:Set Z} {V:Set (E (T:=T) (m:=m))}
    (e:s ≃ₜ V) (he:∀ x:s,x.val∉r ↔ (e x).val.2≠0)
    (hV:IsOpen V) (n:ℕ) (hn:n+1 < m)
    (c:C (TopCat.of ↥s) (n+1)) (η:C (TopCat.of ↥(s\r)) n)
    (hc:d (TopCat.of ↥s) n c=F (chartIncl (show s\r⊆s from Set.sdiff_subset)) n η) :
    ∃ b:C (TopCat.of ↥s) (n+2),∃ l:C (TopCat.of ↥(s\r)) (n+1),
      c=d (TopCat.of ↥s) (n+1) b+F (chartIncl (show s\r⊆s from Set.sdiff_subset)) (n+1) l := by
  exact transfer_fill (TopCat.isoOfHomeo e) (TopCat.isoOfHomeo (flattenComplement e he))
    _ _ (flatten_square e he) n
    (GSTNativeActualLocalRelativeVanishing.actual_relative_fill V hV n hn) c η hc

theorem chart_zero_fill {s r:Set Z} {V:Set (E (T:=T) (m:=m))}
    (e:s ≃ₜ V) (he:∀ x:s,x.val∉r ↔ (e x).val.2≠0)
    (hV:IsOpen V) (hm:0 < m) (c:C (TopCat.of ↥s) 0) :
    ∃ b:C (TopCat.of ↥s) 1,∃ l:C (TopCat.of ↥(s\r)) 0,
      c=d (TopCat.of ↥s) 0 b+F (chartIncl (show s\r⊆s from Set.sdiff_subset)) 0 l := by
  exact transfer_zero (TopCat.isoOfHomeo e) (TopCat.isoOfHomeo (flattenComplement e he))
    _ _ (flatten_square e he) (GSTNativeActualLocalZeroVanishing.actual_zero_fill V hV hm) c

#print axioms chart_relative_fill
#print axioms chart_zero_fill
end GSTNativeChartRelativeTransfer
namespace GSTNativeChartRelativeTransfer
variable {Z:Type} [TopologicalSpace Z]
variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}
theorem normal_subchart (e:OpenPartialHomeomorph Z (T×(Fin m→ℝ)))
    (r s:Set Z) (hs:IsOpen s) (hsub:s⊆e.source)
    (he:∀ x∈e.source,x∉r ↔ (e x).2≠0) :
    ∃ (V:Set (T×(Fin m→ℝ))) (g:s≃ₜ V),
       IsOpen V ∧ ∀ x:s,x.val∉r ↔ (g x).val.2≠0 := by
  refine ⟨e '' s,e.homeomorphOfImageSubsetSource hsub rfl,e.isOpen_image_of_subset_source hs hsub,?_⟩
  intro x
  exact he x.val (hsub x.property)

#print axioms normal_subchart
end GSTNativeChartRelativeTransfer
