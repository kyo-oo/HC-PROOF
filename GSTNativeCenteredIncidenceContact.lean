import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic
noncomputable section
namespace GSTNativeCenteredIncidenceContact
variable {R I : Type*} [CommRing R]
def base (t:R) (v:I→R) : Ideal R := Ideal.span ({t} ∪ Set.range v)
/-- Exact contact ideal for a centered genuine incidence graph x_i=t u_i,
not just agreement of support or tangent rows. -/
theorem centered_graph_contact (t a : R) (v b z : I→R) :
  base t v ⊔ Ideal.span (Set.range (fun i => z i-(a*v i+b i*t+t*v i))) = base t v ⊔ Ideal.span (Set.range z) := by
  let J := base t v
  have ht : t∈J := Ideal.subset_span (Or.inl (Set.mem_singleton t))
  have hv (i:I) : v i∈J := Ideal.subset_span (Or.inr ⟨i,rfl⟩)
  have hw (i:I) : a*v i+b i*t+t*v i∈J :=
    J.add_mem (J.add_mem (J.mul_mem_left a (hv i)) (J.mul_mem_left (b i) ht)) (J.mul_mem_left t (hv i))
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (J ⊔ Ideal.span (Set.range z)).sub_mem (Ideal.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩)) (Ideal.mem_sup_left (hw i))
  · apply sup_le le_sup_left
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let L := J ⊔ Ideal.span (Set.range (fun i=> z i-(a*v i+b i*t+t*v i)))
    have h : z i-(a*v i+b i*t+t*v i)∈L := Ideal.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩)
    have hh := L.add_mem h (Ideal.mem_sup_left (hw i))
    change z i ∈ L
    simpa only [sub_add_cancel] using hh
#print axioms centered_graph_contact
end GSTNativeCenteredIncidenceContact
