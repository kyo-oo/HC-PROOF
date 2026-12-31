import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeFiniteAtomSector

/-- Select genuinely existing atom addresses, not target Hodge vectors,
whose reads span the entire pre-existing algebraic sector. -/
theorem finite_atom_bank {I M:Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (z:I→M) :
    ∃ x:Fin (Module.finrank ℚ (Submodule.span ℚ (Set.range z)))→I,
      Function.Injective x ∧ Submodule.span ℚ (Set.range (z ∘ x))=Submodule.span ℚ (Set.range z) := by
  classical
  obtain ⟨f,hmem,hspan,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range z)
  choose x hx using hmem
  have e:z∘x=f := funext hx
  refine ⟨x,?_,?_⟩
  · intro i j h
    apply hind.injective
    rw [←hx i,←hx j,h]
  · rw [e]
    exact hspan

/-- An atomwise genuine class comparison suffices for all cycle reads
once the owner reconstruction gives the true span. -/
theorem atomwise_class_agreement {I A M:Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup M] [Module ℚ M]
    (b:I→A) (hspan:Submodule.span ℚ (Set.range b)=⊤)
    (cl canonical:A→ₗ[ℚ] M) (h:∀i,cl (b i)=canonical (b i)) :
    cl=canonical := by
  ext x
  have hm:x∈Submodule.span ℚ (Set.range b) := by rw [hspan]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ hx hy => simp [map_add,hx,hy]
  | smul a x _ hx => simp [map_smul,hx]

#print axioms finite_atom_bank
#print axioms atomwise_class_agreement
end GSTNativeFiniteAtomSector
