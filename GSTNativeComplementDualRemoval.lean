import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic
noncomputable section
namespace GSTNativeComplementDualRemoval

/-- Exact rational complement removal: every supported functional kills
the actual chain iff it is the sum of a genuine complement chain and
genuine boundary. Does not assert that supported reads are algebraic. -/
theorem blind_iff_remove {U B C:Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] (j:U→ₗ[ℚ] C) (b:B→ₗ[ℚ] C) (z:C) :
    (∀ φ:C→ₗ[ℚ] ℚ, (∀u,φ (j u)=0)→(∀v,φ (b v)=0)→φ z=0) ↔ ∃u v,z=j u+b v := by
  classical
  constructor
  · intro h
    let K := LinearMap.range j ⊔ LinearMap.range b
    have hz:z∈K := by
      by_contra hn
      have hnq:K.mkQ z≠0 := fun hq=>hn ((Submodule.Quotient.mk_eq_zero K).mp hq)
      obtain ⟨f,hf⟩:=Module.Projective.exists_dual_ne_zero ℚ hnq
      let φ:=f.comp K.mkQ
      apply hf
      exact h φ (fun u=>by change f (K.mkQ (j u))=0; rw [show K.mkQ (j u)=0 from (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_sup_left (LinearMap.mem_range_self j u)),map_zero])
        (fun v=>by change f (K.mkQ (b v))=0; rw [show K.mkQ (b v)=0 from (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.mem_sup_right (LinearMap.mem_range_self b v)),map_zero])
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,he⟩:=Submodule.mem_sup.mp hz
    exact ⟨u,v,he.symm⟩
  · rintro ⟨u,v,rfl⟩ φ hu hv
    rw [map_add,hu,hv,add_zero]

#print axioms blind_iff_remove
end GSTNativeComplementDualRemoval
