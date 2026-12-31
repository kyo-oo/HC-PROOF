import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic
open scoped BigOperators
noncomputable section
namespace GSTNativeSupportedQuotientCoordinates
variable {S:Type*} (U V:Set S)

def projection : Finsupp.supported ℚ ℚ U →ₗ[ℚ] (↥(U\V) →₀ ℚ) :=
  (Finsupp.lsubtypeDomain (U\V)).comp (Finsupp.supported ℚ ℚ U).subtype

theorem projection_ker :
    LinearMap.ker (projection U V) =
      (Finsupp.supported ℚ ℚ V).comap (Finsupp.supported ℚ ℚ U).subtype := by
  ext p
  constructor
  · intro hp
    change (p:S→₀ℚ)∈Finsupp.supported ℚ ℚ V
    rw [Finsupp.mem_supported']
    intro x hx
    by_cases hu:x∈U
    · have h := congrArg (fun f : ↥(U\V) →₀ ℚ => f ⟨x,hu,hx⟩) (LinearMap.mem_ker.mp hp)
      exact h
    · exact (Finsupp.mem_supported' ℚ (p:S→₀ℚ)).mp p.property x hu
  · intro hp
    apply LinearMap.mem_ker.mpr
    ext x
    exact (Finsupp.mem_supported' ℚ (p:S→₀ℚ)).mp hp x.val x.property.2

theorem projection_surj : Function.Surjective (projection U V) := by
  classical
  intro q
  let p : S→₀ℚ := q.extendDomain
  have hp:p∈Finsupp.supported ℚ ℚ U := by
    rw [Finsupp.mem_supported']
    intro x hx
    simp [p,Finsupp.extendDomain_apply, show x∉U\V by aesop]
  refine ⟨⟨p,hp⟩,?_⟩
  ext x
  simp [projection,p,Finsupp.lsubtypeDomain_apply,Finsupp.subtypeDomain_apply,Finsupp.extendDomain_apply]

def quotientEquiv :
    (Finsupp.supported ℚ ℚ U ⧸
        (Finsupp.supported ℚ ℚ V).comap (Finsupp.supported ℚ ℚ U).subtype) ≃ₗ[ℚ] (↥(U\V) →₀ ℚ) :=
  Submodule.quotEquivOfEq _ _ (projection_ker U V).symm ≪≫ₗ
    (projection U V).quotKerEquivOfSurjective (projection_surj U V)

#print axioms projection_ker
#print axioms projection_surj
#print axioms quotientEquiv
end GSTNativeSupportedQuotientCoordinates
