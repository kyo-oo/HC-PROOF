import GSTNativePrimitiveNavigation
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped BigOperators
noncomputable section
namespace GSTNativePrimitiveEmbeddingRank
open Polynomial
variable {F A E:Type*} [Field F] [CommRing A] [Algebra F A] [FiniteDimensional F A]
  [Field E] [Algebra F E] [Nontrivial A]

/-- If actual generic field-product embeddings distinguish the chosen
element at every sheet, its powers have the full actual algebra rank.
The number of embeddings is the independent finite separable algebra
receipt, not a Hodge source assumption. -/
theorem minpoly_rank_of_separated (θ:A) (s:Fin (Module.finrank F A)→A→ₐ[F]E)
    (hs:Function.Injective (fun i=>s i θ)) :
    (minpoly F θ).natDegree=Module.finrank F A := by
  let p := minpoly F θ
  have hp : p≠0 := minpoly.ne_zero (IsIntegral.of_finite F θ)
  have hroots : ∀ i,(p.map (algebraMap F E)).eval (s i θ)=0 := by
    intro i
    have hh := congrArg (s i) (minpoly.aeval F θ)
    rw [map_zero] at hh
    simpa [Polynomial.eval_map,p,Polynomial.aeval_def] using hh
  have hl : Module.finrank F A≤p.natDegree := by
    by_contra! h
    have hm : p.map (algebraMap F E)=0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hs hroots (by
        rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective F E),Fintype.card_fin]
        exact h)
    exact hp ((Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective F E)).mp hm)
  exact le_antisymm (minpoly.natDegree_le θ) hl

/-- Genuine power basis of the actual generic algebra after navigation. -/
def selectedPowerBasis (θ:A) (s:Fin (Module.finrank F A)→A→ₐ[F]E)
    (hs:Function.Injective (fun i=>s i θ)) :
    Module.Basis (Fin (minpoly F θ).natDegree) F A :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i=>θ^(i:ℕ)) (linearIndependent_pow θ)
    (by rw [Fintype.card_fin,minpoly_rank_of_separated θ s hs])

#print axioms selectedPowerBasis
#print axioms minpoly_rank_of_separated
end GSTNativePrimitiveEmbeddingRank
