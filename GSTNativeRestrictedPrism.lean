import GSTNativeSafeSimplicialSubcomplex
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-! Genuine chart-restricted simplicial prism, including its endpoint
and the naturality square for any smaller open domain (in particular
the actual complement). -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativePLInterpolation GSTNativePLSimplicialCylinder
open GSTNativeSafeSimplicialSubcomplex
open scoped BigOperators
noncomputable section
namespace GSTNativeRestrictedPrism
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open GSTNativeSimplicialPrism

theorem sect_natural {S T:SSet.{0}} (f:S⟶T) (j:Fin 2) :
    sect S j ≫ Limits.prod.map f (𝟙 (Δ[1] : SSet.{0}))=f ≫ sect T j := by
  apply Limits.prod.hom_ext
  · simp [sect,Limits.prod.lift_fst]
  · simp [sect,vtx]

def start (V:Set E) (shift:E) : (safe V shift).toFunctor ⟶ (contained V).toFunctor :=
  Subfunctor.homOfLe (safe_le_contained V shift)

def finish (V:Set E) (shift:E) : (safe V shift).toFunctor ⟶ (contained V).toFunctor :=
  sect (safe V shift).toFunctor 1 ≫ restricted V shift

theorem restricted_start (V:Set E) (shift:E) :
    sect (safe V shift).toFunctor 0 ≫ restricted V shift=start V shift := by
  apply (cancel_mono (contained V).ι).mp
  rw [Category.assoc,restricted_ambient]
  unfold raw start
  rw [Subfunctor.homOfLe_ι,←Category.assoc,sect_natural,Category.assoc,
    GSTNativeTranslatedCylinder.K_zero,Category.comp_id]

def chartPrism (V:Set E) (shift:E) : SimplicialObject.Homotopy (start V shift) (finish V shift) :=
  prismHomotopy (restricted V shift) (restricted_start V shift) rfl

theorem restricted_natural {V W:Set E} (h:V⊆W) (shift:E) :
    Limits.prod.map (Subfunctor.homOfLe (safe_mono h shift)) (𝟙 (Δ[1] : SSet.{0})) ≫ restricted W shift =
    restricted V shift ≫ Subfunctor.homOfLe (contained_mono h) := by
  apply (cancel_mono (contained W).ι).mp
  rw [Category.assoc,Category.assoc,restricted_ambient,Subfunctor.homOfLe_ι,restricted_ambient]
  unfold raw
  rw [←Category.assoc,←Limits.prod.map_comp_id,Subfunctor.homOfLe_ι]

#print axioms restricted_start
#print axioms chartPrism
#print axioms restricted_natural
end GSTNativeRestrictedPrism
