import GSTNativeActualAffinePorts
import GSTNativeActualCapBoundaryBasis

/-! Actual affine cone on a vertex-array simplex; exact boundary formula
and literal convex-carrier preservation. This is the genuine native
block-replacement operator at the affine simplex level. -/
noncomputable section
namespace GSTNativeActualAffineCone
open CategoryTheory AlgebraicTopology GSTNativeActualAffinePorts
open GSTNativeActualCapDifferential GSTNativeActualCapBoundaryBasis
open GSTNativeActualComplementIntersection GSTNativeFiniteChainCalibration
open GSTNativeSingularDetectorChain
open scoped BigOperators
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem affine_face (n:ℕ) (v:Fin (n+2)→E) (i:Fin (n+2)) :
    actualFace (TopCat.of E) n i (affineSimplex (n+1) v) =
      affineSimplex n (fun j=>v (i.succAbove j)) := by
  exact affine_port_restrict n (n+1) (SimplexCategory.δ i) v

def coneVertices (n:ℕ) (a:E) (v:Fin (n+1)→E) : Fin (n+2)→E := Fin.cons a v

theorem cone_face_zero (n:ℕ) (a:E) (v:Fin (n+1)→E) :
    actualFace (TopCat.of E) n 0 (affineSimplex (n+1) (coneVertices n a v)) =
      affineSimplex n v := by
  rw [affine_face]
  congr 1

theorem cone_face_succ (n:ℕ) (a:E) (v:Fin (n+2)→E) (i:Fin (n+2)) :
    actualFace (TopCat.of E) (n+1) i.succ
      (affineSimplex (n+2) (coneVertices (n+1) a v)) =
      affineSimplex (n+1) (coneVertices n a (fun j=>v (i.succAbove j))) := by
  rw [affine_face]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k=>?_) j
  · simp [coneVertices,Fin.succ_succAbove_zero]
  · simp [coneVertices,Fin.succ_succAbove_succ]

theorem cone_actual_boundary (n:ℕ) (a:E) (v:Fin (n+2)→E) :
    (singularChainsOf (TopCat.of E)).d (n+2) (n+1)
      (simplexChain (TopCat.of E) (n+2)
        (affineSimplex (n+2) (coneVertices (n+1) a v))) =
    simplexChain (TopCat.of E) (n+1) (affineSimplex (n+1) v) -
      ∑ i:Fin (n+2), (-1:ℚ)^i.val • simplexChain (TopCat.of E) (n+1)
        (affineSimplex (n+1) (coneVertices n a (fun j=>v (i.succAbove j)))) := by
  rw [actual_boundary_basis,Fin.sum_univ_succ]
  simp only [cone_face_zero,Fin.val_zero,pow_zero,one_smul,cone_face_succ,
    Fin.val_succ,pow_succ,mul_neg,mul_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem cone_preserves_actual_convex_support (n:ℕ) (a:E) (v:Fin (n+1)→E)
    (S:Set E) (hS:Convex ℝ S) (ha:a∈S) (hv:∀ i,v i∈S) :
    affineSimplex (n+1) (coneVertices n a v) ∈ inCarrier (TopCat.of E) (n+1) S := by
  apply affineSimplex_support _ _ _ hS
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · exact ha
  · exact hv i

#print axioms cone_actual_boundary
#print axioms cone_preserves_actual_convex_support
end GSTNativeActualAffineCone
