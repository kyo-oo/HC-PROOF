import GSTNativeComplexSphereOrientation
import HamSandwich.SphereOddDegree.AlgebraicTopology.SingularHomologyQ
noncomputable section
namespace GSTNativeComplexSphereHomology
open CategoryTheory SphereOddDegree GSTNativeComplexSphereOrientation

/-- Genuine complex normal linear chart changes act as the identity
on rational singular homology of the actual normalized sphere. -/
theorem normalized_linear_homology_identity {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.det ≠ 0) (n : ℕ) :
    (singularHomologyQ n).map (TopCat.ofHom (normalizedLinear A hA)) =
      𝟙 ((singularHomologyQ n).obj (TopCat.of (Sphere I))) := by
  have h := singularHomologyQ_map_eq_of_homotopic_continuousMap
    (X:=TopCat.of (Sphere I)) (Y:=TopCat.of (Sphere I))
    (f:=ContinuousMap.id (Sphere I)) (g:=normalizedLinear A hA)
    (normalizedLinear_homotopic A hA) n
  rw [← h]
  exact (singularHomologyQ n).map_id _

#print axioms normalized_linear_homology_identity
end GSTNativeComplexSphereHomology
