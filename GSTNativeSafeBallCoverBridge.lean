import HamSandwich.SphereOddDegree.AlgebraicTopology.SmallSimplices
import GSTNativeSafeBallCover
noncomputable section
namespace GSTNativeSafeBallCoverBridge
open CategoryTheory AlgebraicTopology SphereOddDegree GSTNativeSafeBallCover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def safeCover {U : Set E} (hU : IsOpen U) : OpenCoverData (TopCat.of ↥U) where
  sets := {S | ∃ x : ↥U, ∃ r : ℝ, 0 < r ∧ Metric.ball (x:E) (2*r) ⊆ U ∧ S = Subtype.val ⁻¹' Metric.ball (x:E) r}
  isOpen_mem := by
    rintro S ⟨x,r,hr,hball,rfl⟩
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  covers := by
    intro x
    obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp hU x x.property
    refine ⟨Subtype.val ⁻¹' Metric.ball (x:E) (ρ/2),⟨x,ρ/2,by positivity,?_,rfl⟩,?_⟩
    · convert hsub using 1 <;> ring
    · exact Metric.mem_ball_self (by positivity)


end GSTNativeSafeBallCoverBridge
