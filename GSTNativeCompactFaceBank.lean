import GSTNativeCompactCarrierHit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finsupp.Basic
open Set
open scoped BigOperators BoundedContinuousFunction
set_option maxHeartbeats 1000000
namespace GSTNativeCompactFaceBank
variable {A X I E D : Type*} [PseudoMetricSpace A] [CompactSpace A]
  [MetricSpace X] [CompactSpace X]

/-- Actual uniformly Lipschitz maps on a compact simplex domain form a
compact sup-topology family. -/
theorem compact_lipschitz_maps (L : NNReal) :
    IsCompact {f : A →ᵇ X | LipschitzWith L f} := by
  let S : Set (A →ᵇ X) := {f | LipschitzWith L f}
  apply BoundedContinuousFunction.arzela_ascoli₁ S
  · have hS:S=⋂ x:A,⋂ y:A,{f:A→ᵇ X | dist (f x) (f y)≤(L:ℝ)*dist x y} := by
      ext f
      simp only [S,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter,lipschitzWith_iff_dist_le_mul]
    rw [hS]
    exact isClosed_iInter fun x=>isClosed_iInter fun y=>isClosed_le
      ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.dist
        (BoundedContinuousFunction.lipschitz_eval_const y).continuous)
      continuous_const
  · exact (LipschitzWith.uniformEquicontinuous (fun f:S => fun x:A => f.val x) L
      (fun f => f.property)).equicontinuous

theorem compact_lipschitz_bank (L : NNReal) :
    IsCompact {b : I → A →ᵇ X | ∀ i, LipschitzWith L (b i)} :=
  isCompact_pi_infinite (fun _ => compact_lipschitz_maps (A:=A) (X:=X) L)

/-- Actual prescribed face equalities are closed under uniform limits.
The two face labels need not stay distinct. -/
theorem closed_face_bank (l r : E → I) (u v : E → D → A) :
    IsClosed {b : I → A →ᵇ X | ∀ e d, b (l e) (u e d) = b (r e) (v e d)} := by
  have he : {b : I → A →ᵇ X | ∀ e d, b (l e) (u e d)=b (r e) (v e d)} =
      ⋂ e, ⋂ d, {b : I → A →ᵇ X | b (l e) (u e d)=b (r e) (v e d)} := by
    ext b; simp
  rw [he]
  exact isClosed_iInter fun e => isClosed_iInter fun d => isClosed_eq
    ((BoundedContinuousFunction.lipschitz_eval_const (u e d)).continuous.comp (continuous_apply (l e)))
    ((BoundedContinuousFunction.lipschitz_eval_const (v e d)).continuous.comp (continuous_apply (r e)))

theorem compact_with_faces (L : NNReal) (l r : E → I) (u v : E → D → A) :
    IsCompact ({b : I → A →ᵇ X | ∀ i, LipschitzWith L (b i)} ∩
      {b : I → A →ᵇ X | ∀ e d, b (l e) (u e d)=b (r e) (v e d)}) :=
  (compact_lipschitz_bank (A:=A) (X:=X) (I:=I) L).inter_right (closed_face_bank l r u v)

section FaceTransfer
variable {J S T : Type*} [Fintype J] [Nonempty T]
noncomputable def boundaryRows (a : J → S) (w : J → ℚ) : S →₀ ℚ :=
  ∑ j, Finsupp.single (a j) (w j)

/-- An old zero boundary is still zero after old equal actual faces
remain equal. Arbitrary rational weights, with no bound or denominator
hypothesis. Here J enumerates every signed face occurrence. -/
theorem face_partition_transfer (a : J → S) (b : J → T) (w : J → ℚ)
    (h : ∀ i j, a i = a j → b i = b j)
    (hz : boundaryRows a w = 0) : boundaryRows b w = 0 := by
  have hf : b.FactorsThrough a := fun i j hij => h i j hij
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff (f:=a) b).mp hf
  have he : boundaryRows b w = Finsupp.mapDomain g (boundaryRows a w) := by
    rw [hg]
    simp [boundaryRows, Finsupp.mapDomain_finsetSum]
  rw [he,hz,Finsupp.mapDomain_zero]
end FaceTransfer
#print axioms compact_lipschitz_maps
#print axioms compact_lipschitz_bank
#print axioms closed_face_bank
#print axioms compact_with_faces
#print axioms face_partition_transfer
end GSTNativeCompactFaceBank
