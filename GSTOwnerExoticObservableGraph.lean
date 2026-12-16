import GSTOwnerExoticObservableSeam
import GSTOwnerExoticGraphWave

/-! # Observable local seams on the original GST seven-axis graph

The two boundary errors are accumulated together, then only their
actually unrepairable readback is tested. The repair and terminal
repair are reached native waves, not new cycle generators. -/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticObservableGraph
open GSTPersistentDFold GSTPersistentDFoldGraph
open GSTGraphV2NonEuclidean GSTOwnerExoticObservableSeam
open GSTOwnerExoticMixedReceipt GSTOwnerExoticPairCollision GSTOwnerDefectAmplification

variable {J D A A0 X Y K L : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup A0] [Module ℚ A0]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup K] [Module ℚ K] [AddCommGroup L] [Module ℚ L]
  {cl : A →ₗ[ℚ] Y}

/-- The exact joined interface of a finite D-fold jet. Its actual
rank can be much smaller than either ambient boundary width. -/
def seamProfile {I : Type*} [Fintype I] [DecidableEq I]
    (e : I → X →ₗ[ℚ] Y) (x : X)
    (E : Y →ₗ[ℚ] Y) (n : ℕ) (C : Y →ₗ[ℚ] K) (C' : Y →ₗ[ℚ] L) :
    (I → ℚ) →ₗ[ℚ] K × L :=
  (C.comp ((jetReturn E n).comp (targetWave e x))).prod
    (C'.comp (targetWave e x))

/-- Each finite packet has an explicit native part plus this joined
interface. The two terminal and initial boundaries need not be zero. -/
theorem packet_equation {I : Type*} [Fintype I] [DecidableEq I]
    (F G : Y →ₗ[ℚ] A) (e : I → X →ₗ[ℚ] Y) (x : X)
    (E : Y →ₗ[ℚ] Y) (n : ℕ)
    (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (B' : L →ₗ[ℚ] Y) (C' : Y →ₗ[ℚ] L)
    (hg : ∀ y, y - E y = cl (F y) + B (C y))
    (ht : ∀ y, (E ^ n) y = cl (G y) + B' (C' y))
    (c : I → ℚ) :
    targetWave e x c = cl (F (jetReturn E n (targetWave e x c)) +
      G (targetWave e x c)) + (B.coprod B') (seamProfile e x E n C C' c) := by
  have h := jetReturn_exact E n (targetWave e x c)
  rw [hg,ht] at h
  change targetWave e x c = cl (F (jetReturn E n (targetWave e x c)) +
    G (targetWave e x c)) +
      (B (C (jetReturn E n (targetWave e x c))) + B' (C' (targetWave e x c)))
  rw [map_add]
  calc
    _ = (targetWave e x c - (cl (G (targetWave e x c)) + B' (C' (targetWave e x c)))) +
      (cl (G (targetWave e x c)) + B' (C' (targetWave e x c))) := by abel
    _ = _ := by rw [← h]; abel

/-- The actual N-hole navigation flow, with its genuine read-specific
seam correction. A joint-rank increase rather than a global width
bound produces a native source on the original chart. -/
theorem native_birth_of_observable_graph_jet
    (P : Program J D A Y cl) (chart : SevenAxes → D)
    (rad levels start scale depth tailDepth jetDepth : ℕ)
    (shape : GSTNCohomology.NShape) (κ : Fin shape.holes → ℚ)
    (packet tailPacket : Y →ₗ[ℚ] Sigma J) (cl0 : A0 →ₗ[ℚ] X)
    (e : Fin shape.holes → X →ₗ[ℚ] Y)
    (r : Fin shape.holes → Y →ₗ[ℚ] X)
    (R : Fin shape.holes → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a))
    (hnav : ∀ j i x, r j (e i x) = (if i=j then κ j else 0) • x)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (B' : L →ₗ[ℚ] Y) (C' : Y →ₗ[ℚ] L)
    (hg : ∀ y, y - E y =
        cl ((P.response (GraphWave.schedule chart rad levels start scale) depth).2
          (packet y)) + B (C y))
    (ht : ∀ y, (E ^ jetDepth) y =
        cl ((P.response (GraphWave.schedule chart rad levels start scale) tailDepth).2
          (tailPacket y)) + B' (C' y))
    (x : X) (j : Fin shape.holes) (W : Submodule ℚ (K × L))
    (hrepair : ∀ k ∈ W, ∃ z : A0, cl0 z = r j ((B.coprod B') k))
    (row : GSTNCohomologyV3.HoleCoordinates shape →ₗ[ℚ] ℚ)
    (hrow : ∀ c, row c = κ j * c j)
    (hrank : Module.finrank ℚ (LinearMap.range
        (W.mkQ.comp (seamProfile e x E jetDepth C C'))) <
      Module.finrank ℚ (LinearMap.range
        ((W.mkQ.comp (seamProfile e x E jetDepth C C')).prod row))) :
    ∃ (c : GSTNCohomologyV3.HoleCoordinates shape) (z : A0),
      κ j * c j ≠ 0 ∧ seamProfile e x E jetDepth C C' c ∈ W ∧
      let y := targetWave e x c
      let w := jetReturn E jetDepth y
      (GraphWave.graph P chart).Reachable
        (GraphWave.node P chart rad levels start scale (packet w,0,0) 0)
        (GraphWave.node P chart rad levels start scale (packet w,0,0) depth) ∧
      (GraphWave.graph P chart).Reachable
        (GraphWave.node P chart rad levels start scale (tailPacket y,0,0) 0)
        (GraphWave.node P chart rad levels start scale (tailPacket y,0,0) tailDepth) ∧
      cl0 ((κ j * c j)⁻¹ • (R j
        ((GraphWave.node P chart rad levels start scale (packet w,0,0) depth).2.2.2 +
         (GraphWave.node P chart rad levels start scale (tailPacket y,0,0) tailDepth).2.2.2) + z)) = x := by
  let schedule := GraphWave.schedule chart rad levels start scale
  let F := (P.response schedule depth).2.comp packet
  let G := (P.response schedule tailDepth).2.comp tailPacket
  let M := GSTOwnerExoticNavigation.gateMatrix shape κ
  have hrow' : ∀ c, row c = receipt M c j := by
    intro c
    rw [hrow,GSTOwnerExoticNavigation.gate_receipt_apply]
  obtain ⟨c,z,hw,hne,hz,hx⟩ := native_birth_of_observable_joint_rank
    cl cl0 M e r R hnat hnav x j
    (fun c => F (jetReturn E jetDepth (targetWave e x c)) + G (targetWave e x c))
    (B.coprod B') (seamProfile e x E jetDepth C C') W
    (packet_equation F G e x E jetDepth B C B' C' hg ht)
    hrepair row hrow' hrank
  rw [GSTOwnerExoticNavigation.gate_receipt_apply] at hne hx
  let y := targetWave e x c
  let w := jetReturn E jetDepth y
  refine ⟨c,z,hne,hw,
    GraphWave.reachable_node P chart rad levels start scale (packet w,0,0) depth,
    GraphWave.reachable_node P chart rad levels start scale (tailPacket y,0,0) tailDepth,?_⟩
  change cl0 ((κ j * c j)⁻¹ • (R j
    ((P.nativeRun schedule (packet w,0,0) depth).2.2 +
     (P.nativeRun schedule (tailPacket y,0,0) tailDepth).2.2) + z)) = x
  rw [P.response_eval,P.response_eval]
  exact hx

#print axioms packet_equation
#print axioms native_birth_of_observable_graph_jet
end GSTOwnerExoticObservableGraph
