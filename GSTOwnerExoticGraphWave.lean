import GSTOwnerExoticPersistentWave
import GSTPersistentDFoldGraphCore
import GSTOwnerExoticNavigation

/-! # The exotic source birth on the owner's actual seven-axis graph -/
noncomputable section
namespace GSTOwnerExoticGraphWave
open GSTPersistentDFold GSTPersistentDFoldGraph
open GSTGraphV2NonEuclidean GSTGraphV2GeneralSpaceRealization GSTGraphV2OmniversalCore

variable {J D A A0 X Y K : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup A0] [Module ℚ A0]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup K] [Module ℚ K]
  [FiniteDimensional ℚ Y] [FiniteDimensional ℚ K]
  {cl : A →ₗ[ℚ] Y}

/-- A genuine native source is read from a reachable node of the original
seven-axis GST graph. Independent N-hole addresses collide at a narrower
boundary interface, without consuming the permanent reserve. -/
theorem source_birth_at_reachable_exotic_node
    (P : Program J D A Y cl) (chart : SevenAxes → D)
    (rad levels start scale n : ℕ)
    (shape : GSTNCohomology.NShape)
    (packet : Y →ₗ[ℚ] Sigma J) (cl0 : A0 →ₗ[ℚ] X)
    (e : Fin shape.holes → X →ₗ[ℚ] Y)
    (r : Fin shape.holes → Y →ₗ[ℚ] X)
    (R : Fin shape.holes → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hglue : ∀ y, y - E y =
        cl ((P.response (GraphWave.schedule chart rad levels start scale) n).2 (packet y)) +
          B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hwidth : Module.finrank ℚ K < shape.holes) (x : X) :
    ∃ (c : GSTNCohomologyV3.HoleCoordinates shape) (i : Fin shape.holes) (z : Y),
      c i ≠ 0 ∧ C z = 0 ∧
      (GraphWave.graph P chart).Reachable
        (GraphWave.node P chart rad levels start scale (packet z,0,0) 0)
        (GraphWave.node P chart rad levels start scale (packet z,0,0) n) ∧
      (GraphWave.node P chart rad levels start scale (packet z,0,0) n).2.1 = packet z ∧
      cl0 ((c i)⁻¹ • R i
        (GraphWave.node P chart rad levels start scale (packet z,0,0) n).2.2.2) = x := by
  obtain ⟨c,i,z,hi,hcz,hper,hx⟩ :=
    GSTOwnerExoticPersistentWave.native_birth_from_exotic_persistent_wave
      P (GraphWave.schedule chart rad levels start scale) n shape packet
      cl0 e r R hnat hδ E B C hglue hreturn hwidth x
  exact ⟨c,i,z,hi,hcz,GraphWave.reachable_node P chart rad levels start scale
    (packet z,0,0) n,hper,hx⟩

/-- Unified owner wave: the native repair and the terminal jet repair
are actual reached nodes of one original seven-axis schedule, with
possibly different permanent packets and observation depths. The
navigation gate may extinguish any number of N-holes; only active
cardinal rank must exceed the finite gluing boundary. No global inverse
of the geometric error is required. -/
theorem native_birth_of_navigation_exotic_graph_jet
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
    (hglue : ∀ y, y - E y =
        cl ((P.response (GraphWave.schedule chart rad levels start scale) depth).2 (packet y)) +
          B (C y))
    (htail : ∀ y, cl ((P.response (GraphWave.schedule chart rad levels start scale) tailDepth).2
      (tailPacket y)) = (E ^ jetDepth) y)
    (hwidth : Module.finrank ℚ K < Fintype.card (GSTOwnerExoticNavigation.Active shape κ))
    (x : X) :
    ∃ (c : GSTNCohomologyV3.HoleCoordinates shape) (j : Fin shape.holes) (z : Y),
      κ j * c j ≠ 0 ∧ C z = 0 ∧
      z = ∑ l ∈ Finset.range jetDepth, (E ^ l) (GSTOwnerDefectAmplification.targetWave e x c) ∧
      (GraphWave.graph P chart).Reachable
        (GraphWave.node P chart rad levels start scale (packet z,0,0) 0)
        (GraphWave.node P chart rad levels start scale (packet z,0,0) depth) ∧
      (GraphWave.graph P chart).Reachable
        (GraphWave.node P chart rad levels start scale
          (tailPacket (GSTOwnerDefectAmplification.targetWave e x c),0,0) 0)
        (GraphWave.node P chart rad levels start scale
          (tailPacket (GSTOwnerDefectAmplification.targetWave e x c),0,0) tailDepth) ∧
      cl0 ((κ j * c j)⁻¹ • R j
        ((GraphWave.node P chart rad levels start scale (packet z,0,0) depth).2.2.2 +
         (GraphWave.node P chart rad levels start scale
          (tailPacket (GSTOwnerDefectAmplification.targetWave e x c),0,0) tailDepth).2.2.2)) = x := by
  let schedule := GraphWave.schedule chart rad levels start scale
  let F := (P.response schedule depth).2.comp packet
  let G := (P.response schedule tailDepth).2.comp tailPacket
  let M := GSTOwnerExoticNavigation.gateMatrix shape κ
  have hw : Module.finrank ℚ K <
      Module.finrank ℚ (LinearMap.range (GSTOwnerExoticMixedReceipt.receipt M)) := by
    rw [GSTOwnerExoticNavigation.navigation_rank_exact]
    exact hwidth
  obtain ⟨c,j,z,hm,hcz,hz,hx⟩ :=
    GSTOwnerExoticMixedReceipt.native_source_of_mixed_eventual_jet
      cl cl0 F G M e r R hnat hnav E B C hglue jetDepth htail hw x
  have hgate : GSTOwnerExoticMixedReceipt.receipt M c j = κ j * c j :=
    GSTOwnerExoticNavigation.gate_receipt_apply shape κ c j
  rw [hgate] at hm hx
  refine ⟨c,j,z,hm,hcz,hz,
    GraphWave.reachable_node P chart rad levels start scale (packet z,0,0) depth,
    GraphWave.reachable_node P chart rad levels start scale
      (tailPacket (GSTOwnerDefectAmplification.targetWave e x c),0,0) tailDepth,?_⟩
  change cl0 ((κ j * c j)⁻¹ • R j
    ((P.nativeRun schedule (packet z,0,0) depth).2.2 +
     (P.nativeRun schedule
        (tailPacket (GSTOwnerDefectAmplification.targetWave e x c),0,0) tailDepth).2.2)) = x
  rw [P.response_eval,P.response_eval]
  exact hx

#print axioms source_birth_at_reachable_exotic_node
#print axioms native_birth_of_navigation_exotic_graph_jet
end GSTOwnerExoticGraphWave
