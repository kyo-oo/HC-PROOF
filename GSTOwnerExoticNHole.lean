import GSTOwnerExoticGluing
import GSTCardinalIndexedNativeHodge
import waves.GSTNCohomologyV3

/-! # Exotic interface collision on the owner's independent N-holes -/
noncomputable section
namespace GSTOwnerExoticNHole
open GSTOwnerExoticGluing GSTOwnerDefectAmplification

variable {X Y K A A0 J : Type*}
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup K] [Module ℚ K] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup A0] [Module ℚ A0]
  [FiniteDimensional ℚ Y] [FiniteDimensional ℚ K]

/-- The original N-shape is the cardinal collision index, while the
original finite-packet carrier is the permanent reserve. The chosen
nonzero hole coefficient has a genuine independent N-cohomology read. -/
theorem native_source_of_Nhole_interface
    (s : GSTNCohomology.NShape)
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (letters : J → A)
    (packet : Y →ₗ[ℚ] GSTCardinalIndexedNativeHodge.FinitePacket J)
    (e : Fin s.holes → X →ₗ[ℚ] Y) (r : Fin s.holes → Y →ₗ[ℚ] X)
    (R : Fin s.holes → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hglue : ∀ y, y - E y =
        cl (Finsupp.linearCombination ℚ letters (packet y)) + B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hwidth : Module.finrank ℚ K < s.holes) (x : X) :
    ∃ (c : GSTNCohomologyV3.HoleCoordinates s) (i : Fin s.holes) (z : Y),
      (∑ j : Fin s.holes, c j * GSTNCohomologyV3.independentHoleBasis s j i) ≠ 0 ∧
      C z = 0 ∧
      cl0 ((c i)⁻¹ • R i (Finsupp.linearCombination ℚ letters (packet z))) = x := by
  have hw : Module.finrank ℚ K < Fintype.card (Fin s.holes) := by simpa using hwidth
  obtain ⟨c,i,z,hci,hcz,hx⟩ := native_cycle_of_packet_interface_collision
    cl cl0 letters packet e r R hnat hδ E B C hglue hreturn hw x
  refine ⟨c,i,z,?_,hcz,hx⟩
  rw [GSTNCohomologyV3.independentHoleBasis_reconstruct]
  exact hci

/-- If the interface itself is an N-cohomology chart, the condition
is simply the strict inequality of two genuine hole counts. -/
theorem native_source_of_two_Nshape_counts
    (s b : GSTNCohomology.NShape)
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (letters : J → A)
    (packet : Y →ₗ[ℚ] GSTCardinalIndexedNativeHodge.FinitePacket J)
    (e : Fin s.holes → X →ₗ[ℚ] Y) (r : Fin s.holes → Y →ₗ[ℚ] X)
    (R : Fin s.holes → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (E : Y →ₗ[ℚ] Y)
    (B : GSTNCohomologyV3.HoleCoordinates b →ₗ[ℚ] Y)
    (C : Y →ₗ[ℚ] GSTNCohomologyV3.HoleCoordinates b)
    (hglue : ∀ y, y - E y =
        cl (Finsupp.linearCombination ℚ letters (packet y)) + B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hholes : b.holes < s.holes) (x : X) :
    ∃ z : A0, cl0 z = x := by
  have hw : Module.finrank ℚ (GSTNCohomologyV3.HoleCoordinates b) < s.holes := by
    change Module.finrank ℚ (Fin b.holes → ℚ) < s.holes
    simpa [Module.finrank_pi] using hholes
  obtain ⟨c,i,z,_,_,hx⟩ := native_source_of_Nhole_interface
    s cl cl0 letters packet e r R hnat hδ E B C hglue hreturn hw x
  exact ⟨_,hx⟩

#print axioms native_source_of_Nhole_interface
#print axioms native_source_of_two_Nshape_counts
end GSTOwnerExoticNHole
