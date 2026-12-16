import GSTOwnerExoticGluing
import GSTPersistentDFoldCore

/-! # Exotic interface return on the original persistent GST D-fold
The source repair is now an actual recursive nativeRun of the owner's
permanent reserve, and the independent cardinal tags are the original
N-cohomology hole coordinates. No alternate graph is introduced.
-/
noncomputable section
namespace GSTOwnerExoticPersistentWave
open GSTPersistentDFold GSTOwnerExoticGluing GSTOwnerDefectAmplification

variable {J D A A0 X Y K : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup A0] [Module ℚ A0]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup K] [Module ℚ K]
  [FiniteDimensional ℚ Y] [FiniteDimensional ℚ K]
  {cl : A →ₗ[ℚ] Y}

/-- A finite N-hole cardinal collision extracts a genuine native cycle
from the recursive permanent-reserve D-fold on the original program.
The packet is retained through the entire run, not consumed by repair. -/
theorem native_birth_from_exotic_persistent_wave
    (P : Program J D A Y cl) (schedule : ℕ → D) (n : ℕ)
    (s : GSTNCohomology.NShape)
    (packet : Y →ₗ[ℚ] Sigma J)
    (cl0 : A0 →ₗ[ℚ] X)
    (e : Fin s.holes → X →ₗ[ℚ] Y)
    (r : Fin s.holes → Y →ₗ[ℚ] X)
    (R : Fin s.holes → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hglue : ∀ y, y - E y =
        cl ((P.response schedule n).2 (packet y)) + B (C y))
    (hreturn : Function.Surjective ((LinearMap.id : Y →ₗ[ℚ] Y) - E))
    (hwidth : Module.finrank ℚ K < s.holes) (x : X) :
    ∃ (c : GSTNCohomologyV3.HoleCoordinates s) (i : Fin s.holes) (z : Y),
      c i ≠ 0 ∧ C z = 0 ∧
      (P.nativeRun schedule (packet z, 0, 0) n).1 = packet z ∧
      cl0 ((c i)⁻¹ • R i (P.nativeRun schedule (packet z,0,0) n).2.2) = x := by
  let F := cl.comp ((P.response schedule n).2.comp packet)
  have hf : ∀ y, F y ∈ LinearMap.range cl := fun y =>
    ⟨(P.response schedule n).2 (packet y),rfl⟩
  have hr : ∀ i, LinearMap.range cl ≤ (LinearMap.range cl0).comap (r i) := by
    intro i _ hy
    obtain ⟨a,rfl⟩ := hy
    exact ⟨R i a,hnat i a⟩
  have hw : Module.finrank ℚ K < Fintype.card (Fin s.holes) := by simpa using hwidth
  obtain ⟨c,i,z,hi,hcz,_,hx,_⟩ := source_birth_of_interface_collision
    (LinearMap.range cl0) (LinearMap.range cl) e r hr hδ F E B C hf hglue hreturn hw x
  refine ⟨c,i,z,hi,hcz,P.run_permanent schedule (packet z,0,0) n,?_⟩
  rw [P.response_eval, map_smul,hnat]
  exact hx.symm

#print axioms native_birth_from_exotic_persistent_wave
end GSTOwnerExoticPersistentWave
