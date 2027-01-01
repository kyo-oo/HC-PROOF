import Mathlib.Tactic
namespace GSTNativeTorusPolarizedWave
variable {V K : Type*} [Field K]
theorem self_adjoint (Ω A : V → V → K) (T : V → V)
    (hΩ : ∀ u v, Ω u v = - Ω v u)
    (hA : ∀ u v, A u v = - A v u)
    (hT : ∀ u v, Ω (T u) v = A u v) (u v : V) :
    Ω (T u) v = Ω u (T v) := by
  calc
    Ω (T u) v = A u v := hT _ _
    _ = - A v u := hA _ _
    _ = - Ω (T v) u := congrArg Neg.neg (hT v u).symm
    _ = Ω u (T v) := (hΩ u (T v)).symm
theorem commute_complex_structure (Ω A : V → V → K) (T J : V → V)
    (hT : ∀ u v, Ω (T u) v = A u v)
    (hΩJ : ∀ u v, Ω (J u) (J v) = Ω u v)
    (hAJ : ∀ u v, A (J u) (J v) = A u v)
    (hJ : Function.Surjective J)
    (hnd : ∀ x y, (∀ z, Ω x z = Ω y z) → x = y) (u : V) :
    T (J u) = J (T u) := by
  apply hnd
  intro z
  obtain ⟨v, rfl⟩ := hJ z
  calc
    Ω (T (J u)) (J v) = A (J u) (J v) := hT _ _
    _ = A u v := hAJ _ _
    _ = Ω (T u) v := (hT _ _).symm
    _ = Ω (J (T u)) (J v) := (hΩJ _ _).symm
variable [Add V]
theorem exact_polarized_wave (Ω A : V → V → K) (F : V → V) (N : K)
    (hL : ∀ u v w, Ω (u+v) w = Ω u w + Ω v w)
    (hR : ∀ u v w, Ω u (v+w) = Ω u v + Ω u w)
    (hΩ : ∀ u v, Ω u v = - Ω v u)
    (hA : ∀ u v, A u v = - A v u)
    (hF : ∀ u v, Ω (F u) v = N * A u v) (u v : V) :
    Ω (F u+u) (F v+v) - Ω (F u) (F v) - Ω u v = 2*N*A u v := by
  have hCross : Ω u (F v) = N*A u v := by
    calc
      Ω u (F v) = - Ω (F v) u := hΩ _ _
      _ = -(N*A v u) := by rw [hF]
      _ = N*A u v := by rw [hA u v]; ring
  rw [hL, hR, hR, hF u v, hCross]
  ring

section AllPhases
variable {R : Type*} [Field R] {M : Type*} [AddCommGroup M] [Module R M]
theorem exact_all_phase_wave (Ω A : M →ₗ[R] M →ₗ[R] R)
    (F : M →ₗ[R] M) (N s t : R)
    (hΩ : ∀ u v, Ω u v = - Ω v u)
    (hA : ∀ u v, A u v = - A v u)
    (hF : ∀ u v, Ω (F u) v = N*A u v) (u v : M) :
    Ω (s • F u + t • u) (s • F v + t • v) -
     Ω (s • F u) (s • F v) - Ω (t • u) (t • v)
     = 2*s*t*N*A u v := by
  have hCross := self_adjoint (fun x y => Ω x y) (fun x y => N*A x y) F hΩ
    (fun x y => by rw [hA x y]; ring) hF u v
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← hCross, hF u v]
  ring
end AllPhases
end GSTNativeTorusPolarizedWave
