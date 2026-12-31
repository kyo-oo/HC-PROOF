import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators

/-! Consequences of actual common-shell closed-support avoidance.
O is the submodule of native packets on primes not wholly contained in
selected exceptional loci. The geometric receipt renews attained classes only.
Research draft, uncompiled. -/
namespace GSTNativeClosedSupport
variable {A H K : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup K] [Module ℚ K]

def Renews (F : A →ₗ[ℚ] H) (O : Submodule ℚ A) : Prop :=
  ∀ x, ∃ y ∈ O, F y = F x

theorem renewal_of_class_bank {I : Type*} (F : A →ₗ[ℚ] H)
    (O : Submodule ℚ A) (old fresh : I → A)
    (hspan : LinearMap.range F ≤ Submodule.span ℚ (Set.range fun i => F (old i)))
    (hout : ∀ i, fresh i ∈ O) (hcls : ∀ i, F (fresh i) = F (old i)) :
    Renews F O := by
  have hle : Submodule.span ℚ (Set.range fun i => F (old i)) ≤ O.map F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨fresh i, hout i, hcls i⟩
  intro x
  have hx : F x ∈ O.map F := hle (hspan ⟨x, rfl⟩)
  exact hx

theorem pay_supported (F : A →ₗ[ℚ] H) (O : Submodule ℚ A)
    (B : A →ₗ[ℚ] K) (hrenew : Renews F O)
    (hB : ∀ y ∈ O, B y = 0) (x : A) :
    ∃ z, F z = 0 ∧ B z = B x := by
  obtain ⟨y, hy, hFy⟩ := hrenew x
  refine ⟨x-y, ?_, ?_⟩
  · rw [map_sub, hFy, sub_self]
  · rw [map_sub, hB y hy, sub_zero]

theorem joint_range (F : A →ₗ[ℚ] H) (O : Submodule ℚ A)
    (B : A →ₗ[ℚ] K) (hrenew : Renews F O)
    (hB : ∀ y ∈ O, B y = 0) (alpha : H) (b : K) :
    (∃ x, F x = alpha ∧ B x = b) ↔
      alpha ∈ LinearMap.range F ∧ b ∈ LinearMap.range B := by
  constructor
  · rintro ⟨x, hx, hb⟩
    exact ⟨⟨x,hx⟩, ⟨x,hb⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨v,hv⟩⟩
    obtain ⟨y,hy,hFy⟩ := hrenew x
    obtain ⟨z,hFz,hBz⟩ := pay_supported F O B hrenew hB v
    refine ⟨y+z, ?_, ?_⟩
    · rw [map_add, hFy, hx, hFz, add_zero]
    · rw [map_add, hB y hy, hBz, hv, zero_add]

theorem split_joint_range (F : A →ₗ[ℚ] H) (O : Submodule ℚ A)
    (B R : A →ₗ[ℚ] K) (L : H →ₗ[ℚ] K) (hrenew : Renews F O)
    (hR : ∀ y ∈ O, R y = 0) (hB : ∀ x, B x = R x + L (F x))
    (alpha : H) (b : K) :
    (∃ x, F x = alpha ∧ B x = b) ↔
      alpha ∈ LinearMap.range F ∧ b - L alpha ∈ LinearMap.range R := by
  constructor
  · rintro ⟨x,hx,hb⟩
    refine ⟨⟨x,hx⟩,⟨x,?_⟩⟩
    have e : R x + L alpha = b := by rw [← hx, ← hB x, hb]
    rw [← e]
    abel
  · intro h
    obtain ⟨x,hx,hr⟩ := (joint_range F O R hrenew hR alpha (b-L alpha)).mpr h
    refine ⟨x,hx,?_⟩
    rw [hB x,hx,hr,sub_add_cancel]

theorem nondominant_natural_silent (F : A →ₗ[ℚ] H) (O : Submodule ℚ A)
    (N : Module.End ℚ A) (T : Module.End ℚ H) (hrenew : Renews F O)
    (hN : ∀ y ∈ O, N y = 0) (hnat : ∀ x, F (N x) = T (F x))
    (alpha : H) (hα : alpha ∈ LinearMap.range F) : T alpha = 0 := by
  obtain ⟨x,rfl⟩ := hα
  obtain ⟨y,hy,hFy⟩ := hrenew x
  rw [← hFy, ← hnat y, hN y hy, map_zero]

theorem dominant_determines_action (F : A →ₗ[ℚ] H) (O : Submodule ℚ A)
    (D N : Module.End ℚ A) (T U : Module.End ℚ H) (hrenew : Renews F O)
    (hN : ∀ y ∈ O, N y = 0)
    (hagg : ∀ x, F (D x + N x) = T (F x))
    (hdom : ∀ x, F (D x) = U (F x))
    (alpha : H) (hα : alpha ∈ LinearMap.range F) : T alpha = U alpha := by
  obtain ⟨x,rfl⟩ := hα
  obtain ⟨y,hy,hFy⟩ := hrenew x
  calc
    T (F x) = T (F y) := congrArg T hFy.symm
    _ = F (D y + N y) := (hagg y).symm
    _ = F (D y) := by rw [hN y hy, add_zero]
    _ = U (F y) := hdom y
    _ = U (F x) := congrArg U hFy

end GSTNativeClosedSupport
