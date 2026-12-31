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

/-! Algebraic consequences of actual fixed-degree graph toggles.
Genuine supports and protected rows must be independently authenticated.
Research draft, uncompiled. -/
namespace GSTNativeReserveRenewal
variable {A H R K : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup R] [Module ℚ R]
  [AddCommGroup K] [Module ℚ K]

theorem renew_atom (F : A →ₗ[ℚ] H) (rho : A →ₗ[ℚ] R)
    (base selected atom : A) (hF : F selected = F base)
    (hbase : rho base = 0) (hselected : rho selected = rho atom) :
    F (base - (selected - atom)) = F atom ∧
      rho (base - (selected - atom)) = 0 := by
  constructor
  · rw [map_sub, map_sub, hF]
    abel
  · rw [map_sub, map_sub, hbase, hselected, sub_self, sub_zero]

theorem toggle_payer (F : A →ₗ[ℚ] H) (rho : A →ₗ[ℚ] R)
    (base selected : A) (r : R) (hF : F selected = F base)
    (hbase : rho base = 0) (hselected : rho selected = r) :
    F (selected - base) = 0 ∧ rho (selected - base) = r := by
  constructor
  · rw [map_sub, hF, sub_self]
  · rw [map_sub, hselected, hbase, sub_zero]

def avoid (D : R →ₗ[ℚ] A) (rho : A →ₗ[ℚ] R) (x : A) : A := x - D (rho x)

theorem avoid_class (F : A →ₗ[ℚ] H) (D : R →ₗ[ℚ] A)
    (rho : A →ₗ[ℚ] R) (hFD : ∀ r, F (D r) = 0) (x : A) :
    F (avoid D rho x) = F x := by
  rw [avoid, map_sub, hFD, sub_zero]

theorem avoid_rows (D : R →ₗ[ℚ] A) (rho : A →ₗ[ℚ] R)
    (hRD : ∀ r, rho (D r) = r) (x : A) : rho (avoid D rho x) = 0 := by
  rw [avoid, map_sub, hRD, sub_self]

theorem joint_range (F : A →ₗ[ℚ] H) (rho : A →ₗ[ℚ] R)
    (D : R →ₗ[ℚ] A) (B : A →ₗ[ℚ] K)
    (M : R →ₗ[ℚ] K) (L : H →ₗ[ℚ] K)
    (hFD : ∀ r, F (D r) = 0) (hRD : ∀ r, rho (D r) = r)
    (hB : ∀ x, B x = M (rho x) + L (F x)) (alpha : H) (b : K) :
    (∃ x, F x = alpha ∧ B x = b) ↔
      alpha ∈ LinearMap.range F ∧ b - L alpha ∈ LinearMap.range M := by
  constructor
  · rintro ⟨x,hx,hb⟩
    refine ⟨⟨x,hx⟩,⟨rho x,?_⟩⟩
    have e : M (rho x) + L alpha = b := by rw [← hx, ← hB x, hb]
    rw [← e]
    abel
  · rintro ⟨⟨x,hx⟩,⟨r,hr⟩⟩
    let z := avoid D rho x + D r
    have hzF : F z = alpha := by
      change F (avoid D rho x + D r) = alpha
      rw [map_add, avoid_class F D rho hFD, hx, hFD, add_zero]
    have hzR : rho z = r := by
      change rho (avoid D rho x + D r) = r
      rw [map_add, avoid_rows D rho hRD, hRD, zero_add]
    refine ⟨z,hzF,?_⟩
    rw [hB z,hzR,hzF,hr,sub_add_cancel]

end GSTNativeReserveRenewal
