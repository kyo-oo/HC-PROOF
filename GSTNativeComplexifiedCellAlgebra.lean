import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace GSTNativeComplexifiedCellAlgebra
open Polynomial
section Specialization
variable {K : Type*} [Field K]
theorem nonzero_specialization (P : K[X]) (hP : P ≠ 0)
    (S : Set K) (hS : S.Infinite) : ∃ x ∈ S, P.eval x ≠ 0 := by
  classical
  obtain ⟨x, hx, hxr⟩ := hS.exists_notMem_finset P.roots.toFinset
  refine ⟨x, hx, ?_⟩
  intro hz
  apply hxr
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hz)
theorem affine_substitution_nonzero (P : K[X]) (hP : P ≠ 0)
    (a b : K) (ha : a ≠ 0) : P.comp (C a * X + C b) ≠ 0 := by
  let q : K[X] := C a * X + C b
  let r : K[X] := C a⁻¹ * (X - C b)
  have hqr : q.comp r = X := by
    dsimp [q,r]
    rw [add_comp,mul_comp,C_comp,X_comp,C_comp,← mul_assoc,← C_mul,
      mul_inv_cancel₀ ha,C_1,one_mul,sub_add_cancel]
  intro hz
  change P.comp q = 0 at hz
  apply hP
  calc
    P = (P.comp q).comp r := by rw [comp_assoc,hqr,comp_X]
    _ = 0 := by rw [hz,zero_comp]
end Specialization
section CoefficientSpecialization
variable {A B I : Type*} [CommSemiring A] [CommSemiring B]
theorem coefficientwise_specialization (φ : I → A →+* B)
    (hφ : ∀ a : A, a ≠ 0 → ∃ i, φ i a ≠ 0)
    (P : A[X]) (hP : P ≠ 0) : ∃ i, P.map (φ i) ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  apply hP
  ext n
  by_contra hn
  have hc : P.coeff n ≠ 0 := by simpa using hn
  obtain ⟨i, hi⟩ := hφ (P.coeff n) hc
  apply hi
  simpa [Polynomial.coeff_map] using congrArg (fun Q : B[X] => Q.coeff n) (h i)
end CoefficientSpecialization
section GermRelations
variable {R L : Type*} [CommRing R] [Field L]
theorem germ_relations_prime (φ : R →+* L) : (RingHom.ker φ).IsPrime :=
  RingHom.ker_isPrime φ
theorem nonzero_of_invertible_substitution (f g : R →+* R)
    (h : ∀ x, g (f x) = x) {x : R} (hx : x ≠ 0) : f x ≠ 0 := by
  intro hz
  apply hx
  calc x = g (f x) := (h x).symm
       _ = 0 := by rw [hz, map_zero]
end GermRelations
section DerivationRank
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem simple_root_derivation_zero (D : Derivation K L L) (P : K[X]) (x : L)
    (hroot : aeval x P = 0) (hs : aeval x P.derivative ≠ 0) : D x = 0 := by
  have h := D.map_aeval P x
  rw [hroot,map_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hs
variable {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
theorem derivative_right_inverse_full_rank (A : V →ₗ[K] W) (B : W →ₗ[K] V)
    (hAB : ∀ w, A (B w) = w) :
    Module.finrank K (LinearMap.range A) = Module.finrank K W := by
  have hs : Function.Surjective A := fun w => ⟨B w, hAB w⟩
  rw [LinearMap.range_eq_top.mpr hs, finrank_top]
theorem complexified_rank_bound (A : V →ₗ[K] W) (B : W →ₗ[K] V)
    (hAB : ∀ w, A (B w) = w) (n : ℕ)
    (hr : Module.finrank K (LinearMap.range A) ≤ n) : Module.finrank K W ≤ n := by
  rwa [derivative_right_inverse_full_rank A B hAB] at hr
end DerivationRank
#print axioms nonzero_specialization
#print axioms affine_substitution_nonzero
#print axioms coefficientwise_specialization
#print axioms germ_relations_prime
#print axioms simple_root_derivation_zero
#print axioms complexified_rank_bound
end GSTNativeComplexifiedCellAlgebra
