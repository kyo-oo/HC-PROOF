import GSTNativeLocalHessianPulse
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! Genuine derivations of a normal quadratic section. Perturbation in the
cube of the actual normal ideal has derivative in the square, so an
independently certified residue conormal rank forces unit local length. -/
namespace GSTNativeNormalQuadraticPulse
open GSTNativeJacobianPulse
open scoped BigOperators
variable {K R I D : Type*} [CommRing K] [CommRing R] [Algebra K R]
    [Fintype I] [DecidableEq I]

theorem derivation_ideal_power (δ : Derivation K R R) (m : Ideal R) (n : ℕ)
    (x : R) (hx : x ∈ m^(n+1)) : δ x ∈ m^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
      apply (m^(n+1)).add_mem
      · exact (m^(n+1)).mul_mem_right _ ha
      · rw [pow_succ, mul_comm b]
        exact Ideal.mul_mem_mul (ih a ha) hb
    · intro a b ha hb
      rw [map_add]
      exact (m^(n+1)).add_mem ha hb

theorem ideal_mul_span_coeff (m : Ideal R) (x : I → R) (h : R)
    (hh : h ∈ m * Ideal.span (Set.range x)) :
    ∃ b : I → R, (∀ i, b i ∈ m) ∧ h = ∑ i, b i*x i := by
  classical
  refine Submodule.mul_induction_on hh ?_ ?_
  · intro a ha d hd
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
    refine ⟨fun i => a*c i,fun i => m.mul_mem_right _ ha, ?_⟩
    rw [← hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_assoc]
  · intro a d ha hd
    obtain ⟨b,hb,he⟩ := ha
    obtain ⟨c,hc,hf⟩ := hd
    refine ⟨fun i => b i+c i,fun i => m.add_mem (hb i) (hc i), ?_⟩
    rw [he,hf,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [add_mul]

variable [IsLocalRing R]

theorem normal_quadratic_unit (x : I → R) (δ : D → Derivation K R R) (sel : I → D)
    (h : R) (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hh : h ∈ (IsLocalRing.maximalIdeal R)^3)
    (hdet : IsLocalRing.residue R (Matrix.of (fun i j : I => 2 * δ (sel i) (x j))).det ≠ 0) :
    jacIdeal (∑ j, x j^2 + h) (fun d => δ d (∑ j, x j^2 + h)) =
      IsLocalRing.maximalIdeal R := by
  let m := IsLocalRing.maximalIdeal R
  have hxm : ∀ j, x j ∈ m := by
    intro j
    change x j ∈ IsLocalRing.maximalIdeal R
    rw [← hx]
    exact Ideal.subset_span ⟨j,rfl⟩
  have hD : ∀ d, δ d h ∈ m^2 := fun d => derivation_ideal_power (δ d) m 2 h hh
  have hc : ∀ i, ∃ b : I → R, (∀ j,b j ∈ m) ∧ δ (sel i) h = ∑ j,b j*x j := by
    intro i
    apply ideal_mul_span_coeff m x
    rw [hx,← pow_two]
    exact hD (sel i)
  choose b hb hcoeff using hc
  let A : Matrix I I R := Matrix.of (fun i j => 2 * δ (sel i) (x j) + b i j)
  have hA : IsLocalRing.residue R A.det ≠ 0 := by
    rw [(IsLocalRing.residue R).map_det] at hdet ⊢
    have he : A.map (IsLocalRing.residue R) =
        (Matrix.of (fun i j : I => 2 * δ (sel i) (x j))).map (IsLocalRing.residue R) := by
      ext i j
      change IsLocalRing.residue R (2*δ (sel i) (x j)+b i j) = _
      rw [map_add, (IsLocalRing.residue_eq_zero_iff _).mpr (hb i j), add_zero]
      rfl
    change (A.map (IsLocalRing.residue R)).det ≠ 0
    rw [he]
    exact hdet
  apply unit_normal_hessian_maximal (∑ j,x j^2+h) x _ sel A hx _ _ _ hA
  · apply m.add_mem
    · apply Submodule.sum_mem
      intro j hj
      rw [pow_two]
      exact m.mul_mem_right _ (hxm j)
    · exact (Ideal.pow_le_self (by decide : 3 ≠ 0)) hh
  · intro d
    rw [map_add, map_sum]
    apply m.add_mem
    · apply Submodule.sum_mem
      intro j hj
      simp only [pow_two, (δ d).leibniz, smul_eq_mul]
      exact m.add_mem (m.mul_mem_right _ (hxm j)) (m.mul_mem_right _ (hxm j))
    · exact (Ideal.pow_le_self (by decide : 2 ≠ 0)) (hD d)
  · intro i
    rw [map_add, map_sum, hcoeff i, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [pow_two, (δ (sel i)).leibniz, smul_eq_mul]
    change x j * δ (sel i) (x j) + x j * δ (sel i) (x j) + b i j*x j =
      (2*δ (sel i) (x j)+b i j)*x j
    ring

end GSTNativeNormalQuadraticPulse
