import GSTNativeNormalQuadraticPulse
import GSTNativeBoxNilpotence

/-! Native variable weights with actual derivations: sufficiently deep
normal perturbations preserve the entire local power ideal, not its
radical. Unit coefficients may vary on the original chart. -/
namespace GSTNativeWeightedNormalPulse
set_option maxHeartbeats 1000000
open GSTNativeJacobianPulse GSTNativeNormalQuadraticPulse
open scoped BigOperators
variable {K R I D : Type*} [CommRing K] [CommRing R] [Algebra K R]
    [IsLocalRing R] [Fintype I] [DecidableEq I]

theorem weighted_derivative (δ : Derivation K R R) (a x : R) (w : ℕ) :
    δ (a * x^(w+1)) =
      (δ a * x + a * ((w+1 : ℕ) : R) * δ x) * x^w := by
  rw [δ.leibniz, δ.leibniz_pow]
  simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, pow_succ]
  ring

theorem weighted_normal_pulse (x a : I → R) (w : I → ℕ)
    (δ : D → Derivation K R R) (sel : I → D) (h : R)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hh : h ∈ (IsLocalRing.maximalIdeal R)^(1 + ∑ i,(w i-1) + 2))
    (hdet : IsLocalRing.residue R (Matrix.of (fun i j : I =>
      a j * ((w j+1 : ℕ) : R) * δ (sel i) (x j))).det ≠ 0) :
    jacIdeal (∑ j, a j * x j^(w j+1) + h)
      (fun d => δ d (∑ j, a j * x j^(w j+1) + h)) =
      Ideal.span (Set.range fun j => x j^w j) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let z : I → R := fun j => x j^w j
  let J := Ideal.span (Set.range z)
  let N := 1 + ∑ i, (w i-1)
  have hdepth : m^N ≤ J := by
    change (IsLocalRing.maximalIdeal R)^(1 + ∑ i, (w i-1)) ≤ Ideal.span (Set.range fun i => x i^w i)
    rw [← hx]
    apply GSTNativeBoxNilpotence.generated_axis_depth_any
    intro i
    exact Ideal.subset_span ⟨i,rfl⟩
  have hz : ∀ j, z j ∈ J := fun j => Ideal.subset_span ⟨j,rfl⟩
  have hm : ∀ j, x j ∈ m := by
    intro j
    change x j ∈ IsLocalRing.maximalIdeal R
    rw [← hx]
    exact Ideal.subset_span ⟨j,rfl⟩
  have hD : ∀ d, δ d h ∈ m*J := by
    intro d
    have hd := derivation_ideal_power (δ d) m (N+1) h hh
    apply (show m^(N+1) ≤ m*J from ?_) hd
    rw [pow_succ, mul_comm]
    exact Ideal.mul_mono le_rfl hdepth
  have hc : ∀ i, ∃ b : I → R, (∀ j,b j ∈ m) ∧ δ (sel i) h = ∑ j,b j*z j :=
    fun i => ideal_mul_span_coeff m z _ (hD (sel i))
  choose b hb hcoeff using hc
  let M : Matrix I I R := Matrix.of (fun i j =>
    δ (sel i) (a j) * x j + a j * ((w j+1 : ℕ) : R) * δ (sel i) (x j) + b i j)
  have hM : IsLocalRing.residue R M.det ≠ 0 := by
    rw [(IsLocalRing.residue R).map_det] at hdet ⊢
    have he : M.map (IsLocalRing.residue R) =
        (Matrix.of (fun i j : I =>
          a j * ((w j+1 : ℕ) : R) * δ (sel i) (x j))).map (IsLocalRing.residue R) := by
      ext i j
      change IsLocalRing.residue R (δ (sel i) (a j) * x j +
        a j * ((w j+1 : ℕ) : R) * δ (sel i) (x j) + b i j) = _
      simp only [map_add, map_mul]
      rw [(IsLocalRing.residue_eq_zero_iff _).mpr (hm j),
          (IsLocalRing.residue_eq_zero_iff _).mpr (hb i j), mul_zero, zero_add, add_zero]
      rfl
    change (M.map (IsLocalRing.residue R)).det ≠ 0
    rw [he]
    exact hdet
  change jacIdeal _ _ = J
  apply unit_normal_hessian_of_residue _ z _ sel M _ _ _ hM
  · apply J.add_mem
    · apply Submodule.sum_mem
      intro j hj
      rw [pow_succ, ← mul_assoc]
      apply J.mul_mem_right
      exact J.mul_mem_left _ (hz j)
    · exact hdepth ((Ideal.pow_le_pow_right (show N ≤ N+2 by omega)) hh)
  · intro d
    rw [map_add,map_sum]
    apply J.add_mem
    · apply Submodule.sum_mem
      intro j hj
      rw [weighted_derivative]
      exact J.mul_mem_left _ (hz j)
    · have hJ : m*J ≤ J := Ideal.mul_le_left
      exact hJ (hD d)
  · intro i
    rw [map_add,map_sum,hcoeff i,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [weighted_derivative]
    change (δ (sel i) (a j)*x j+a j*((w j+1 : ℕ) : R)*δ (sel i) (x j))*z j+b i j*z j =
      (δ (sel i) (a j)*x j+a j*((w j+1 : ℕ) : R)*δ (sel i) (x j)+b i j)*z j
    ring

end GSTNativeWeightedNormalPulse
