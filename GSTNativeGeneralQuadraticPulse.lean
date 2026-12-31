import GSTNativeNormalQuadraticPulse

/-! Actual generalized quadratic carrier source, with arbitrary
coefficients and invertible residue Hessian. Unlike only diagonal
normal squares it applies to a lifted intrinsic carrier Hessian
plus transverse square directions. -/
noncomputable section
namespace GSTNativeGeneralQuadraticPulse
open GSTNativeNormalQuadraticPulse GSTNativeJacobianPulse IsLocalRing
open scoped BigOperators
variable {K R I : Type*} [CommRing K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [Fintype I] [DecidableEq I]

theorem general_quadratic_unit (x : I → R) (δ : I → Derivation K R R)
    (c : I → I → R) (h : R)
    (hx : Ideal.span (Set.range x) = maximalIdeal R)
    (hδ : ∀ i j, residue R (δ i (x j)) = if i=j then 1 else 0)
    (hh : h ∈ (maximalIdeal R)^3)
    (hdet : (Matrix.of (fun i j : I => residue R (c i j+c j i))).det ≠ 0) :
    jacIdeal ((∑ j, ∑ k, c j k*x j*x k)+h)
      (fun d : Derivation K R R => d ((∑ j, ∑ k, c j k*x j*x k)+h)) = maximalIdeal R := by
  classical
  let m := maximalIdeal R
  let q : R := ∑ j, ∑ k, c j k*x j*x k
  have hxm : ∀ j, x j ∈ m := by
    intro j
    change x j ∈ maximalIdeal R
    rw [← hx]
    exact Ideal.subset_span ⟨j,rfl⟩
  have hz : ∀ j, residue R (x j)=0 := fun j => (residue_eq_zero_iff _).mpr (hxm j)
  have hq : q ∈ m^2 := by
    unfold q
    apply Submodule.sum_mem
    intro j _
    apply Submodule.sum_mem
    intro k _
    rw [pow_two]
    have hm : x j*x k ∈ m*m := Ideal.mul_mem_mul (hxm j) (hxm k)
    simpa [mul_assoc,mul_comm,mul_left_comm] using (m*m).mul_mem_right (c j k) hm
  have hD : ∀ d : Derivation K R R, d h ∈ m^2 := fun d => derivation_ideal_power d m 2 h hh
  have hc : ∀ i, ∃ b : I → R, (∀ j,b j ∈ m) ∧ δ i h = ∑ j,b j*x j := by
    intro i
    apply ideal_mul_span_coeff m x
    rw [hx,← pow_two]
    exact hD (δ i)
  choose b hb hcoeff using hc
  let A : Matrix I I R := Matrix.of (fun i j => (∑ k, (δ i (c j k)*x k + (c j k+c k j)*δ i (x k))) + b i j)
  have he : A.map (residue R) = Matrix.of (fun i j : I => residue R (c i j+c j i)) := by
    ext i j
    change residue R ((∑ k, (δ i (c j k)*x k + (c j k+c k j)*δ i (x k))) + b i j) = _
    rw [map_add,(residue_eq_zero_iff _).mpr (hb i j),add_zero,map_sum]
    simp_rw [map_add,map_mul,hz,mul_zero,zero_add,hδ]
    rw [Finset.sum_eq_single i]
    · simp [add_comm]
    · intro k _ hki
      simp [Ne.symm hki]
    · simp
  have hA : residue R A.det ≠ 0 := by
    rw [(residue R).map_det]
    change (A.map (residue R)).det ≠ 0
    rw [he]
    exact hdet
  change jacIdeal (q+h) (fun d : Derivation K R R => d (q+h)) = maximalIdeal R
  apply unit_normal_hessian_maximal (q+h) x _ δ A hx _ _ _ hA
  · exact m.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) hq) (Ideal.pow_le_self (by decide : 3 ≠ 0) hh)
  · intro d
    rw [map_add]
    have hdq : d q ∈ m := by simpa using derivation_ideal_power d m 1 q hq
    exact m.add_mem hdq (Ideal.pow_le_self (by decide : 2 ≠ 0) (hD d))
  · intro i
    have hDq : δ i q = ∑ j,∑ k, (δ i (c j k)*x k*x j + c j k*δ i (x k)*x j + c j k*δ i (x j)*x k) := by
      simp only [q,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      simp only [(δ i).leibniz, smul_eq_mul]
      ring
    have hswap : (∑ j : I,∑ k : I,c j k*δ i (x j)*x k) = ∑ j : I,∑ k : I,c k j*δ i (x k)*x j := Finset.sum_comm
    rw [map_add,hcoeff i,hDq]
    change _ = ∑ j,((∑ k, (δ i (c j k)*x k + (c j k+c k j)*δ i (x k)))+b i j)*x j
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    rw [hswap]
    abel

#print axioms general_quadratic_unit
end GSTNativeGeneralQuadraticPulse
