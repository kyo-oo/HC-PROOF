import GSTNativeWeightedNormalPulse

/-! Local generic weighted pulse is independent of all denominator
clearing units, as long as the residual vanishes to the actual native
box depth. This is the missing connector to independent_prime_jet_bank. -/
namespace GSTNativeWeightedNormalPulse
open GSTNativeJacobianPulse
open scoped BigOperators
variable {K R I D : Type*} [CommRing K] [CommRing R] [Algebra K R]
    [IsLocalRing R] [Fintype I] [DecidableEq I]

theorem weighted_unit_jet (F u : R) (x a : I → R) (w : I → ℕ)
    (δ : D → Derivation K R R) (sel : I → D)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hu : IsUnit u)
    (hF : F-u*(∑ j, a j*x j^(w j+1)) ∈
      (IsLocalRing.maximalIdeal R)^(1+∑ i,(w i-1)+2))
    (hdet : IsLocalRing.residue R (Matrix.of (fun i j : I =>
      a j*((w j+1:ℕ):R)*δ (sel i) (x j))).det ≠ 0) :
    jacIdeal F (fun d => δ d F) = Ideal.span (Set.range fun j => x j^w j) := by
  let h := F-u*(∑ j, a j*x j^(w j+1))
  have he : (∑ j, (u*a j)*x j^(w j+1)) + h = F := by
    dsimp [h]
    simp only [mul_assoc,← Finset.mul_sum]
    ring
  have hM : Matrix.of (fun i j : I => (u*a j)*((w j+1:ℕ):R)*δ (sel i) (x j)) =
      u • Matrix.of (fun i j : I => a j*((w j+1:ℕ):R)*δ (sel i) (x j)) := by
    ext i j
    simp [Matrix.smul_apply,mul_assoc,smul_eq_mul]
  have hdet' : IsLocalRing.residue R (Matrix.of (fun i j : I =>
      (u*a j)*((w j+1:ℕ):R)*δ (sel i) (x j))).det ≠ 0 := by
    rw [hM,Matrix.det_smul,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ ((IsLocalRing.residue_ne_zero_iff_isUnit u).2 hu)) hdet
  rw [← he]
  exact weighted_normal_pulse x (fun i => u*a i) w δ sel h hx hF hdet'

end GSTNativeWeightedNormalPulse
