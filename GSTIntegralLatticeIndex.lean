import GSTOwnerBottSupportLanding
import GSTOwnerPrimeNativeBatch
import Mathlib.Data.ZMod.Basic

/-!
# GST integral lattice index: the Neumann-route source budget

Audit DEFECT 2 (the integral-lattice comparison theorem). The prior campaign
compared the modular read with the integral source lattice only after
rationalizing. This module keeps every lattice integral (`AddCommGroup`
only, no `Module ℚ` structure anywhere) and proves:

* the index observations (`rational_smul_surjective`,
  `integral_smul_not_surjective`, `smul_lattice_iff`): multiplication by
  `ell` on `Fin c → ℚ` is onto, on `Fin c → ℤ` it is the proper sublattice
  of vectors with all coordinates divisible by `ell`;
* the bounded `ell`-power approximation `neumann_approx`: for every integral
  matrix `N` and target `y` there are integral `x`, `e` with
  `(1 + ell • N) *ᵥ x + ell ^ c • e = y` (the Neumann series truncated at
  the rank `c`; the truncation error is `ell ^ c`-divisible);
* the integral read comparison `integral_source_of_budget`: over an
  integral source lattice `Λ` with an additive read `clℤ : Λ →+ (Fin c → ℤ)`
  reading a family `Z` as the matrix `1 + ell • N`, every integral target is
  an INTEGRAL combination of the `Z j` up to an `ell ^ c`-divisible error;
* the unit-normalization bridge `unit_normalization`, the matrix-level form
  of `GSTOwnerBottSupportLanding.source_of_scaled_triangular_reads`;
* `supported_carry_iff_divider_recycles_integral`, the saturation comparison
  of `GSTOwnerBottSupportLanding.supported_carry_iff_divider_recycles`
  restated over the explicit integral lattice.
-/

noncomputable section
open scoped BigOperators Matrix
namespace GSTIntegralLatticeIndex

/-! ### The index observations -/

section Index

variable {c : ℕ}

/-- Multiplication by a nonzero rational is surjective on `Fin c → ℚ`: the
rational lattice has no index. -/
theorem rational_smul_surjective (ell : ℚ) (hell : ell ≠ 0) :
    Function.Surjective (fun x : Fin c → ℚ => ell • x) := by
  intro y
  refine ⟨ell⁻¹ • y, ?_⟩
  simp [smul_smul, mul_inv_cancel₀ hell]

/-- Multiplication by `ell ≥ 2` is not surjective on `Fin c → ℤ` when
`c ≥ 1`: the constant-one vector is not in the image, because an integral
preimage would give `(ell : ℤ) ∣ 1`. Mirrors
`GSTCommonSupportPacket.lattice_scale_not_surjective`. -/
theorem integral_smul_not_surjective (ell : ℕ) (hell : 2 ≤ ell) (hc : 1 ≤ c) :
    ¬ Function.Surjective (fun x : Fin c → ℤ => (ell : ℤ) • x) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (fun _ => (1 : ℤ))
  have h1 : (ell : ℤ) * x ⟨0, hc⟩ = 1 := by
    simpa using congrFun hx ⟨0, hc⟩
  have hd : (ell : ℤ) ∣ (1 : ℤ) := ⟨x ⟨0, hc⟩, h1.symm⟩
  have hell' : ell ≠ 1 := by omega
  exact hell' (Nat.dvd_one.mp (Int.natCast_dvd_ofNat.mp hd))

/-- The sublattice `ell • (Fin c → ℤ)` is exactly the set of vectors whose
coordinates are all divisible by `ell`. -/
theorem smul_lattice_iff (ell : ℤ) (y : Fin c → ℤ) :
    y ∈ (fun x : Fin c → ℤ => ell • x) '' Set.univ ↔ ∀ i, ell ∣ y i := by
  constructor
  · rintro ⟨x, -, hx⟩
    intro i
    refine ⟨x i, ?_⟩
    rw [← hx]
    simp
  · intro h
    choose x hx using h
    refine ⟨x, Set.mem_univ _, ?_⟩
    funext i
    simpa using (hx i).symm

end Index

/-! ### The bounded `ell`-power approximation (Neumann route) -/

section Neumann

variable {c : ℕ}

/-- The integral operator `1 + ell • N` acts on a vector `v` as
`v + ell • (N *ᵥ v)`. -/
theorem one_add_smul_mulVec (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ)
    (v : Fin c → ℤ) :
    (1 + (ell : ℤ) • N) *ᵥ v = v + (ell : ℤ) • (N *ᵥ v) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- The Neumann residual sequence: `res 0 = y` and
`res (j+1) = -(ell • (N *ᵥ res j))`. Iterating vectors (not matrix powers)
keeps the whole argument inside the integral lattice. -/
def neumannRes (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ) (y : Fin c → ℤ) :
    ℕ → (Fin c → ℤ)
  | 0 => y
  | (j + 1) => -((ell : ℤ) • (N *ᵥ neumannRes ell N y j))

theorem neumannRes_zero (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ)
    (y : Fin c → ℤ) : neumannRes ell N y 0 = y := rfl

theorem neumannRes_succ (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ)
    (y : Fin c → ℤ) (j : ℕ) :
    neumannRes ell N y (j + 1) = -((ell : ℤ) • (N *ᵥ neumannRes ell N y j)) := rfl

/-- One Neumann step: the operator sends `res j` to `res j - res (j+1)`. -/
theorem neumannRes_step (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ)
    (y : Fin c → ℤ) (j : ℕ) :
    (1 + (ell : ℤ) • N) *ᵥ neumannRes ell N y j
      = neumannRes ell N y j - neumannRes ell N y (j + 1) := by
  rw [one_add_smul_mulVec, neumannRes_succ, sub_neg_eq_add]

/-- The truncated Neumann series telescopes: applying `1 + ell • N` to the
sum of the first `n` residuals returns `y - res n`. -/
theorem neumannRes_sum (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ)
    (y : Fin c → ℤ) (n : ℕ) :
    (1 + (ell : ℤ) • N) *ᵥ (∑ j ∈ Finset.range n, neumannRes ell N y j)
      = y - neumannRes ell N y n := by
  induction n with
  | zero =>
    rw [neumannRes_zero]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Matrix.mulVec_add, ih, neumannRes_step]
    abel

/-- After `j` Neumann steps the residual is divisible by `ell ^ j`. -/
theorem neumannRes_dvd (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ)
    (y : Fin c → ℤ) (j : ℕ) :
    ∃ w : Fin c → ℤ, neumannRes ell N y j = (ell : ℤ) ^ j • w := by
  induction j with
  | zero => exact ⟨y, by rw [neumannRes_zero, pow_zero, one_smul]⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨-(N *ᵥ w), ?_⟩
    rw [neumannRes_succ, hw, Matrix.mulVec_smul, smul_smul,
      mul_comm (ell : ℤ) ((ell : ℤ) ^ j), ← pow_succ, smul_neg]

/-- Bounded `ell`-power approximation: the integral operator `1 + ell • N`
reaches every integral target `y` up to an error vector divisible by
`ell ^ c`, where `c` is the rank. No inverses, no denominators. -/
theorem neumann_approx (ell : ℕ) (N : Matrix (Fin c) (Fin c) ℤ)
    (y : Fin c → ℤ) :
    ∃ x e : Fin c → ℤ, (1 + (ell : ℤ) • N) *ᵥ x + (ell : ℤ) ^ c • e = y := by
  obtain ⟨w, hw⟩ := neumannRes_dvd ell N y c
  refine ⟨∑ j ∈ Finset.range c, neumannRes ell N y j, w, ?_⟩
  rw [neumannRes_sum ell N y c, hw, sub_add_cancel]

end Neumann

/-! ### The integral read comparison theorem -/

section Source

variable {c : ℕ} {Λ : Type*} [AddCommGroup Λ]

/-- Integral read comparison theorem. Over an integral source lattice `Λ`
with an additive read `clℤ : Λ →+ (Fin c → ℤ)` that reads the family `Z` as
the matrix `1 + ell • N`, every integral target `y` is the read of an
INTEGRAL combination `a = ∑ j, x j • Z j` plus an `ell ^ c`-divisible error
vector. Only the additive (`AddCommGroup`) structure is used. -/
theorem integral_source_of_budget (ell : ℕ) (clℤ : Λ →+ (Fin c → ℤ))
    (Z : Fin c → Λ) (N : Matrix (Fin c) (Fin c) ℤ)
    (hcl : ∀ i j, clℤ (Z j) i = (1 + (ell : ℤ) • N) i j) (y : Fin c → ℤ) :
    ∃ (a : Λ) (e : Fin c → ℤ), clℤ a + (ell : ℤ) ^ c • e = y := by
  obtain ⟨x, e, hx⟩ := neumann_approx ell N y
  refine ⟨∑ j, x j • Z j, e, ?_⟩
  have hread : clℤ (∑ j, x j • Z j) = (1 + (ell : ℤ) • N) *ᵥ x := by
    rw [map_sum]
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hread, hx]

/-- Unit-normalization bridge, the matrix-level port of
`GSTOwnerBottSupportLanding.source_of_scaled_triangular_reads`
(lines 83-96 there). If the diagonal of `M` reduces to a unit `d` modulo
`ell`, the column scaling `k := ((d : ZMod ell)⁻¹).val` produces a matrix
`M'` with `M' i j = k * M i j` whose diagonal is `1` modulo `ell` and which
keeps the triangular zeros modulo `ell`. -/
theorem unit_normalization (ell c : ℕ) [Fact ell.Prime]
    (M : Matrix (Fin c) (Fin c) ℤ) (d : ℤ) (hd : (d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (M i i : ZMod ell) = (d : ZMod ell))
    (htri : ∀ i j, j < i → (M i j : ZMod ell) = 0) :
    ∃ (k : ℤ) (M' : Matrix (Fin c) (Fin c) ℤ),
      (∀ i j, M' i j = k * M i j) ∧
      (∀ i, (M' i i : ZMod ell) = 1) ∧
      (∀ i j, j < i → (M' i j : ZMod ell) = 0) := by
  haveI hnz : NeZero ell := ⟨(Fact.out : Nat.Prime ell).ne_zero⟩
  let k : ℤ := ((d : ZMod ell)⁻¹).val
  have hk : (k : ZMod ell) = (d : ZMod ell)⁻¹ := by
    simp [k, ZMod.natCast_zmod_val]
  refine ⟨k, fun i j => k * M i j, fun i j => rfl, ?_, ?_⟩
  · intro i
    change ((k * M i i : ℤ) : ZMod ell) = 1
    rw [Int.cast_mul, hk, hdiag, inv_mul_cancel₀ hd]
  · intro i j hij
    change ((k * M i j : ℤ) : ZMod ell) = 0
    rw [Int.cast_mul, htri i j hij, mul_zero]

end Source

/-! ### The saturation comparison over the explicit integral lattice -/

section Saturation

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The saturation comparison of
`GSTOwnerBottSupportLanding.supported_carry_iff_divider_recycles`
restated over the explicit integral lattice: for an additive read `r` on
integral lattices with `r x = m • c`, the carry `x` can be corrected into
the kernel by an `m`-multiple if and only if the divider returns `c` up to
`m`-torsion. The proof is purely additive; no rational structure exists on
either lattice. -/
theorem supported_carry_iff_divider_recycles_integral (r : A →+ B) (m : ℕ)
    (x : A) (c : B) (hr : r x = m • c) :
    (∃ e : A, r (x - m • e) = 0) ↔ ∃ e : A, m • (c - r e) = 0 := by
  simp only [map_sub, map_nsmul, hr, nsmul_sub]

end Saturation

#check @Matrix.mulVec_apply_eq_sum
#check @Matrix.mulVec_smul
#check @Matrix.smul_mulVec
#check @ZMod.natCast_zmod_val
#print axioms rational_smul_surjective
#print axioms integral_smul_not_surjective
#print axioms smul_lattice_iff
#print axioms one_add_smul_mulVec
#print axioms neumannRes_step
#print axioms neumannRes_sum
#print axioms neumannRes_dvd
#print axioms neumann_approx
#print axioms integral_source_of_budget
#print axioms unit_normalization
#print axioms supported_carry_iff_divider_recycles_integral

end GSTIntegralLatticeIndex
