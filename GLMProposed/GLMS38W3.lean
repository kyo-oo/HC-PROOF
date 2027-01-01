import Mathlib

/- GLM-PROPOSED — LEAN-UNCHECKED (session 038, W3)
Abstract backbone of the complementary probe on native inputs (Mathlib only).
W3-A: a read that is nonzero on one actual class sees a determining bank.
W3-B: the silence identity `r (cl B) = F (readout (r ⊗ cl c))` for
      `B = Σ i, F (single i (cl c)) • z i`, with no independence assumption.
W3-C: if all matrix units of a basis lie in a submodule S of endomorphisms
      (S = span of licensed words), then every rank-one letter lies in S. -/

namespace GLMS38W3

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- W3-A. -/
theorem sees_bank {Z : Type*} [AddCommGroup Z] [Module ℚ Z] {n : ℕ}
    (cl : Z →ₗ[ℚ] E) (z : Fin n → Z)
    (hdet : ∀ P : Submodule ℚ E, (∀ i, cl (z i) ∈ P) → LinearMap.range cl ≤ P)
    (r : E →ₗ[ℚ] ℚ) (y : Z) (hy : r (cl y) ≠ 0) : ∃ i, r (cl (z i)) ≠ 0 := by
  by_contra hzero
  push_neg at hzero
  have hle : LinearMap.range cl ≤ LinearMap.ker r :=
    hdet _ (fun i => LinearMap.mem_ker.mpr (hzero i))
  exact hy (LinearMap.mem_ker.mp (hle (LinearMap.mem_range_self cl y)))

/-- W3-B. -/
theorem silence_identity {n : ℕ} (F : (Fin n → E) →ₗ[ℚ] ℚ) (w : Fin n → E) (γ : E)
    (r : E →ₗ[ℚ] ℚ) :
    ∑ i, F (fun j => if j = i then γ else 0) * r (w i) = F (fun i => r (w i) • γ) := by
  have hvec : (fun i => r (w i) • γ) = ∑ i, r (w i) • (fun j => if j = i then γ else 0) := by
    funext j
    rw [Finset.sum_apply,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun b _ hb => by
        simp only [Pi.smul_apply, if_neg (Ne.symm hb), smul_zero]),
      Pi.smul_apply, if_pos rfl]
  rw [hvec, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

/-- W3-C. -/
theorem matrix_units_rank_one [FiniteDimensional ℚ E] {k : ℕ} (b : Module.Basis (Fin k) ℚ E)
    (S : Submodule ℚ (Module.End ℚ E))
    (hE : ∀ i j, (b.coord i).smulRight (b j) ∈ S) (r : E →ₗ[ℚ] ℚ) (y : E) :
    r.smulRight y ∈ S := by
  have hx : ∀ x : E, r x = ∑ i, b.repr x i * r (b i) := by
    intro x
    calc r x = r (∑ i, b.repr x i • b i) := by rw [b.sum_repr x]
      _ = ∑ i, b.repr x i * r (b i) := by simp only [map_sum, map_smul, smul_eq_mul]
  have key : r.smulRight y =
      ∑ j, (b.repr y j) • ∑ i, (r (b i)) • ((b.coord i).smulRight (b j)) := by
    refine LinearMap.ext (fun x => ?_)
    have step1 : ∀ j : Fin k,
        (∑ i, (r (b i)) • ((b.coord i).smulRight (b j))) x = r x • b j := by
      intro j
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, Module.Basis.coord_apply]
      rw [hx x, Finset.sum_smul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [mul_smul, mul_comm]
    calc r.smulRight y x = r x • y := by rw [LinearMap.smulRight_apply]
      _ = r x • ∑ j, b.repr y j • b j := by rw [b.sum_repr y]
      _ = ∑ j, (b.repr y j) • (r x • b j) := by
          simp only [Finset.smul_sum, ← mul_smul, mul_comm]
      _ = (∑ j, (b.repr y j) • ∑ i, (r (b i)) • ((b.coord i).smulRight (b j))) x := by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, step1]
  rw [key]
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hE i j))))

end GLMS38W3

#print axioms GLMS38W3.sees_bank
#print axioms GLMS38W3.silence_identity
#print axioms GLMS38W3.matrix_units_rank_one
