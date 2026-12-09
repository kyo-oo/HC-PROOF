import Mathlib
import GSTCardinalTernaryGeometryReturn

open GSTCardinalTernaryGeometryReturn

namespace GSTHilbertToleranceL1

section FiniteHilbertL1
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/- The ℓ¹-widened finite Hilbert tolerance: one native rational packet within
ℓ¹-distance `1` of each basis vector already forces the complete native span.
Each sup-norm cube of radius `1/(n+1)` used by `finiteHilbertTolerance` sits
inside this ℓ¹-ball, so the hypothesis is strictly weaker: only the argmax
coefficient of the separating functional is needed, no pigeonhole. -/
theorem finiteHilbertTolerance_l1 (n : ℕ) (b : Module.Basis (Fin (n+1)) ℚ M)
    (U : Submodule ℚ M)
    (h : ∀ j, ∃ v ∈ U, ∑ i, |b.repr (b j - v) i| < 1) : U = ⊤ := by
  classical
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨ell,hell,hne⟩ := GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule U x hx
  have hne' : ∃ i, ell (b i) ≠ 0 := by
    by_contra! hh
    apply hne
    rw [← b.sum_repr x, map_sum]
    simp [hh]
  obtain ⟨i,hi⟩ := hne'
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (n+1) => |ell (b j)|) Finset.univ_nonempty
  have hj : 0 < |ell (b j)| :=
    (abs_pos.mpr hi).trans_le (hmax i (Finset.mem_univ _))
  obtain ⟨v,hv,hclose⟩ := h j
  let y := b j - v
  have hsum : ell y = ∑ k, b.repr y k * ell (b k) := by
    have he := congrArg ell (b.sum_repr y)
    rw [map_sum] at he
    simp only [map_smul,smul_eq_mul] at he
    exact he.symm
  have hy : ell y = ell (b j) := by
    simp [y,hell v hv]
  have hterm (k : Fin (n+1)) :
      |b.repr y k * ell (b k)| ≤ |b.repr y k| * |ell (b j)| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ _)) (abs_nonneg _)
  have hle : ∑ k, |b.repr y k * ell (b k)| ≤
      ∑ k, |b.repr y k| * |ell (b j)| :=
    Finset.sum_le_sum (fun k _ => hterm k)
  have hfac : ∑ k, |b.repr y k| * |ell (b j)| =
      (∑ k, |b.repr y k|) * |ell (b j)| := by
    rw [Finset.sum_mul]
  have hlt : (∑ k, |b.repr y k|) * |ell (b j)| < |ell (b j)| := by
    have h1 := mul_lt_mul_of_pos_right hclose hj
    rw [one_mul] at h1
    exact h1
  rw [hfac] at hle
  have habs := Finset.abs_sum_le_sum_abs (fun k => b.repr y k * ell (b k)) Finset.univ
  rw [← hsum,hy] at habs
  linarith

#print axioms finiteHilbertTolerance_l1

end FiniteHilbertL1
end GSTHilbertToleranceL1
