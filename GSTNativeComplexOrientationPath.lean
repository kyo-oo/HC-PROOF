import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
namespace GSTNativeComplexOrientationPath

/-- The determinant of a complex linear interpolation has finite bad
parameters. A path avoiding those parameters connects both endpoints. -/
theorem complex_det_path (P : Polynomial ℂ) (h0 : P.eval 0 ≠ 0) (h1 : P.eval 1 ≠ 0) :
    ∃ γ : Path (0:ℂ) 1, ∀ t, P.eval (γ t) ≠ 0 := by
  have hP : P ≠ 0 := by intro h; exact h0 (by simp [h])
  have hfin := Polynomial.finite_setOfPred_isRoot hP
  have hc : IsPathConnected ({z | P.IsRoot z} : Set ℂ)ᶜ :=
    hfin.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
  obtain ⟨γ,hγ⟩ := hc.joinedIn (0:ℂ) (show (0:ℂ) ∈ ({z | P.IsRoot z} : Set ℂ)ᶜ from h0)
    1 (show (1:ℂ) ∈ ({z | P.IsRoot z} : Set ℂ)ᶜ from h1)
  exact ⟨γ,fun t => hγ t⟩

open scoped Matrix

/-- Actual interpolation in the complex matrix group. This pays the
nonvanishing determinant along the entire path, not only endpoints. -/
theorem complex_matrix_path {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.det ≠ 0) :
    ∃ γ : Path (0:ℂ) 1, ∀ t,
      (1 + (γ t) • (A-1)).det ≠ 0 := by
  let P : Polynomial ℂ :=
    (1+(Polynomial.X:Polynomial ℂ) • ((A-1).map Polynomial.C)).det
  have hev (z : ℂ) : P.eval z = (1+z • (A-1)).det := by
    change (Polynomial.evalRingHom z) P = _
    unfold P
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i=j <;> simp [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,hij] <;> ring
  have h0 : P.eval 0 ≠ 0 := by rw [hev]; simp
  have h1 : P.eval 1 ≠ 0 := by rw [hev]; simp [hA]
  obtain ⟨γ,hγ⟩ := complex_det_path P h0 h1
  exact ⟨γ,fun t => hev (γ t) ▸ hγ t⟩

#print axioms complex_matrix_path
#print axioms complex_det_path
end GSTNativeComplexOrientationPath
