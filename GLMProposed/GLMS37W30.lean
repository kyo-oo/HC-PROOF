/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W30)

Target-sensitive hypersurface cokernel data — the COKERNEL LAW of a square
linear system over ℚ.  Mathlib only; no repo imports; never compiled here.

Abstract content of D.30.  In the owner's criterion
(`research/proof-assembly/gst-intrinsic-residue-source-criterion.md` §3) the
Jacobian row `(∂_j F)_j` of the prescribed hypersurface `F = hᵀ Q h` is the
image of the generator column `h = (h_i)_i` under a square matrix `B`
(`∂_j F = Σ_i h_i B_ij`), and the decisive test is `det B ∉ J`: invertibility of a
square system whose TARGET (the Jacobian data of the prescribed `F`) is what
is sensitive.  DOT's overlap version (`gst-auto-runs/2027-01-01-1023-ist.md` §7)
reads `q_α[Z] ≠ 0 ↔ P ∉ K` for the ideal `K = (a_i, b_i)` of a decomposition
`F = Σ a_i b_i`.  Here the system is a square matrix `M` over ℚ with target `b`:

  (a) `cokernel_zero_iff_transpose_kernel` : coker `M.mulVecLin` = 0 ↔ ker of the
      transposed system `Mᵀ.mulVecLin` = 0   (rank–nullity over a field);
  (b) `solution_of_det_ne_zero`              : `M.det ≠ 0` → every target is reached;
  (c) `target_sensitive`                     : solutions are a function of `b`.

What this does NOT give.  Nothing about existence for a PRESCRIBED target
follows from (b) alone: (b) needs the square system to be invertible, and in the
geometric setting invertibility (`det B ∉ J`, equivalently the prescribed residue
`P ∉ I_P`) is exactly what the owner's criterion derives only AFTER `I_P = (J : P)`
is a complete intersection and `F ∈ I_P²`; and the prescribed target must be in
the range of the system at all (`no_solution_of_not_mem_range`), which is DOT's
hypothesis `P ∉ K`.  Producing the hypersurface / ideal data is the Hodge-strength
part (BRIEF F1) and is not touched here.

Identifier note.  Mathlib's `Matrix.vecMulLin` takes the VECTOR argument, so
`M.vecMulLin` is not a term; the transpose kernel is
`LinearMap.ker (Matrix.transpose M).mulVecLin`.  Every Mathlib name used below
occurs in a repository `.lean` file (call shapes are listed in the W30 report).
-/
import Mathlib

noncomputable section

namespace GLMS37W30

variable {n : ℕ}

/-- Over a field, `IsUnit M` is `M.det ≠ 0` (`Matrix.isUnit_iff_isUnit_det`,
`isUnit_iff_ne_zero`). -/
theorem isUnit_iff_det_ne_zero (M : Matrix (Fin n) (Fin n) ℚ) :
    IsUnit M ↔ M.det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det M).trans isUnit_iff_ne_zero

/-- The cokernel of `M.mulVecLin` is the quotient `(Fin n → ℚ) ⧸ LinearMap.range
M.mulVecLin`; it is the zero module exactly when `LinearMap.range M.mulVecLin = ⊤`,
i.e. when the system is solvable for every target. -/
theorem cokernel_zero_iff_surjective (M : Matrix (Fin n) (Fin n) ℚ) :
    LinearMap.range M.mulVecLin = ⊤ ↔ Function.Surjective M.mulVecLin :=
  LinearMap.range_eq_top

/-- (a) COKERNEL LAW, square system over ℚ: the cokernel of `M.mulVecLin` is zero
iff the kernel of the transposed system `(Matrix.transpose M).mulVecLin` is zero.
Both sides say `IsUnit M` (`Matrix.mulVec_surjective_iff_isUnit`,
`Matrix.mulVec_injective_iff_isUnit`, `Matrix.det_transpose`). -/
theorem cokernel_zero_iff_transpose_kernel (M : Matrix (Fin n) (Fin n) ℚ) :
    LinearMap.range M.mulVecLin = ⊤ ↔
      LinearMap.ker (Matrix.transpose M).mulVecLin = ⊥ := by
  rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin, Matrix.mulVec_surjective_iff_isUnit,
    LinearMap.ker_eq_bot, Matrix.coe_mulVecLin, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]

/-- The same cokernel law read through the determinant. -/
theorem cokernel_zero_iff_det_ne_zero (M : Matrix (Fin n) (Fin n) ℚ) :
    LinearMap.range M.mulVecLin = ⊤ ↔ M.det ≠ 0 := by
  rw [LinearMap.range_eq_top, Matrix.coe_mulVecLin, Matrix.mulVec_surjective_iff_isUnit,
    isUnit_iff_det_ne_zero]

/-- (b) An invertible square system reaches every target (existence; Cramer /
`Matrix.mulVec_surjective_iff_isUnit`). -/
theorem solution_of_det_ne_zero (M : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ)
    (h : M.det ≠ 0) : ∃ x, M.mulVec x = b := by
  have hU : IsUnit M := (isUnit_iff_det_ne_zero M).mpr h
  exact Matrix.mulVec_surjective_iff_isUnit.mpr hU b

/-- (b′) For an invertible square system the solution is unique, so "the solution"
is a well-defined function of the target. -/
theorem solution_unique (M : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ)
    (h : M.det ≠ 0) : ∃! x, M.mulVec x = b := by
  have hU : IsUnit M := (isUnit_iff_det_ne_zero M).mpr h
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU b
  exact ⟨x, hx, fun y hy => Matrix.mulVec_injective_iff_isUnit.mpr hU (hy.trans hx.symm)⟩

/-- (c) TARGET SENSITIVITY: the data (the solution) are a function of the
prescribed target.  Distinct targets have distinct solutions whenever solutions
exist.  No invertibility is needed for this direction; invertibility is what makes
solutions EXIST for every target, i.e. what makes the solution a total function
of the target. -/
theorem target_sensitive (M : Matrix (Fin n) (Fin n) ℚ) (b b' : Fin n → ℚ)
    (hne : b ≠ b') (x y : Fin n → ℚ) (hx : M.mulVec x = b) (hy : M.mulVec y = b') :
    x ≠ y := by
  intro hxy
  subst hxy
  exact hne (hx.trans hy.symm)

/-- A prescribed target outside the range of the system is reached by no solution.
Hence no existence statement about a prescribed target follows from invertibility
of some system unless the target lies in the range of THAT system (abstract form
of DOT's hypothesis `P ∉ K`: the residue must survive the quotient by the
supplied ideal, otherwise every supplied source is invisible to it). -/
theorem no_solution_of_not_mem_range (M : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ)
    (hb : b ∉ LinearMap.range M.mulVecLin) : ¬ ∃ x, M.mulVec x = b := by
  intro h
  obtain ⟨x, hx⟩ := h
  exact hb (LinearMap.mem_range.mpr ⟨x, show M.mulVecLin x = b from hx⟩)

end GLMS37W30

#print axioms GLMS37W30.isUnit_iff_det_ne_zero
#print axioms GLMS37W30.cokernel_zero_iff_surjective
#print axioms GLMS37W30.cokernel_zero_iff_transpose_kernel
#print axioms GLMS37W30.cokernel_zero_iff_det_ne_zero
#print axioms GLMS37W30.solution_of_det_ne_zero
#print axioms GLMS37W30.solution_unique
#print axioms GLMS37W30.target_sensitive
#print axioms GLMS37W30.no_solution_of_not_mem_range
