import Mathlib

/-!
# GLM (Session 037, W22) — the pair-signal law on actual atoms

GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W22).

Abstract content of the atomic route of `GSTQuantaFluxClosure.lean:181-287`
(`read_atom`, `PairSignal`, `pair_of_hit`, `hit_of_pair`, `hit_iff_pair`), independent of
the owner's statements.  Mathlib is the only dependency.

Setting: ℚ-vector spaces `F C`, a cycle-class map `cl : C →ₗ[ℚ] F`, an honest letter `T`
(cycle operator `T.cyc`, cohomology operator `T.coh`, naturality `cl ∘ₗ T.cyc = T.coh ∘ₗ cl`),
a detector `q : F →ₗ[ℚ] ℚ` and two atoms `a b : C`.  The owner's `PairSignal` on `(a, b)`
is `M.det ≠ 0` for the 2×2 matrix `M` of readings (rows `q`, `q ∘ T.coh`; columns `cl a`, `cl b`).

* `read_atom`                  : a nonzero reading of a cycle class is a nonzero reading of an
                                 atom, provided the atoms span the image of `cl`.
* `pairDet_eq`                 : (a) `M.det = q (cl a) * q (A (cl b)) - q (cl b) * q (A (cl a))`.
* `hit_needs_a_read_atom`      : (b) a pair hit forces `q (cl a) ≠ 0 ∨ q (cl b) ≠ 0`.
* `blind_detector_never_hits`  : (c) a detector blind on all cycle classes never hits.
* `blind_never_sees_word`      : … and never sees the honest word on any cycle class.
* `pairSignal_iff_independent` : (d) `M.det ≠ 0 ↔` the two reading vectors are independent.
* `supply_is_conclusion_atoms` : (e) a supply on the atoms is a cycle read by `q`.
* `pair_hit_gives_cycle`       : a pair hit is the acceptance conclusion for `q` at the atom.
-/

namespace GLMS37W22

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-! ## 1. Honest letters (style of `GLMSingleWord.lean`, section 1) -/

/-- An *honest letter*: a cycle operator and a cohomology operator that commute with the
cycle-class map `cl` (the naturality square of a cycle-class operator pair). -/
structure HonestLetter (cl : C →ₗ[ℚ] F) where
  cyc : C →ₗ[ℚ] C
  coh : F →ₗ[ℚ] F
  natural : cl ∘ₗ cyc = coh ∘ₗ cl

/-- The word acts on a cycle class exactly as the cycle operator acts on the cycle. -/
theorem coh_apply (cl : C →ₗ[ℚ] F) (T : HonestLetter cl) (c : C) :
    T.coh (cl c) = cl (T.cyc c) := by
  simpa only [LinearMap.comp_apply] using LinearMap.congr_fun T.natural.symm c

/-- Abstract `read_atom` (`GSTQuantaFluxClosure.lean:208-219`): if every cycle class lies
in the span of the classes of a family of atoms, every nonzero reading of a cycle class
is a nonzero reading of one atom. -/
theorem read_atom (cl : C →ₗ[ℚ] F) {ι : Type*} (atom : ι → C) (f : F →ₗ[ℚ] ℚ)
    (hspan : ∀ z : C, cl z ∈ Submodule.span ℚ (Set.range (fun i => cl (atom i))))
    (z : C) (h : f (cl z) ≠ 0) : ∃ i, f (cl (atom i)) ≠ 0 := by
  by_contra hn
  have hle : Submodule.span ℚ (Set.range (fun i => cl (atom i))) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change f (cl (atom i)) = 0
    exact Classical.byContradiction fun he => hn ⟨i, he⟩
  exact h (hle (hspan z))

/-! ## 2. The pair signal as a 2×2 determinant -/

/-- The matrix of readings: rows `q` and `q ∘ A`, columns the two points `x`, `y`. -/
def readingMatrix (q : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F) (x y : F) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![q x, q y; q (A x), q (A y)]

/-- (a) **Pair-signal law.**  The determinant is the difference whose nonvanishing is the
owner's `PairSignal` (`GSTQuantaFluxClosure.lean:223-226`). -/
theorem pairDet_eq (q : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F) (x y : F) :
    (readingMatrix q A x y).det = q x * q (A y) - q y * q (A x) := by
  simp only [readingMatrix, Matrix.det_fin_two_of]

/-- Multiplying the reading matrix by coefficients is the linear combination of the two
reading vectors `(q x, q (A x))` and `(q y, q (A y))`.  (`Matrix.mulVec`, written `*ᵥ` under
`open scoped Matrix`.) -/
theorem mulVec_readingMatrix (q : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F) (x y : F) (g : Fin 2 → ℚ) :
    Matrix.mulVec (readingMatrix q A x y) g =
      g 0 • (![q x, q (A x)] : Fin 2 → ℚ) + g 1 • (![q y, q (A y)] : Fin 2 → ℚ) := by
  funext i
  fin_cases i <;>
    simp [readingMatrix, Matrix.mulVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_comm]

/-- (b) A pair hit needs an atom that the detector reads. -/
theorem hit_needs_a_read_atom (q : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F) (x y : F)
    (h : (readingMatrix q A x y).det ≠ 0) : q x ≠ 0 ∨ q y ≠ 0 := by
  by_contra hc
  have hx : q x = 0 := by by_contra hx; exact hc (Or.inl hx)
  have hy : q y = 0 := by by_contra hy; exact hc (Or.inr hy)
  refine h ?_
  simp only [pairDet_eq, hx, hy, zero_mul, sub_zero]

/-- (c) A detector that reads no cycle class never hits. -/
theorem blind_detector_never_hits (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F)
    (a b : C) (hblind : ∀ c, q (cl c) = 0) : (readingMatrix q A (cl a) (cl b)).det = 0 := by
  simp only [pairDet_eq, hblind a, hblind b, zero_mul, sub_zero]

/-- A detector blind on all cycle classes never sees the honest word on a cycle class. -/
theorem blind_never_sees_word (cl : C →ₗ[ℚ] F) (T : HonestLetter cl) (q : F →ₗ[ℚ] ℚ)
    (hblind : ∀ c, q (cl c) = 0) (c : C) : q (T.coh (cl c)) = 0 := by
  rw [coh_apply cl T, hblind]

/-- The pair signal of an honest letter reads the shifted atoms `T.cyc a`, `T.cyc b`
with the detector alone. -/
theorem pairDet_eq_shift (cl : C →ₗ[ℚ] F) (T : HonestLetter cl) (q : F →ₗ[ℚ] ℚ) (a b : C) :
    (readingMatrix q T.coh (cl a) (cl b)).det =
      q (cl a) * q (cl (T.cyc b)) - q (cl b) * q (cl (T.cyc a)) := by
  simp only [pairDet_eq, coh_apply cl T]

/-- (d) **Pair signal = independence.**  The two reading vectors are ℚ-independent iff the
determinant of the matrix they span is nonzero. -/
theorem pairSignal_iff_independent (q : F →ₗ[ℚ] ℚ) (A : F →ₗ[ℚ] F) (x y : F) :
    (readingMatrix q A x y).det ≠ 0 ↔
      LinearIndependent ℚ (![![q x, q (A x)], ![q y, q (A y)]] : Fin 2 → (Fin 2 → ℚ)) := by
  constructor
  · intro hdet
    have hunit : IsUnit (readingMatrix q A x y) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj : Function.Injective (readingMatrix q A x y).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr hunit
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hg0 : g = 0 :=
      hinj (show Matrix.mulVec (readingMatrix q A x y) g = Matrix.mulVec (readingMatrix q A x y) 0 by
        rw [mulVec_readingMatrix, Matrix.mulVec_zero]
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hg)
    intro i
    rw [hg0]
    rfl
  · intro hind hdet
    have hinj : Function.Injective (readingMatrix q A x y).mulVec := by
      intro u v huv
      have hsub : Matrix.mulVec (readingMatrix q A x y) (u - v) = 0 := by
        rw [Matrix.mulVec_sub, huv, sub_self]
      have hsum : ∑ i : Fin 2, (u - v) i •
          (![![q x, q (A x)], ![q y, q (A y)]] : Fin 2 → (Fin 2 → ℚ)) i = 0 := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← mulVec_readingMatrix]
        exact hsub
      exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hind _ hsum))
    exact absurd hdet (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj)))

/-- (e) A supply on the two atoms is a cycle read by the detector: choose that atom. -/
theorem supply_is_conclusion_atoms (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ) (a b : C)
    (h : ∃ x ∈ ({cl a, cl b} : Set F), q x ≠ 0) : ∃ c : C, q (cl c) ≠ 0 := by
  obtain ⟨x, hx, hq⟩ := h
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨a, hq⟩
  · exact ⟨b, hq⟩

/-- A pair hit of an honest letter is the acceptance conclusion for `q` at the atom: a
genuine cycle `c` with `q (cl c) ≠ 0`. -/
theorem pair_hit_gives_cycle (cl : C →ₗ[ℚ] F) (T : HonestLetter cl) (q : F →ₗ[ℚ] ℚ) (a b : C)
    (h : (readingMatrix q T.coh (cl a) (cl b)).det ≠ 0) : ∃ c : C, q (cl c) ≠ 0 := by
  rcases hit_needs_a_read_atom q T.coh (cl a) (cl b) h with hx | hy
  · exact supply_is_conclusion_atoms cl q a b ⟨_, Set.mem_insert_iff.mpr (Or.inl rfl), hx⟩
  · exact supply_is_conclusion_atoms cl q a b
      ⟨_, Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl)), hy⟩

#print axioms coh_apply
#print axioms read_atom
#print axioms pairDet_eq
#print axioms mulVec_readingMatrix
#print axioms hit_needs_a_read_atom
#print axioms blind_detector_never_hits
#print axioms blind_never_sees_word
#print axioms pairDet_eq_shift
#print axioms pairSignal_iff_independent
#print axioms supply_is_conclusion_atoms
#print axioms pair_hit_gives_cycle

end GLMS37W22
