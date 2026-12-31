/-
GLM-PROPOSED — Wave 3, pair C.  UNCHECKED: this file has NOT been elaborated
against the pinned toolchain (Mathlib 4.33.0-rc2); it must be checked before
any use.  Mathlib-only: no HC-PROOF import.  No proof placeholders, no new
axioms, no kernel-reduction decision tactic; no target is changed.

Purpose.  The atomic route of the Quanta-Flux closure
(GSTQuantaFluxClosure.lean:181-287 at d3b23085) replaces the requested hit
    q (A (H.cycleClass p z)) ≠ 0                                   (FinalPush, :141-145)
by a two-atom reading
    q (atomRead x) * q (A (atomRead y)) ≠ q (atomRead y) * q (A (atomRead x))
                                                                   (PairSignal, :223-226)
under the purity hypothesis `pureAtoms : ∀ x, atomRead H p x ∈ U` (:278).
This file isolates the exact linear algebra of that inequality for a ℚ-vector
space `M`, a reading `q : M →ₗ[ℚ] ℚ` and a word `A : M →ₗ[ℚ] M`:

  * `pairSignal_eq_det`: the inequality is `det ≠ 0` for the 2×2 matrix of
    readings whose rows are `q` and `q ∘ A` and whose columns are the two atoms;
  * `pairSignal_eq_zero_of_scalar_on_span`: a word that is scalar (one scalar)
    on `span {u, v}` has zero signal;
  * `pairSignal_eq_zero_of_reading_zero`: an atom with `q u = q (A u) = 0`
    signals with nobody;
  * `pairSignal_zero_iff_reading_rows_dependent`: over any family of atoms all
    signals vanish iff the two reading rows are dependent;
  * sections `Q2`, `Q3`: exact counterexamples in ℚ² and ℚ³ to
    "A moves some atom off its line ⇒ some pair signals", and to the converse;
  * `pair_combination`, `combination_d_silent_of_quiet_of_signal`: the
    arithmetic of the 2-atom combination `q u • v − q v • u` used by
    `hit_of_pair` (:262-263) and `transfer_hit` (:194-201).

Everything below is GLM-PROPOSED (restatement and elementary arithmetic).
-/
import Mathlib

namespace GLMPairW3C

variable {M : Type*} [AddCommGroup M] [Module ℚ M]
variable {ι : Type*}

/-- The reading of `w` behind `PairSignal`: `R w = (q w, q (A w))`. -/
def reading (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (w : M) : Fin 2 → ℚ :=
  ![q w, q (A w)]

/-- The `PairSignal` inequality as a difference (repo form:
`q u * q (A v) ≠ q v * q (A u)`). -/
def pairSignal (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M) : ℚ :=
  q u * q (A v) - q v * q (A u)

/-- The 2×2 matrix of readings: rows `q`, `q ∘ A`; columns `u`, `v`. -/
def readingMatrix (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![q u, q v; q (A u), q (A v)]

/-- **The 2×2 determinant identity.**  The pair signal is the determinant of the
matrix of readings. -/
theorem pairSignal_eq_det (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M) :
    pairSignal q A u v = (readingMatrix q A u v).det := by
  simp only [pairSignal, readingMatrix, Matrix.det_fin_two_of]

theorem pairSignal_self (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u : M) : pairSignal q A u u = 0 := by
  simp only [pairSignal]
  ring

theorem pairSignal_swap (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M) :
    pairSignal q A v u = -pairSignal q A u v := by
  simp only [pairSignal]
  ring

/-- Degenerate reading: an atom with `q u = 0` and `q (A u) = 0` signals with
nobody (a zero column of the reading matrix). -/
theorem pairSignal_eq_zero_of_reading_zero (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M)
    (h1 : q u = 0) (h2 : q (A u) = 0) : pairSignal q A u v = 0 := by
  simp only [pairSignal, h1, h2]
  ring

/-- A nonzero signal forces a nonzero reading of each of its two atoms. -/
theorem reading_ne_zero_of_pairSignal_ne_zero (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M)
    (hsig : pairSignal q A u v ≠ 0) :
    ¬(q u = 0 ∧ q (A u) = 0) ∧ ¬(q v = 0 ∧ q (A v) = 0) := by
  refine ⟨fun ⟨h1, h2⟩ => hsig (pairSignal_eq_zero_of_reading_zero q A u v h1 h2), ?_⟩
  rintro ⟨h1, h2⟩
  have hzero := pairSignal_eq_zero_of_reading_zero q A v u h1 h2
  rw [pairSignal_swap q A u v, neg_eq_zero] at hzero
  exact hsig hzero

/-- Reading-scalar form: one scalar on the two readings already kills the signal. -/
theorem pairSignal_eq_zero_of_reading_scalar (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (c : ℚ) (u v : M)
    (h1 : q (A u) = c * q u) (h2 : q (A v) = c * q v) : pairSignal q A u v = 0 := by
  simp only [pairSignal, h1, h2]
  ring

/-- **A word that is scalar (one and the same scalar) on `span {u, v}` has zero
pair signal.** -/
theorem pairSignal_eq_zero_of_scalar_on_span (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M)
    (h : ∃ c : ℚ, ∀ w ∈ Submodule.span ℚ ({u, v} : Set M), A w = c • w) :
    pairSignal q A u v = 0 := by
  obtain ⟨c, hc⟩ := h
  exact pairSignal_eq_zero_of_reading_scalar q A c u v
    (by rw [hc u (Submodule.subset_span (by simp)), map_smul, smul_eq_mul])
    (by rw [hc v (Submodule.subset_span (by simp)), map_smul, smul_eq_mul])

/-- Collinear atoms never signal: the reading matrix has proportional columns. -/
theorem pairSignal_eq_zero_of_collinear (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (w u v : M) (a b : ℚ)
    (hu : u = a • w) (hv : v = b • w) : pairSignal q A u v = 0 := by
  simp only [pairSignal, hu, hv, map_smul, smul_eq_mul]
  ring

/-- **Reading-rank characterization.**  Over any family of atoms `u : ι → M`,
every pair signal vanishes exactly when the two reading rows `(q (u i))` and
`(q (A (u i)))` are dependent, i.e. some nonzero pair `(a, b)` kills both on
every atom. -/
theorem pairSignal_zero_iff_reading_rows_dependent (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M)
    (u : ι → M) :
    (∀ i j, pairSignal q A (u i) (u j) = 0) ↔
      ∃ a b : ℚ, (a, b) ≠ 0 ∧ ∀ i, a * q (u i) + b * q (A (u i)) = 0 := by
  constructor
  · intro h
    by_cases hq : ∃ i₀, q (u i₀) ≠ 0
    · obtain ⟨i₀, h₀⟩ := hq
      refine ⟨q (A (u i₀)) / q (u i₀), -1, ?_, ?_⟩
      · intro hz
        have := congrArg Prod.snd hz
        simp at this
      · intro i
        have h₀i : q (u i₀) * q (A (u i)) - q (u i) * q (A (u i₀)) = 0 := h i₀ i
        have hc : q (A (u i₀)) / q (u i₀) * q (u i₀) = q (A (u i₀)) := div_mul_cancel₀ _ h₀
        have key : q (u i₀) * (q (A (u i₀)) / q (u i₀) * q (u i) - q (A (u i))) = 0 := by
          linear_combination -h₀i + q (u i) * hc
        have h1 := (mul_eq_zero.mp key).resolve_left h₀
        simpa only [neg_one_mul, sub_eq_add_neg] using h1
    · push_neg at hq
      refine ⟨1, 0, ?_, fun i => by simp [hq i]⟩
      intro h
      have := congrArg Prod.fst h
      simp at this
  · rintro ⟨a, b, hab, h⟩ i j
    rcases eq_or_ne b 0 with hb | hb
    · have ha : a ≠ 0 := by
        intro ha
        exact hab (by simp [ha, hb])
      have hq0 : ∀ i, q (u i) = 0 := by
        intro i
        have hi := h i
        rw [hb, zero_mul, add_zero] at hi
        exact (mul_eq_zero.mp hi).resolve_left ha
      simp [pairSignal, hq0]
    · have hc : ∀ i, b * q (A (u i)) = -(a * q (u i)) := by
        intro i
        have hi := h i
        linear_combination hi
      have key : b * pairSignal q A (u i) (u j) = 0 := by
        simp only [pairSignal]
        linear_combination q (u i) * hc j - q (u j) * hc i
      exact (mul_eq_zero.mp key).resolve_left hb

/-- The 2-atom combination `W = q u • v − q v • u` (the cycle of `hit_of_pair`,
GSTQuantaFluxClosure.lean:262-263) is q-silent, and the reading of its image
under `A` is the pair signal. -/
theorem pair_combination (q : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) (u v : M) :
    q (q u • v - q v • u) = 0 ∧
      q (A (q u • v - q v • u)) = q u * q (A v) - q v * q (A u) := by
  refine ⟨?_, ?_⟩ <;> simp only [map_sub, map_smul, smul_eq_mul] <;> ring

/-- If the word is quiet on the combination (`A W = c • W` whenever `d W ≠ 0`),
then a nonzero signal forces `d W = 0`: the pair's `(q, d)`-readings are
proportional.  This is the arithmetic step of `transfer_hit` (:194-201). -/
theorem combination_d_silent_of_quiet_of_signal (q d : M →ₗ[ℚ] ℚ) (A : M →ₗ[ℚ] M) {u v : M}
    (hquiet : d (q u • v - q v • u) ≠ 0 →
      ∃ c : ℚ, A (q u • v - q v • u) = c • (q u • v - q v • u))
    (hsig : pairSignal q A u v ≠ 0) : d (q u • v - q v • u) = 0 := by
  by_contra hd
  obtain ⟨c, hc⟩ := hquiet hd
  apply hsig
  simp only [pairSignal]
  rw [← (pair_combination q A u v).2, hc, map_smul, (pair_combination q A u v).1, smul_zero]

/-! ## ℚ² counterexamples -/

section Q2

/-- `(x, y) ↦ (0, x)`. -/
def nilp : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  (0 : ℚ × ℚ →ₗ[ℚ] ℚ).prod (LinearMap.fst : ℚ × ℚ →ₗ[ℚ] ℚ)

/-- The `x`-coordinate reading. -/
def qx : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst

theorem nilp_apply (x y : ℚ) : nilp (x, y) = (0, x) := by
  simp [nilp]

/-- `nilp` moves the atom `(1, 0)` off its line: `nilp (1,0) = (0,1)`. -/
theorem nilp_moves_atom_off_its_line (c : ℚ) : nilp (1, 0) ≠ c • (1, 0) := by
  intro h
  have := congrArg Prod.snd h
  simp [nilp] at this

/-- … yet no pair among the atoms `(1,0)`, `(0,1)` signals for the reading `qx`:
the moved direction `(0,1)` has zero reading row `(qx (0,1), qx (nilp (0,1))) = (0, 0)`. -/
theorem nilp_no_pair_signal (u v : ℚ × ℚ) (hu : u = (1, 0) ∨ u = (0, 1))
    (hv : v = (1, 0) ∨ v = (0, 1)) : pairSignal qx nilp u v = 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    norm_num [pairSignal, nilp, qx, LinearMap.prod_apply]

/-- `(x, y) ↦ (x, 2 y)`: every atom stays on its own line … -/
def diag : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  (LinearMap.fst : ℚ × ℚ →ₗ[ℚ] ℚ).prod ((2 : ℚ) • (LinearMap.snd : ℚ × ℚ →ₗ[ℚ] ℚ))

theorem diag_atoms_stay_on_their_lines :
    diag (1, 0) = (1 : ℚ) • (1, 0) ∧ diag (0, 1) = (2 : ℚ) • (0, 1) := by
  norm_num [diag]

/-- … and still the reading `x + y` gives a nonzero signal on that same pair. -/
theorem diag_pair_signal_ne_zero :
    pairSignal (qx + LinearMap.snd : ℚ × ℚ →ₗ[ℚ] ℚ) diag (1, 0) (0, 1) = 1 := by
  norm_num [pairSignal, diag, qx, LinearMap.prod_apply, LinearMap.add_apply]

end Q2

/-! ## ℚ³ counterexample -/

section Q3

/-- `(x, y, z) ↦ (0, y, x)` on `ℚ × ℚ × ℚ`. -/
def shift3 : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ × ℚ × ℚ :=
  (0 : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ).prod
    ((LinearMap.fst.comp (LinearMap.snd : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ × ℚ)).prod
      (LinearMap.fst : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ))

theorem shift3_apply (x y z : ℚ) : shift3 (x, y, z) = (0, y, x) := by
  simp [shift3]

/-- `shift3` moves the atom `(1,0,0)` off its line: `shift3 (1,0,0) = (0,0,1)`. -/
theorem shift3_moves_atom_off_its_line (c : ℚ) : shift3 (1, 0, 0) ≠ c • (1, 0, 0) := by
  intro h
  have := congrArg (fun p : ℚ × ℚ × ℚ => p.2.2) h
  norm_num [shift3] at this

/-- … yet no pair among `(1,0,0)`, `(0,1,0)`, `(0,0,1)` signals for the reading
`x`: the reading rows are `(1,0)`, `(0,0)`, `(0,0)`. -/
theorem shift3_no_pair_signal (u v : ℚ × ℚ × ℚ)
    (hu : u = (1, 0, 0) ∨ u = (0, 1, 0) ∨ u = (0, 0, 1))
    (hv : v = (1, 0, 0) ∨ v = (0, 1, 0) ∨ v = (0, 0, 1)) :
    pairSignal (LinearMap.fst : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ) shift3 u v = 0 := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    norm_num [pairSignal, shift3, LinearMap.prod_apply]

end Q3

end GLMPairW3C
