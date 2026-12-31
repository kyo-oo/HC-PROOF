import Mathlib

/-!
# GLM (Session 036) — the single-word obligation, made exact

GLM-proposed laws, abstract, independent of the owner's statements.
Mathlib is the only dependency.

* `GLMSingleWord.hodgeOrbit_mem_range` : an honest letter's Hodge orbit never leaves
  `range cl` (the naturality square of a cycle-class operator pair).
* `GLMSingleWord.le_range_of_cyclic`    : a cyclic honest orbit forces any fibre it spans
  into `range cl` — for honest letters, spanning IS the Hodge statement.
* `GLMSingleWord.pow_mem_of_sub_sq`     : a word `W` with `(W - c•1)^2 = 0` has Krylov span
  of rank at most two.
* `GLMSingleWord.witness_not_cyclic`    : a world where every basis target has an honest
  (word, seed), the Hodge statement holds, and NO single word is cyclic. The common-word
  obligation is strictly stronger than "a cycle for each target".
* `GLMSingleWord.blind_subtraction`     : a read blind to the whole native image cannot see
  subtraction of old packets.
-/

set_option maxHeartbeats 400000

namespace GLMSingleWord

universe u v

/-! ## 1. Honest letters -/

section Honest

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- An *honest letter*: a cycle operator and a cohomology operator that commute with the
cycle-class map `cl` (the naturality square of a cycle-class operator pair). -/
structure HonestLetter (cl : C →ₗ[ℚ] F) where
  cyc : C →ₗ[ℚ] C
  coh : F →ₗ[ℚ] F
  natural : cl ∘ₗ cyc = coh ∘ₗ cl

variable (cl : C →ₗ[ℚ] F) (T : HonestLetter cl)

/-- The native orbit of a seed cycle. -/
def nativeOrbit (z : C) : ℕ → C
  | 0 => z
  | n + 1 => T.cyc (nativeOrbit z n)

/-- The Hodge orbit of the seed's class. -/
def hodgeOrbit (z : C) : ℕ → F
  | 0 => cl z
  | n + 1 => T.coh (hodgeOrbit z n)

theorem hodgeOrbit_eq (z : C) (n : ℕ) :
    hodgeOrbit cl T z n = cl (nativeOrbit cl T z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [hodgeOrbit, nativeOrbit, ih]
      exact (LinearMap.congr_fun T.natural (nativeOrbit cl T z n)).symm

/-- Every Hodge-orbit term is a cycle class. -/
theorem hodgeOrbit_mem_range (z : C) (n : ℕ) :
    hodgeOrbit cl T z n ∈ LinearMap.range cl :=
  ⟨nativeOrbit cl T z n, hodgeOrbit_eq cl T z n⟩

/-- The whole orbit span lies in the algebraic part. -/
theorem span_orbit_le_range (z : C) :
    Submodule.span ℚ (Set.range (hodgeOrbit cl T z)) ≤ LinearMap.range cl :=
  Submodule.span_le.2 (Set.range_subset.2 (hodgeOrbit_mem_range cl T z))

/-- For honest letters a spanning orbit at a seed forces every class of the spanned fibre
to be a cycle class: spanning is the Hodge statement at that weight. -/
theorem le_range_of_cyclic (z : C) (Fib : Submodule ℚ F)
    (hspan : Fib ≤ Submodule.span ℚ (Set.range (hodgeOrbit cl T z))) :
    Fib ≤ LinearMap.range cl :=
  hspan.trans (span_orbit_le_range cl T z)

/-- A cyclic honest orbit makes the cycle-class map surjective. -/
theorem range_eq_top_of_cyclic (z : C)
    (h : Submodule.span ℚ (Set.range (hodgeOrbit cl T z)) = ⊤) :
    LinearMap.range cl = ⊤ :=
  top_le_iff.1 (h ▸ span_orbit_le_range cl T z)

end Honest

/-! ## 2. Nilpotent words have small Krylov spans -/

section Krylov

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- If `K` contains `z` and is `W`-invariant, it contains the whole orbit. -/
theorem pow_apply_mem_of_invariant (W : Module.End ℚ F) (K : Submodule ℚ F) (z : F)
    (hz : z ∈ K) (hinv : ∀ w ∈ K, W w ∈ K) (n : ℕ) : (W ^ n) z ∈ K := by
  induction n with
  | zero => simpa using hz
  | succ n ih => simpa [pow_succ', Module.End.mul_apply] using hinv _ ih

/-- A word with `(W - c•1)^2 = 0` satisfies `W^2 = 2c•W - c^2•1`. -/
theorem sq_of_sub_sq_eq_zero (W : Module.End ℚ F) (c : ℚ)
    (h : (W - c • (1 : Module.End ℚ F)) ^ 2 = 0) :
    W ^ 2 = 2 * c • W - (c * c) • (1 : Module.End ℚ F) := by
  have h' := h
  rw [sub_sq] at h'
  simp only [smul_mul_assoc, mul_smul_assoc, smul_smul, mul_one, one_mul,
    smul_eq_mul] at h'
  rw [pow_two]
  module

/-- The Krylov span of a word with `(W - c•1)^2 = 0` has rank at most two. -/
theorem pow_mem_of_sub_sq (W : Module.End ℚ F) (c : ℚ)
    (h : (W - c • (1 : Module.End ℚ F)) ^ 2 = 0) (z : F) (n : ℕ) :
    (W ^ n) z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
  have hW2 := sq_of_sub_sq_eq_zero W c h
  have hz : z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    have := Submodule.subset_span (s := Set.range (![z, W z] : Fin 2 → F))
      (Set.mem_range_self 0)
    rwa [Matrix.cons_val_zero] at this
  have hWz : W z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    have := Submodule.subset_span (s := Set.range (![z, W z] : Fin 2 → F))
      (Set.mem_range_self 1)
    rwa [Matrix.cons_val_one, Matrix.cons_val_zero] at this
  have hWWz : W (W z) ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    have h2 : (W ^ 2) z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
      rw [hW2]
      simp only [Module.End.sub_apply, Module.End.smul_apply, Module.End.one_apply]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hWz) (Submodule.smul_mem _ _ hz)
    simpa [Module.End.mul_apply] using h2
  apply pow_apply_mem_of_invariant W _ z hz
  intro w hw
  refine Submodule.span_induction hw ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rcases hv with ⟨i, rfl⟩
    fin_cases i
    · exact hz
    · exact hWz
  · simp
  · intro a b _ _; exact Submodule.add_mem _ ‹_› ‹_›
  · intro a _ _; exact Submodule.smul_mem _ _ ‹_›

end Krylov

/-! ## 3. The witness world: Hodge holds, every target has a word, no single word is cyclic -/

section Witness

open Matrix

/-- The witness fibre: basis `1 = e₀`, `x = e₁`, `y = e₂`. -/
abbrev Wit := Fin 3 → ℚ

/-- `X : 1 ↦ x`, `Y : 1 ↦ y` as single-entry matrices. -/
noncomputable def Xm : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single 1 0 1
noncomputable def Ym : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single 2 0 1

noncomputable def X : Module.End ℚ Wit := Matrix.toLin' Xm
noncomputable def Y : Module.End ℚ Wit := Matrix.toLin' Ym

/-- The honest letters at this world: the cycle-class map is the identity. -/
noncomputable def XL : HonestLetter (LinearMap.id : Wit →ₗ[ℚ] Wit) where
  cyc := X
  coh := X
  natural := by ext w; rfl

noncomputable def YL : HonestLetter (LinearMap.id : Wit →ₗ[ℚ] Wit) where
  cyc := Y
  coh := Y
  natural := by ext w; rfl

theorem X_mul_X : X * X = 0 := by
  ext w
  simp only [Module.End.mul_apply, Module.End.zero_apply, X]
  rw [← Matrix.toLin'_mul]
  simp [Xm, Matrix.single_mul_single, Matrix.toLin'_apply]

theorem Y_mul_Y : Y * Y = 0 := by
  ext w
  simp only [Module.End.mul_apply, Module.End.zero_apply, Y]
  rw [← Matrix.toLin'_mul]
  simp [Ym, Matrix.single_mul_single, Matrix.toLin'_apply]

theorem X_mul_Y : X * Y = 0 := by
  ext w
  simp only [Module.End.mul_apply, Module.End.zero_apply, X, Y]
  rw [← Matrix.toLin'_mul]
  simp [Xm, Ym, Matrix.single_mul_single, Matrix.toLin'_apply]

theorem Y_mul_X : Y * X = 0 := by
  ext w
  simp only [Module.End.mul_apply, Module.End.zero_apply, X, Y]
  rw [← Matrix.toLin'_mul]
  simp [Xm, Ym, Matrix.single_mul_single, Matrix.toLin'_apply]

theorem one_apply_X : X (Pi.single 0 1) = Pi.single 1 1 := by
  simp [X, Xm, Matrix.toLin'_apply, Matrix.mulVec, Matrix.dotProduct, Matrix.single_apply,
    Pi.single_apply, Fin.sum_univ_three]

theorem one_apply_Y : Y (Pi.single 0 1) = Pi.single 2 1 := by
  simp [Y, Ym, Matrix.toLin'_apply, Matrix.mulVec, Matrix.dotProduct, Matrix.single_apply,
    Pi.single_apply, Fin.sum_univ_three]

/-- A word: any ℚ-combination of the two letters and the identity. -/
noncomputable def word (c a b : ℚ) : Module.End ℚ Wit :=
  c • (1 : Module.End ℚ Wit) + a • X + b • Y

theorem word_sub_sq (c a b : ℚ) :
    (word c a b - c • (1 : Module.End ℚ Wit)) ^ 2 = 0 := by
  have hXX : (a • X) * (a • X) = 0 := by
    rw [smul_mul_assoc, mul_smul_assoc, smul_smul, X_mul_X, smul_zero]
  have hYY : (b • Y) * (b • Y) = 0 := by
    rw [smul_mul_assoc, mul_smul_assoc, smul_smul, Y_mul_Y, smul_zero]
  have hXY : (a • X) * (b • Y) = 0 := by
    rw [smul_mul_assoc, mul_smul_assoc, smul_smul, X_mul_Y, smul_zero]
  have hYX : (b • Y) * (a • X) = 0 := by
    rw [smul_mul_assoc, mul_smul_assoc, smul_smul, Y_mul_X, smul_zero]
  have h : (a • X + b • Y) * (a • X + b • Y) = 0 := by
    rw [add_mul, mul_add, mul_add, hXX, hXY, hYX, hYY]
    simp
  have hsub : word c a b - c • (1 : Module.End ℚ Wit) = a • X + b • Y := by
    simp [word]
  rw [hsub]
  simpa only [sq] using h

/-- **The obstruction.** At the witness world no word has a cyclic orbit, although every
basis target is reached by an honest (word, seed). -/
theorem witness_not_cyclic (c a b : ℚ) (z : Wit) :
    Submodule.span ℚ (Set.range (fun n => ((word c a b) ^ n) z)) ≠ ⊤ := by
  intro htop
  have hle : Submodule.span ℚ (Set.range (![z, word c a b z] : Fin 2 → Wit)) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← htop]
    refine Submodule.span_le.2 (Set.range_subset.2 ?_)
    intro n
    exact pow_mem_of_sub_sq _ c (word_sub_sq c a b) z n
  have h1 := Submodule.finrank_span_le ℚ.1 (![z, word c a b z] : Fin 2 → Wit)
  rw [hle, Submodule.finrank_top, Module.finrank_fin_fun] at h1
  simp only [Fintype.card_fin] at h1
  omega

/-- Every basis target of the witness world is reached by an honest (word, seed). -/
theorem target_x : (word 0 1 0) (Pi.single 0 1) = Pi.single 1 1 := one_apply_X

theorem target_y : (word 0 0 1) (Pi.single 0 1) = Pi.single 2 1 := one_apply_Y

/-- At the witness world the Hodge statement holds: every class is a cycle class. -/
theorem witness_hodge : LinearMap.range (LinearMap.id : Wit →ₗ[ℚ] Wit) = ⊤ :=
  LinearMap.range_id

end Witness

/-! ## 4. Blind reads -/

section Blind

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- A read blind to the whole native image sees no change when old packets are subtracted. -/
theorem blind_subtraction (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F) (α : F) (Z : C)
    (hblind : ∀ W : C, q (cl W) = 0) : q (α - cl Z) = q α := by
  rw [map_sub, hblind, sub_zero]

/-- Two pulses differing only by sign are separated by `q` exactly when `q` already sees
the packet: arithmetic separation of signs is not geometric separation. -/
theorem sign_separation_iff (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F) (Z : C) :
    q (cl Z) = q (cl (-Z)) ↔ q (cl Z) = 0 := by
  rw [map_neg, map_neg]
  constructor
  · intro h
    have h2 : (2 : ℚ) * q (cl Z) = 0 := by linarith
    linarith
  · intro h
    rw [h, neg_zero]

end Blind

#print axioms hodgeOrbit_mem_range
#print axioms le_range_of_cyclic
#print axioms range_eq_top_of_cyclic
#print axioms pow_mem_of_sub_sq
#print axioms witness_not_cyclic
#print axioms witness_hodge
#print axioms blind_subtraction
#print axioms sign_separation_iff

end GLMSingleWord
