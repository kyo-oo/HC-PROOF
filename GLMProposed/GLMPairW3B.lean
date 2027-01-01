/-
GLM-PROPOSED — Wave 3, pair B.  UNCHECKED: this file has NOT been elaborated
against the pinned toolchain (Lean 4 / Mathlib 4.33.0-rc2); it must be checked
before any use.  Mathlib-only: no HC-PROOF import.  No proof placeholders, no
new axioms, no kernel-reduction decision tactic; the target
`GSTHypothesis (canonicalGenuineFamilyOf inp)` is not restated or redefined.

Purpose (report glm/W3/W3-B-escape.md §3).  GSTQuantaFluxEscape.lean:48-69
(`order_escape`) and :76-98 (`native_escape`) force an escape from an old orbit
from a SUPPLIED nonzero commutator reading `live : F (G (x 0)) ≠ G (F (x 0))`
at two SUPPLIED words `F`, `G` that commute with the old word.  This file records
the exact arithmetic behind the report, in the ℚ³ witness world of
GLMSingleWord.lean (letters `X : 1 ↦ x`, `Y : 1 ↦ y`, `X² = Y² = XY = YX = 0`),
restated here verbatim so that the file is self-contained:

* the licensed algebra `{c • 1 + a • X + b • Y}` is commutative
  (word_mul_word, commutator_eq_zero), so `live` fails for every pair of
  licensed words at the old seed (live_never);
* the old orbit of the seed `1` under `X` is `1, x, 0, 0, …`
  (oldOrbit_succ_succ) and lies in the plane `{v | v 2 = 0}`
  (proj_two_oldOrbit), while `Y 1 = y` leaves it (Y_seed_not_mem_span) — an
  escape that the commutator test cannot see, because `X` and `Y` commute
  (X_commutes_Y);
* in a two-dimensional model where a nonzero commutator reading IS available,
  the commutator vector lies inside the old span and the escaping vector is the
  raw image `G (x 0)` (commutator_reading_two_dim, commutator_vector_in_span_two_dim,
  escape_vector_two_dim);
* the abstract mechanism behind the owner's remark "if old span = A_alg … no
  order escape" (research/proof-assembly/gst-auto-runs/2026-12-31-0523-ist.md:123):
  a class-natural operator maps `range cl` into itself, so once `range cl` lies in
  the old span every licensed image of the seed lies in the old span
  (range_stable_of_natural, image_mem_of_range_le_span).
-/
import Mathlib

namespace GLMPairW3B

/-! ## 1. The ℚ³ witness world and its licensed algebra -/

section Witness

/-- The witness fibre of GLMSingleWord.lean:156 (basis `1 = e₀`, `x = e₁`, `y = e₂`). -/
abbrev Wit := Fin 3 → ℚ

/-- `X : 1 ↦ x` (GLMSingleWord.lean:159-162). -/
noncomputable def X : Wit →ₗ[ℚ] Wit where
  toFun w := ![0, w 0, 0]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

/-- `Y : 1 ↦ y` (GLMSingleWord.lean:165-168). -/
noncomputable def Y : Wit →ₗ[ℚ] Wit where
  toFun w := ![0, 0, w 0]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

/-- Licensed words `c • 1 + a • X + b • Y` (GLMSingleWord.lean:225-226). -/
noncomputable def word (c a b : ℚ) : Module.End ℚ Wit :=
  c • (1 : Module.End ℚ Wit) + (a • X + b • Y)

/-- The old seed `1 = e₀`. -/
def seed : Wit := ![1, 0, 0]

/-- The old orbit: `x 0 = seed`, `x (n+1) = X (x n)`. -/
noncomputable def oldOrbit : ℕ → Wit
  | 0 => seed
  | n + 1 => X (oldOrbit n)

theorem X_apply (w : Wit) : X w = ![0, w 0, 0] := rfl

theorem Y_apply (w : Wit) : Y w = ![0, 0, w 0] := rfl

/-- Coordinate form of a licensed word. -/
theorem word_apply (c a b : ℚ) (w : Wit) :
    word c a b w = ![c * w 0, c * w 1 + a * w 0, c * w 2 + b * w 0] := by
  funext i
  fin_cases i <;> simp [word, X_apply, Y_apply] <;> ring

/-- Closed form of the product of two licensed words (it is symmetric). -/
theorem word_mul_word (c a b c' a' b' : ℚ) (w : Wit) :
    word c a b (word c' a' b' w) =
      word (c * c') (c * a' + c' * a) (c * b' + c' * b) w := by
  simp only [word_apply]
  funext i
  fin_cases i <;> simp <;> ring

/-- Every commutator of licensed words vanishes at every vector. -/
theorem commutator_apply_eq (c a b c' a' b' : ℚ) (w : Wit) :
    word c a b (word c' a' b' w) = word c' a' b' (word c a b w) := by
  rw [word_mul_word c a b c' a' b' w, word_mul_word c' a' b' c a b w]
  have e1 : c * c' = c' * c := mul_comm _ _
  have e2 : c * a' + c' * a = c' * a + c * a' := by ring
  have e3 : c * b' + c' * b = c' * b + c * b' := by ring
  rw [e1, e2, e3]

/-- Operator form: the licensed algebra is commutative. -/
theorem commutator_eq_zero (c a b c' a' b' : ℚ) :
    word c a b * word c' a' b' = word c' a' b' * word c a b := by
  apply LinearMap.ext
  intro w
  rw [Module.End.mul_apply, Module.End.mul_apply, commutator_apply_eq c a b c' a' b' w]

/-- The supplied hypothesis `live` of GSTQuantaFluxEscape.lean:50 and :79-80
fails for every pair of licensed words at the old seed. -/
theorem live_never (c a b c' a' b' : ℚ) :
    word c a b (word c' a' b' seed) = word c' a' b' (word c a b seed) :=
  commutator_apply_eq c a b c' a' b' seed

/-! ## 2. The old orbit of `1` under `X`, and the escape the test cannot see -/

theorem X_Y_sq (w : Wit) : X (Y w) = 0 := by
  rw [Y_apply, X_apply]
  funext i
  fin_cases i <;> simp

theorem Y_X_sq (w : Wit) : Y (X w) = 0 := by
  rw [X_apply, Y_apply]
  funext i
  fin_cases i <;> simp

/-- The two letters commute, so their commutator reading is zero. -/
theorem X_commutes_Y (w : Wit) : X (Y w) = Y (X w) := by
  rw [X_Y_sq, Y_X_sq]

/-- The old orbit is `1, x, 0, 0, …`. -/
theorem oldOrbit_succ_succ (n : ℕ) : oldOrbit (n + 2) = 0 := by
  have h1 : oldOrbit (n + 2) = X (oldOrbit (n + 1)) := rfl
  have h2 : oldOrbit (n + 1) = X (oldOrbit n) := rfl
  rw [h1, h2, X_apply, X_apply]
  funext i
  fin_cases i <;> simp

/-- The whole old orbit lies in the plane `{v | v 2 = 0}`. -/
theorem proj_two_oldOrbit (n : ℕ) : oldOrbit n 2 = 0 := by
  cases n with
  | zero =>
    have h : oldOrbit 0 = seed := rfl
    rw [h]
    simp [seed]
  | succ n =>
    have h : oldOrbit (n + 1) = X (oldOrbit n) := rfl
    rw [h, X_apply]
    simp

/-- `Y` moves the old seed out of the old span: a licensed escape with zero commutator. -/
theorem Y_seed : Y seed = ![0, 0, 1] := by
  rw [Y_apply]
  simp [seed]

theorem Y_seed_not_mem_span : Y seed ∉ Submodule.span ℚ (Set.range oldOrbit) := by
  intro h
  have hle : Submodule.span ℚ (Set.range oldOrbit) ≤
      LinearMap.ker (LinearMap.proj 2 : Wit →ₗ[ℚ] ℚ) := by
    apply Submodule.span_le.2
    rintro _ ⟨n, rfl⟩
    exact LinearMap.mem_ker.2 (proj_two_oldOrbit n)
  have h2 := LinearMap.mem_ker.1 (hle h)
  rw [Y_seed] at h2
  simp at h2

/-- Consequently the old span is not the whole fibre. -/
theorem old_span_ne_top : Submodule.span ℚ (Set.range oldOrbit) ≠ ⊤ := by
  intro h
  exact Y_seed_not_mem_span (by rw [h]; exact Submodule.mem_top)

/-- The escape vector is a raw image of one licensed word at the old seed, and the
commutator reading of that word with the old word is zero. -/
theorem escape_invisible_to_commutator_test :
    X (Y seed) = Y (X seed) ∧ Y seed ∉ Submodule.span ℚ (Set.range oldOrbit) :=
  ⟨X_commutes_Y seed, Y_seed_not_mem_span⟩

end Witness

/-! ## 3. A two-dimensional model where `live` holds: the commutator vector is not the escape -/

section Secondary

abbrev Wit2 := Fin 2 → ℚ

/-- `F : w ↦ w 1 • e₁`. -/
noncomputable def F2 : Wit2 →ₗ[ℚ] Wit2 where
  toFun w := ![w 1, 0]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

/-- `G : w ↦ w 1 • e₁ + w 0 • e₂`. -/
noncomputable def G2 : Wit2 →ₗ[ℚ] Wit2 where
  toFun w := ![w 1, w 0]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

theorem commute_with_zero (U : Wit2 →ₗ[ℚ] Wit2) (a : Wit2) :
    U ((0 : Module.End ℚ Wit2) a) = (0 : Module.End ℚ Wit2) (U a) := by
  simp

theorem F2_apply (w : Wit2) : F2 w = ![w 1, 0] := rfl

theorem G2_apply (w : Wit2) : G2 w = ![w 1, w 0] := rfl

theorem G2_one : G2 (![1, 0] : Wit2) = ![0, 1] := by
  rw [G2_apply]
  simp

theorem F2_one : F2 (![1, 0] : Wit2) = 0 := by
  rw [F2_apply]
  funext i
  fin_cases i <;> simp

/-- Nonzero commutator reading at the old seed `e₁` (old word `T = 0`). -/
theorem commutator_reading_two_dim :
    F2 (G2 (![1, 0] : Wit2)) - G2 (F2 (![1, 0] : Wit2)) = ![1, 0] := by
  rw [G2_one, F2_one, F2_apply, G2_apply]
  funext i
  fin_cases i <;> simp

/-- … but the commutator VECTOR is the old seed itself, inside the old span. -/
theorem commutator_vector_in_span_two_dim : (![1, 0] : Wit2) ∈
    Submodule.span ℚ (Set.range (fun _ : ℕ => (![1, 0] : Wit2))) :=
  Submodule.subset_span ⟨0, rfl⟩

/-- … while the escaping vector is the raw image `G (e₁) = e₂`. -/
theorem escape_vector_two_dim : (![0, 1] : Wit2) ∉
    Submodule.span ℚ (Set.range (fun _ : ℕ => (![1, 0] : Wit2))) := by
  intro h
  have hle : Submodule.span ℚ (Set.range (fun _ : ℕ => (![1, 0] : Wit2))) ≤
      LinearMap.ker (LinearMap.proj 1 : Wit2 →ₗ[ℚ] ℚ) := by
    apply Submodule.span_le.2
    rintro _ ⟨n, rfl⟩
    exact LinearMap.mem_ker.2 (by simp)
  have h2 := LinearMap.mem_ker.1 (hle h)
  simp at h2

end Secondary

/-! ## 4. The abstract mechanism: class-natural operators preserve `range cl` -/

section Natural

variable {C F : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup F] [Module ℚ F]

/-- A class-natural operator (commuting square `cl ∘ S = V ∘ cl`) maps `range cl`
into itself. -/
theorem range_stable_of_natural (cl : C →ₗ[ℚ] F) (S : Module.End ℚ C)
    (V : Module.End ℚ F) (h : cl ∘ₗ S = V ∘ₗ cl) :
    ∀ y ∈ LinearMap.range cl, V y ∈ LinearMap.range cl := by
  rintro _ ⟨Z, rfl⟩
  exact ⟨S Z, LinearMap.congr_fun h Z⟩

/-- Once `range cl` lies inside the old span, every class-natural image of the old
seed lies in the old span: no licensed word escapes. -/
theorem image_mem_of_range_le_span (cl : C →ₗ[ℚ] F) (S : Module.End ℚ C)
    (V : Module.End ℚ F) (h : cl ∘ₗ S = V ∘ₗ cl) (Z : C) (x : ℕ → F)
    (hle : LinearMap.range cl ≤ Submodule.span ℚ (Set.range x)) :
    V (cl Z) ∈ Submodule.span ℚ (Set.range x) :=
  hle (range_stable_of_natural cl S V h (cl Z) ⟨Z, rfl⟩)

end Natural

#print axioms word_mul_word
#print axioms commutator_eq_zero
#print axioms live_never
#print axioms Y_seed_not_mem_span
#print axioms commutator_reading_two_dim
#print axioms escape_vector_two_dim
#print axioms G2_one
#print axioms range_stable_of_natural
#print axioms image_mem_of_range_le_span

end GLMPairW3B
