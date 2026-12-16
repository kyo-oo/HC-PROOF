import GSTQuadraticBlockOrbit
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! A coordinate test for the existing [2+i] GST block.
The basis is (ambient b, exceptional e, T e). This arithmetic is not
a construction of a cycle representing the exceptional seed. -/

namespace GSTWeilSeedDiscriminator

/-- Expanded determinant of the three Krylov columns for an arbitrary
seed (a,b,c), using the exact coefficients of span_of_weil_discriminator. -/
def krylovDet (a b c : ℚ) : ℚ :=
  a * ((-625*c)*(-14*b-429*c) - (-625*b+8750*c)*(b-14*c)) -
  (25*a) * (b*(-14*b-429*c) - (-625*b+8750*c)*c) +
  (625*a) * (b*(b-14*c) - (-625*c)*c)

theorem krylovDet_factor (a b c : ℚ) :
    krylovDet a b c = 1600*a*((b-7*c)^2+576*c^2) := by
  unfold krylovDet
  ring

/-- Exact seed criterion over Q, without any fixed choice of seed. -/
theorem krylovDet_ne_zero_iff (a b c : ℚ) :
    krylovDet a b c ≠ 0 ↔ a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0) := by
  rw [krylovDet_factor]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro ha
      exact h (by simp [ha])
    · by_cases hb : b = 0
      · right
        intro hc
        exact h (by simp [hb, hc])
      · exact Or.inl hb
  · rintro ⟨ha, hbc⟩
    apply mul_ne_zero (mul_ne_zero (by norm_num) ha)
    intro h
    have hc : c = 0 := by nlinarith [sq_nonneg (b-7*c), sq_nonneg c]
    have hb : b = 0 := by
      rw [hc] at h
      nlinarith [sq_nonneg b]
    rcases hbc with hbc | hbc
    · exact hbc hb
    · exact hbc hc

section AbstractSeed

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- The exceptional source need not be a preselected basis vector.
Any nonzero rational pair of its two coordinates supplies the same
two-channel span, by the exact GST quadratic recurrence. -/
theorem exceptional_pair_spans
    (T : Module.End ℚ F) (e : F) (b c : ℚ)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hbc : b ≠ 0 ∨ c ≠ 0) :
    Submodule.span ℚ ({b • e + c • T e, T (b • e + c • T e)} : Set F) =
      Submodule.span ℚ ({e, T e} : Set F) := by
  let x := b • e + c • T e
  let d : ℚ := b*b - 14*b*c + 625*c*c
  have hd : d ≠ 0 := by
    intro hz
    have hk := (krylovDet_ne_zero_iff 1 b c).mpr ⟨one_ne_zero, hbc⟩
    apply hk
    rw [krylovDet_factor]
    have hz' : (b-7*c)^2 + 576*c^2 = d := by dsimp [d]; ring
    rw [hz', hz]
    ring
  have hTx : T x = (-625*c) • e + (b-14*c) • T e := by
    simp only [x, map_add, map_smul, he]
    module
  let U := Submodule.span ℚ ({x, T x} : Set F)
  let W := Submodule.span ℚ ({e, T e} : Set F)
  have hx : x ∈ U := Submodule.subset_span (by simp)
  have htx : T x ∈ U := Submodule.subset_span (by simp)
  have heW : e ∈ W := Submodule.subset_span (by simp)
  have hteW : T e ∈ W := Submodule.subset_span (by simp)
  have heq : (b-14*c) • x - c • T x = d • e := by
    rw [hTx]
    dsimp only [x, d]
    module
  have hteq : b • T x + (625*c) • x = d • T e := by
    rw [hTx]
    dsimp only [x, d]
    module
  have heU : e ∈ U := by
    have hs : d • e ∈ U := by
      rw [← heq]
      exact U.sub_mem (U.smul_mem _ hx) (U.smul_mem _ htx)
    have ht := U.smul_mem d⁻¹ hs
    rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at ht
  have hteU : T e ∈ U := by
    have hs : d • T e ∈ U := by
      rw [← hteq]
      exact U.add_mem (U.smul_mem _ htx) (U.smul_mem _ hx)
    have ht := U.smul_mem d⁻¹ hs
    rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at ht
  change U = W
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact W.add_mem (W.smul_mem _ heW) (W.smul_mem _ hteW)
    · rw [hTx]
      exact W.add_mem (W.smul_mem _ heW) (W.smul_mem _ hteW)
  · apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact heU
    · exact hteU

/-- Coverage is independent of the exact coordinates of the exceptional
seed, provided its two coordinates do not both vanish. -/
theorem mixed_channel_cover
    (T : Module.End ℚ F) (ambient e : F) (a b c : ℚ)
    (ha : a ≠ 0) (hbc : b ≠ 0 ∨ c ≠ 0)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({ambient, e, T e} : Set F) = ⊤) :
    Submodule.span ℚ ({a • ambient, b • e + c • T e,
      T (b • e + c • T e)} : Set F) = ⊤ := by
  let x := b • e + c • T e
  have hpair := exceptional_pair_spans T e b c he hbc
  let U := Submodule.span ℚ ({a • ambient, x, T x} : Set F)
  have hxU : x ∈ U := Submodule.subset_span (by simp)
  have htxU : T x ∈ U := Submodule.subset_span (by simp)
  have hpairU : Submodule.span ℚ ({x, T x} : Set F) ≤ U := by
    apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxU
    · exact htxU
  change Submodule.span ℚ ({x, T x} : Set F) =
    Submodule.span ℚ ({e, T e} : Set F) at hpair
  rw [hpair] at hpairU
  have hambientU : ambient ∈ U := by
    have hscaled : a • ambient ∈ U := Submodule.subset_span (by simp)
    have h := U.smul_mem a⁻¹ hscaled
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h
  have hspan : Submodule.span ℚ ({ambient, e, T e} : Set F) ≤ U := by
    apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hambientU
    · exact hpairU (Submodule.subset_span (by simp))
    · exact hpairU (Submodule.subset_span (by simp))
  exact top_unique (hcover ▸ hspan)

/-- Replacement for the fixed mixed seed: any nonzero ambient coordinate
and any nonzero exceptional coordinate pair suffice. The input T and
orbit are the same ones used by the original native GST certificate. -/
theorem span_of_arbitrary_mixed_weil_seed
    (T : Module.End ℚ F) (orbit : ℕ → F)
    (ambient e : F) (a b c : ℚ)
    (horbit : ∀ n, orbit (n + 1) = T (orbit n))
    (hseed : orbit 0 = a • ambient + (b • e + c • T e))
    (ha : a ≠ 0) (hbc : b ≠ 0 ∨ c ≠ 0)
    (hambient : T ambient = (25 : ℚ) • ambient)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({ambient, e, T e} : Set F) = ⊤) :
    Submodule.span ℚ (Set.range orbit) = ⊤ := by
  let x := b • e + c • T e
  have hax : T (a • ambient) = (25 : ℚ) • (a • ambient) := by
    rw [map_smul, hambient, smul_smul, smul_smul, mul_comm a]
  have hx : T (T x) = (-14 : ℚ) • T x + (-625 : ℚ) • x := by
    simp only [x, map_add, map_smul, he]
    module
  exact GSTQuadraticBlockOrbit.span_of_weil_discriminator
    T orbit (a • ambient) x horbit hseed hax hx
      (mixed_channel_cover T ambient e a b c ha hbc he hcover)

end AbstractSeed

/-- The exact determinant of the inverse-derivative trace pairing in
a quartic monomial basis. The zero entries and anti-diagonal units follow
from Lagrange interpolation in the geometric proof. No choice of a
geometric CM source is asserted by this arithmetic lemma. -/
theorem inverseDerivativeTraceDet (u v w : ℚ) :
    Matrix.det !![0, 0, 0, 1; 0, 0, 1, u; 0, 1, u, v; 1, u, v, w] = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [Fin.succAbove]
  have hc : (Fin.castSucc (2 : Fin 3) : Fin 4) < 3 := by decide
  rw [if_pos hc]
  rfl

#print axioms inverseDerivativeTraceDet

#print axioms span_of_arbitrary_mixed_weil_seed
#print axioms mixed_channel_cover
#print axioms exceptional_pair_spans
#print axioms krylovDet_factor
#print axioms krylovDet_ne_zero_iff

end GSTWeilSeedDiscriminator
