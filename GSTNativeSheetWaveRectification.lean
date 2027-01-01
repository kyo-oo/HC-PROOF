import GSTNativeActualTopOrientationBank
import GSTNativeRelativeSheetChain
import Mathlib.Tactic
noncomputable section
namespace GSTNativeSheetWaveRectification
open scoped BigOperators
open GSTNativeActualTopOrientationBank
variable {T E O B C : Type*} [Fintype T] [DecidableEq T]
  [Fintype E] [DecidableEq E] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C]
def weighted {M : Type*} [AddCommGroup M] [Module ℚ M]
    (a : T → ℚ) (v : T → M) : M := ∑ t, a t • v t
theorem side_sum (a : T → ℚ) (l : E → T) (seam : E → C) :
    (∑ t, a t • (∑ e, if t = l e then seam e else 0)) =
      ∑ e, a (l e) • seam e := by
  classical
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  calc
    (∑ t, a t • (if t = l e then seam e else 0)) =
        ∑ t, if t = l e then a (l e) • seam e else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases h : t = l e <;> simp [h]
    _ = _ := by simp
theorem boundary_expand (d : B →ₗ[ℚ] C) (wave : T → B)
    (l r : E → T) (seam : E → C) (start finish : T → C)
    (hcell : ∀ t, d (wave t) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t - finish t)
    (a : T → ℚ) :
    d (weighted a wave) =
      (∑ e, (a (l e) - a (r e)) • seam e) +
        weighted a start - weighted a finish := by
  classical
  unfold weighted
  simp only [map_sum, map_smul, hcell, smul_sub, smul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [side_sum a l seam, side_sum a r seam]
  simp only [sub_smul, Finset.sum_sub_distrib]
theorem boundary_if_compatible (d : B →ₗ[ℚ] C) (wave : T → B)
    (l r : E → T) (seam : E → C) (start finish : T → C)
    (hcell : ∀ t, d (wave t) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t - finish t)
    (a : T → ℚ) (ha : ∀ e, a (l e) = a (r e)) :
    d (weighted a wave) = weighted a start - weighted a finish := by
  rw [boundary_expand d wave l r seam start finish hcell a]
  simp [ha]
theorem compatible_of_boundary (d : B →ₗ[ℚ] C) (wave : T → B)
    (l r : E → T) (seam : E → C) (start finish : T → C)
    (hcell : ∀ t, d (wave t) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t - finish t)
    (coord : E → C →ₗ[ℚ] ℚ)
    (hcoord : ∀ e e', coord e (seam e') = if e' = e then 1 else 0)
    (a : T → ℚ)
    (h : d (weighted a wave) = weighted a start - weighted a finish) :
    ∀ e, a (l e) = a (r e) := by
  classical
  have hh := boundary_expand d wave l r seam start finish hcell a
  rw [h] at hh
  have hz : (∑ e, (a (l e) - a (r e)) • seam e) = 0 := by
    calc
      _ = ((∑ e, (a (l e) - a (r e)) • seam e) +
            weighted a start - weighted a finish) -
            (weighted a start - weighted a finish) := by abel
      _ = 0 := by rw [← hh, sub_self]
  intro e
  have he := congrArg (coord e) hz
  simp only [map_sum, map_smul, hcoord, smul_eq_mul, map_zero] at he
  have hf : (∑ e', (a (l e') - a (r e')) * (if e' = e then 1 else 0)) =
      a (l e) - a (r e) := by
    rw [Finset.sum_eq_single e]
    · simp
    · intro b hb hne; simp [hne]
    · simp
  rw [hf] at he
  exact sub_eq_zero.mp he
omit [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] in
theorem weight_path_eq (l r : E → T) (a : T → ℚ)
    (h : ∀ e, a (l e) = a (r e)) {x y : T}
    (p : FacetPath l r x y) : a x = a y := by
  induction p with
  | refl t => rfl
  | edge e => exact h e
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
omit [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] in
theorem compatible_iff_orbit (l r : E → T) (label : T → O) (rep : O → T)
    (hpath : ∀ t, FacetPath l r t (rep (label t)))
    (hl : ∀ e, label (l e) = label (r e)) (a : T → ℚ) :
    (∀ e, a (l e) = a (r e)) ↔ ∃ w : O → ℚ, ∀ t, a t = w (label t) := by
  constructor
  · intro h
    refine ⟨fun o => a (rep o), fun t => weight_path_eq l r a h (hpath t)⟩
  · rintro ⟨w, hw⟩ e
    rw [hw (l e), hw (r e), hl e]
theorem actual_period_conserved (d : B →ₗ[ℚ] C) (wave : T → B)
    (l r : E → T) (seam : E → C) (start finish : T → C)
    (hcell : ∀ t, d (wave t) =
      (∑ e, if t = l e then seam e else 0) -
      (∑ e, if t = r e then seam e else 0) + start t - finish t)
    (a : T → ℚ) (ha : ∀ e, a (l e) = a (r e))
    (q : C →ₗ[ℚ] ℚ) (hq : ∀ b, q (d b) = 0) :
    q (weighted a start) = q (weighted a finish) := by
  have hh := congrArg q (boundary_if_compatible d wave l r seam start finish hcell a ha)
  rw [hq, map_sub] at hh
  exact sub_eq_zero.mp hh.symm
section Contrast
variable [Fintype O] [DecidableEq O]
theorem zero_trace_contrast_witness (size value : O → ℚ) (i j : O)
    (hne : value i * size j ≠ value j * size i) :
    ∃ a : O → ℚ, (∑ o, size o * a o) = 0 ∧
      (∑ o, value o * a o) ≠ 0 := by
  classical
  let a : O → ℚ := fun o => (if o = i then size j else 0) - (if o = j then size i else 0)
  refine ⟨a, ?_, ?_⟩
  · simp only [a, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    simp [mul_comm]
  · simp only [a, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    simp [sub_ne_zero.mpr hne]
end Contrast
theorem relative_trace_zero {I : Type*} [Fintype I] (m : ℕ)
    (a : I → Fin m → ℚ) (h : ∀ i, (∑ s, a i s) = 0) :
    GSTNativeRelativeSheetChain.trace m I
      (∑ i, ∑ s, a i s • GSTNativeRelativeSheetChain.atom (i,s)) = 0 := by
  simp only [map_sum, map_smul, GSTNativeRelativeSheetChain.trace_atom]
  simp_rw [← Finset.sum_smul, h, zero_smul]
  simp
#print axioms boundary_expand
#print axioms boundary_if_compatible
#print axioms compatible_of_boundary
#print axioms compatible_iff_orbit
#print axioms actual_period_conserved
#print axioms zero_trace_contrast_witness
#print axioms relative_trace_zero
end GSTNativeSheetWaveRectification
