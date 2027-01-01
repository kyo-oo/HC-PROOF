import Mathlib.Tactic
namespace GSTNativePencilMixedSeam
open scoped BigOperators
variable {I C : Type*} [Fintype I] [AddCommGroup C]
def seam (μ : I → C →+ C) (y : I → C) : C := ∑ i, (μ i (y i) - y i)
def coneD (d : C →+ C) (μ : I → C →+ C) (z : C × (I → C)) : C × (I → C) :=
  (d z.1 + seam μ z.2, fun i => -d (z.2 i))
theorem coneD_sq (d : C →+ C) (μ : I → C →+ C)
    (hd : ∀ x, d (d x) = 0) (hm : ∀ i x, d (μ i x) = μ i (d x)) (z : C × (I → C)) :
    coneD d μ (coneD d μ z) = 0 := by
  apply Prod.ext
  · change d (d z.1 + seam μ z.2) + seam μ (fun i => -d (z.2 i)) = 0
    rw [map_add, hd, zero_add]
    unfold seam
    simp only [map_sum, map_sub, hm, map_neg, neg_sub_neg]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    abel
  · funext i
    change -d (-d (z.2 i)) = 0
    simp [hd]
def corrected (μ : I → C →+ C) (r : I → C →+ ℚ) (h : C →+ ℚ) (i : I) (y : C) : ℚ :=
  r i y - h (μ i y - y)
def mixedPair (μ : I → C →+ C) (r : I → C →+ ℚ) (h : C →+ ℚ) (y : I → C) : ℚ :=
  ∑ i, corrected μ r h i (y i)
theorem corrected_closed (d : C →+ C) (μ : I → C →+ C) (r0 h : C →+ ℚ) (r : I → C →+ ℚ)
    (hm : ∀ i x, d (μ i x) = μ i (d x))
    (hr0 : ∀ x, r0 x = h (d x)) (hr : ∀ i x, r i (d x) = r0 (μ i x - x)) (i : I) (x : C) :
    corrected μ r h i (d x) = 0 := by
  unfold corrected
  have hs : d (μ i x - x) = μ i (d x) - d x := by rw [map_sub,hm]
  rw [hr,hr0,hs,sub_self]
theorem mixed_exact (d : C →+ C) (μ : I → C →+ C) (r0 h : C →+ ℚ) (r : I → C →+ ℚ)
    (hr0 : ∀ x, r0 x = h (d x)) (x : C) (y : I → C)
    (hcycle : d x + seam μ y = 0) :
    r0 x + (∑ i, r i (y i)) = mixedPair μ r h y := by
  have hx : d x = -seam μ y := by
    calc
      d x = (d x + seam μ y) - seam μ y := by abel
      _ = -seam μ y := by rw [hcycle,zero_sub]
  unfold mixedPair corrected
  rw [hr0, hx, map_neg, Finset.sum_sub_distrib]
  unfold seam
  rw [map_sum]
  ring
theorem primitive_choice (d : C →+ C) (μ : I → C →+ C) (r0 h h' : C →+ ℚ) (r : I → C →+ ℚ)
    (ha : ∀ x, r0 x = h (d x)) (hb : ∀ x, r0 x = h' (d x))
    (x : C) (y : I → C) (hc : d x + seam μ y = 0) :
    mixedPair μ r h y = mixedPair μ r h' y := by
  rw [← mixed_exact d μ r0 h r ha x y hc, ← mixed_exact d μ r0 h' r hb x y hc]
theorem mixed_read_nonzero (d : C →+ C) (μ : I → C →+ C) (r0 h : C →+ ℚ) (r : I → C →+ ℚ)
    (hr0 : ∀ x, r0 x = h (d x)) (x : C) (y : I → C) (hc : d x + seam μ y = 0)
    (hread : r0 x + (∑ i, r i (y i)) ≠ 0) : ∃ i, corrected μ r h i (y i) ≠ 0 := by
  by_contra! hz
  apply hread
  rw [mixed_exact d μ r0 h r hr0 x y hc]
  simp [mixedPair,hz]
end GSTNativePencilMixedSeam
