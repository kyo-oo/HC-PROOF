/-
GLM-PROPOSED — LEAN-UNCHECKED (session 038, W9)
GLMS38W09.lean — the strongest explicit probe, abstractly but exactly: the P¹×P¹ computation.
Self-contained: `import Mathlib` only (Mathlib v4.33.0-rc2). Written WITHOUT a Lean toolchain:
never compiled. Label: LEAN-UNCHECKED. No placeholders, no `native_decide`, no new axiom.
Model (W5 §1, §4; W6 §4): `E := Fin 2 → ℚ` is the weight-2 chart of `P¹×P¹`; `h = ![1,0]` is the
class `H`, `v = ![0,1]` the class `V` (`![a,b]` is the class `a • H + b • V`). The four graph
carriers of W3/W5/W6 act by the matrix units `unit i j := smulRight (proj j) (e i)`, `e 0 = h`,
`e 1 = v`. W5's read `r = ⟨·, V⟩` reads the H-coefficient, i.e. `LinearMap.proj 0` (so `r (cl B) =
−1`, W5 §1 (4)); `B := v − h`, `c := h`. The cancellation law of W8 §3 closes the file.
-/
import Mathlib
namespace GLMS38W09
/-- The weight-2 chart of `P¹×P¹` in the basis `(H, V)`. -/
abbrev E := Fin 2 → ℚ
/-- The class `H` (W5: `[P¹×{s}]`); also the output class `cl c`. -/
def h : E := ![1, 0]
/-- The class `V` (W5: `[{t}×P¹]`). -/
def v : E := ![0, 1]
/-- The basis `(e 0, e 1) = (h, v)`. -/
def e : Fin 2 → E := ![h, v]
theorem e_zero : e 0 = h := rfl
theorem e_one : e 1 = v := rfl
theorem h_zero : h 0 = 1 := rfl
theorem h_one : h 1 = 0 := rfl
theorem v_zero : v 0 = 0 := rfl
theorem v_one : v 1 = 1 := rfl
#print axioms GLMS38W09.e_zero
#print axioms GLMS38W09.e_one
#print axioms GLMS38W09.h_zero
#print axioms GLMS38W09.h_one
#print axioms GLMS38W09.v_zero
#print axioms GLMS38W09.v_one
/-- **Every class is `x 0 • H + x 1 • V`.** -/
theorem decomp (x : E) : x 0 • e 0 + x 1 • e 1 = x := by
  funext i
  fin_cases i <;>
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e_zero, e_one, h_zero, h_one, v_zero, v_one]
theorem decomp' (x : E) : ∑ i, x i • e i = x := by
  rw [Fin.sum_univ_two]
  exact decomp x
/-- **Every operator is determined by its values on the basis** (linearity + `decomp`). -/
theorem apply_decomp (T : E →ₗ[ℚ] E) (x : E) : T x = x 0 • T (e 0) + x 1 • T (e 1) := by
  calc T x = T (x 0 • e 0 + x 1 • e 1) := by rw [decomp x]
    _ = _ := by rw [map_add, map_smul, map_smul]
#print axioms GLMS38W09.decomp
#print axioms GLMS38W09.decomp'
#print axioms GLMS38W09.apply_decomp
/-! ### (1) The probe read on `B = v − h` -/
/-- **The complementary read.** `r = ⟨·, V⟩` reads the class `V − H` of W5's `B` as `−1`. -/
theorem probe_read_B : (LinearMap.proj 0 : E →ₗ[ℚ] ℚ) (v - h) = -1 := by
  simp [LinearMap.proj_apply, Pi.sub_apply, h_zero, h_one, v_zero, v_one]
/-- The other coordinate read `⟨·, H⟩` sees `B` too (it reads the V-coefficient). -/
theorem probe_read_B_H : (LinearMap.proj 1 : E →ₗ[ℚ] ℚ) (v - h) = 1 := by
  simp [LinearMap.proj_apply, Pi.sub_apply, h_zero, h_one, v_zero, v_one]
theorem h_ne_zero : h ≠ 0 := by
  intro hc
  have hr : (LinearMap.proj 0 : E →ₗ[ℚ] ℚ) h = 0 := by rw [hc, map_zero]
  simp [LinearMap.proj_apply, h_zero] at hr
theorem B_ne_zero : v - h ≠ 0 := by
  intro hc
  have hr := probe_read_B
  rw [hc, map_zero] at hr
  norm_num at hr
#print axioms GLMS38W09.probe_read_B
#print axioms GLMS38W09.probe_read_B_H
#print axioms GLMS38W09.h_ne_zero
#print axioms GLMS38W09.B_ne_zero
/-- The four carrier actions (matrix units `(e j)^* ⊗ e i`). -/
def unit (i j : Fin 2) : Module.End ℚ E := LinearMap.smulRight (LinearMap.proj j) (e i)
/-- Each unit IS the scalar word of its read `proj j` and its output `e i` (W00 `scalarWord_apply`). -/
theorem unit_apply (i j : Fin 2) (x : E) : unit i j x = ((LinearMap.proj j : E →ₗ[ℚ] ℚ) x) • e i :=
  LinearMap.smulRight_apply _ _ _
#print axioms GLMS38W09.unit_apply
/-! ### (2) Every operator is a combination of the four carrier actions -/
theorem sum_unit_apply (a : Fin 2 → Fin 2 → ℚ) (x : E) :
    (∑ i, ∑ j, a i j • unit i j) x = ∑ i, ∑ j, a i j • (x j • e i) := by
  simp [LinearMap.sum_apply, LinearMap.smul_apply, unit_apply, LinearMap.proj_apply]
/-- On the basis, the combination reads off the `k`-th column of `a`. -/
theorem sum_unit_basis (a : Fin 2 → Fin 2 → ℚ) (k : Fin 2) :
    (∑ i, ∑ j, a i j • unit i j) (e k) = ∑ i, a i k • e i := by
  rw [sum_unit_apply]
  fin_cases k <;>
    simp [Fin.sum_univ_two, e_zero, e_one, h_zero, h_one, v_zero, v_one, one_smul, zero_smul]
/-- **Every ℚ-linear operator on the chart is a ℚ-combination of the four carrier actions**, with
coefficients the matrix entries `a i j = T (e j) i` of `T` in the basis `(h, v)`. -/
theorem matrix_units_generate (T : Module.End ℚ E) :
    ∃ a : Fin 2 → Fin 2 → ℚ, T = ∑ i, ∑ j, a i j • unit i j := by
  refine ⟨fun i j => T (e j) i, ?_⟩
  show T = ∑ i, ∑ j, T (e j) i • unit i j
  refine LinearMap.ext (fun x => ?_)
  rw [← decomp x]
  simp only [map_add, map_smul]
  have k0 : (∑ i, ∑ j, T (e j) i • unit i j) (e 0) = T (e 0) := by
    rw [sum_unit_basis]
    exact decomp' (T (e 0))
  have k1 : (∑ i, ∑ j, T (e j) i • unit i j) (e 1) = T (e 1) := by
    rw [sum_unit_basis]
    exact decomp' (T (e 1))
  rw [k0, k1]
/-- **Every rank-one operator is a combination of carrier actions** — the abstract content of
"every read is realized on P¹×P¹" (W6 §4). -/
theorem rank_one_is_combination (r : E →ₗ[ℚ] ℚ) (w : E) :
    ∃ a : Fin 2 → Fin 2 → ℚ, LinearMap.smulRight r w = ∑ i, ∑ j, a i j • unit i j :=
  matrix_units_generate _
/-- The explicit coefficients of a rank-one operator: `a i j = r (e j) * w i`. -/
theorem rank_one_formula (r : E →ₗ[ℚ] ℚ) (w : E) :
    LinearMap.smulRight r w = ∑ i, ∑ j, (r (e j) * w i) • unit i j := by
  refine LinearMap.ext (fun x => ?_)
  rw [sum_unit_apply, LinearMap.smulRight_apply]
  have hx : r x = ∑ j, x j • r (e j) := by
    calc r x = r (∑ j, x j • e j) := by rw [decomp' x]
      _ = ∑ j, x j • r (e j) := by simp only [map_sum, map_smul]
  calc r x • w = r x • ∑ i, w i • e i := by rw [decomp' w]
    _ = ∑ i, r x • (w i • e i) := by simp only [Finset.smul_sum]
    _ = ∑ i, ∑ j, (x j • r (e j)) • (w i • e i) := by
          rw [hx]
          simp only [Finset.sum_smul]
    _ = ∑ i, ∑ j, (r (e j) * w i) • (x j • e i) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          calc (x j • r (e j)) • (w i • e i) = (x j * r (e j)) • (w i • e i) :=
                by rw [smul_eq_mul x j (r (e j))]
            _ = ((x j * r (e j)) * w i) • e i := by
                rw [← smul_assoc, smul_eq_mul (x j * r (e j)) (w i)]
            _ = (r (e j) * w i * x j) • e i := by simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = (r (e j) * w i) • (x j • e i) := mul_smul _ _ _
#print axioms GLMS38W09.sum_unit_apply
#print axioms GLMS38W09.sum_unit_basis
#print axioms GLMS38W09.matrix_units_generate
#print axioms GLMS38W09.rank_one_is_combination
#print axioms GLMS38W09.rank_one_formula
/-! ### (4) The assembly instance -/
/-- **The word `r ⊗ h` reads `B` with nonzero output** for every read that sees `B`. -/
theorem smulRight_h_B_ne_zero (r : E →ₗ[ℚ] ℚ) (hr : r (v - h) ≠ 0) :
    LinearMap.smulRight r h (v - h) ≠ 0 := by
  rw [LinearMap.smulRight_apply]
  exact smul_ne_zero hr h_ne_zero
/-- The probe word `r ⊗ cl c` (`r = ⟨·, V⟩`, `cl c = H`) evaluated on `cl B = V − H`. -/
theorem probeWord_B : LinearMap.smulRight (LinearMap.proj 0 : E →ₗ[ℚ] ℚ) h (v - h) = -1 • h := by
  rw [LinearMap.smulRight_apply, probe_read_B]
theorem probeWord_B_ne_zero : LinearMap.smulRight (LinearMap.proj 0 : E →ₗ[ℚ] ℚ) h (v - h) ≠ 0 :=
  smulRight_h_B_ne_zero _ (by rw [probe_read_B]; norm_num)
/-- Same for the other coordinate read `⟨·, H⟩` (W6's `v* ⊗ h`, the letter of graph (ii)). -/
theorem probeWord_H_ne_zero : LinearMap.smulRight (LinearMap.proj 1 : E →ₗ[ℚ] ℚ) h (v - h) ≠ 0 :=
  smulRight_h_B_ne_zero _ (by rw [probe_read_B_H]; norm_num)
#print axioms GLMS38W09.smulRight_h_B_ne_zero
#print axioms GLMS38W09.probeWord_B
#print axioms GLMS38W09.probeWord_B_ne_zero
#print axioms GLMS38W09.probeWord_H_ne_zero
/-! ### (5) The cancellation law of W8 §3 on the weight-2 chart of `(P¹)⁴` -/
/-- A coordinate read `x ↦ Σ i, c i * x i`. -/
def coordRead (c : Fin 3 → ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := ∑ i, c i • LinearMap.proj i
theorem coordRead_apply (c : Fin 3 → ℚ) (x : Fin 3 → ℚ) :
    coordRead c x = ∑ i, c i * x i := by
  simp [coordRead, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
/-- Coordinates in the basis `(h₁h₄, h₁h₂, h₁h₃)`: `cl Z₁ = h₁h₄`, `cl Z₂ = h₁h₂ + h₁h₃`. -/
def Z1 : Fin 3 → ℚ := ![1, 0, 0]
def Z2 : Fin 3 → ℚ := ![0, 1, 1]
/-- The polarization read `r = ⟨·, h²⟩` of W8 §3: `2` on every basis class. -/
def readR : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := coordRead ![2, 2, 2]
/-- The detector `q = ⟨·, h₂h₃ − h₂h₄⟩` of W8 §3: `1, 0, −1` on the basis. -/
def readQ : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := coordRead ![1, 0, -1]
theorem readR_Z1 : readR Z1 = 2 := by norm_num [readR, coordRead_apply, Z1, Fin.sum_univ_three]
theorem readR_Z2 : readR Z2 = 4 := by norm_num [readR, coordRead_apply, Z2, Fin.sum_univ_three]
theorem readQ_Z1 : readQ Z1 = 1 := by norm_num [readQ, coordRead_apply, Z1, Fin.sum_univ_three]
theorem readQ_Z2 : readQ Z2 = -1 := by norm_num [readQ, coordRead_apply, Z2, Fin.sum_univ_three]
/-- **Cancellation is between components:** `q` kills the ambient cut `Z₁ + Z₂` … -/
theorem readQ_Z : readQ (Z1 + Z2) = 0 := by
  rw [map_add, readQ_Z1, readQ_Z2]
  norm_num
/-- … while the component `B = Z₁` alone is seen by `q` … -/
theorem readQ_Z1_ne_zero : readQ Z1 ≠ 0 := by
  rw [readQ_Z1]
  norm_num
/-- … and by the polarization read `r`, fixed before the components are known. -/
theorem readR_Z1_ne_zero : readR Z1 ≠ 0 := by
  rw [readR_Z1]
  norm_num
#print axioms GLMS38W09.coordRead_apply
#print axioms GLMS38W09.readR_Z1
#print axioms GLMS38W09.readR_Z2
#print axioms GLMS38W09.readQ_Z1
#print axioms GLMS38W09.readQ_Z2
#print axioms GLMS38W09.readQ_Z
#print axioms GLMS38W09.readQ_Z1_ne_zero
#print axioms GLMS38W09.readR_Z1_ne_zero
end GLMS38W09
