import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Arithmetic phase law for the actual diagonal normal FS circle
connection. Actual geometric connection/transport and tube homotopy
are separate receipts; this gives the exact range and repetition law
for the measured phase 2r²/(1+r²) (in full turns). -/
namespace GSTNativeNormalHolonomyPhase

noncomputable def latitudePhase (r : ℝ) : ℝ := 2 * r^2 / (1 + r^2)

theorem latitudePhase_pos (r : ℝ) (hr : 0 < r) :
    0 < latitudePhase r := by
  unfold latitudePhase
  positivity

theorem latitudePhase_lt_two (r : ℝ) :
    latitudePhase r < 2 := by
  unfold latitudePhase
  apply (div_lt_iff₀ (by positivity : 0 < 1 + r^2)).mpr
  ring_nf
  linarith

/-- Every phase in two full turns is attained by a genuine positive
circle radius. -/
theorem latitudePhase_attains (x : ℝ) (hx : 0 < x) (h2 : x < 2) :
    ∃ r : ℝ, 0 < r ∧ latitudePhase r = x := by
  let q := x / (2-x)
  have hq : 0 < q := div_pos hx (by linarith)
  refine ⟨Real.sqrt q, Real.sqrt_pos.2 hq, ?_⟩
  unfold latitudePhase
  rw [Real.sq_sqrt hq.le]
  have hden : 0 < 1+q := by linarith
  apply (div_eq_iff (ne_of_gt hden)).2
  dsimp [q]
  field_simp
  ring

theorem latitudePhase_strict_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    latitudePhase r < latitudePhase s := by
  unfold latitudePhase
  have h₁ : 0 < 1+r^2 := by positivity
  have h₂ : 0 < 1+s^2 := by positivity
  apply (div_lt_div_iff₀ h₁ h₂).mpr
  have hsq : r^2 < s^2 := by nlinarith
  nlinarith

/-- A full holonomy phase is attained modulo integral turns. -/
theorem latitudePhase_full_mod_integer (x : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ k : ℤ, x = latitudePhase r + (k : ℝ) := by
  let f : ℝ := x - (⌊x⌋ : ℤ) + 1
  have hfloor : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hnext : x < (⌊x⌋ : ℝ)+1 := Int.lt_floor_add_one x
  have hf : 0 < f := by dsimp [f]; linarith
  have h2 : f < 2 := by dsimp [f]; linarith
  obtain ⟨r,hr,he⟩ := latitudePhase_attains f hf h2
  refine ⟨r,hr,⌊x⌋-1,?_⟩
  rw [he]
  dsimp [f]
  push_cast
  ring

/-- The phase of a circle can be repeated to obtain any positive number
of turns, while choosing its radius below an arbitrary positive bound.
This is the exact algebraic kernel of avoiding finitely many forbidden
points by taking a sufficiently small local holonomy loop. -/
theorem latitudePhase_local_repetition (R x : ℝ) (hR : 0 < R) (hx : 0 < x) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : ℝ, 0 < r ∧ r < R ∧ (n:ℝ)*latitudePhase r=x := by
  have hp := latitudePhase_pos R hR
  obtain ⟨n,hn⟩ := exists_nat_gt (x / latitudePhase R)
  have hnpos : 0 < (n:ℝ) := lt_trans (div_pos hx hp) hn
  have hnp : 0 < n := by exact_mod_cast hnpos
  have hq : 0 < x/(n:ℝ) := div_pos hx hnpos
  have hqlt : x/(n:ℝ) < latitudePhase R := by
    apply (div_lt_iff₀ hnpos).mpr
    have hh := (div_lt_iff₀ hp).mp hn
    simpa [mul_comm] using hh
  obtain ⟨r,hr,he⟩ := latitudePhase_attains (x/(n:ℝ)) hq
    (lt_trans hqlt (latitudePhase_lt_two R))
  have hrR : r < R := by
    by_contra h
    have hle : R ≤ r := le_of_not_gt h
    by_cases hEq : R = r
    · rw [←hEq] at he
      rw [←he] at hqlt
      exact (lt_irrefl _ hqlt)
    · have hs := latitudePhase_strict_mono hR.le (lt_of_le_of_ne hle hEq)
      rw [he] at hs
      exact (not_lt_of_ge hqlt.le hs)
  refine ⟨n,hnp,r,hr,hrR,?_⟩
  rw [he]
  field_simp

#print axioms latitudePhase_attains
#print axioms latitudePhase_strict_mono
#print axioms latitudePhase_full_mod_integer
#print axioms latitudePhase_local_repetition
end GSTNativeNormalHolonomyPhase
