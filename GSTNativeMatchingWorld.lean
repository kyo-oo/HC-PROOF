import GSTNativeResidueSection
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-! Exact actual equal-address branch idempotent from an invertible
diagonal divided difference in a two-sheet monogenic ring. This is a
scheme-ideal identity, not a canonical Hodge class comparison. -/
open scoped BigOperators
namespace GSTNativeMatchingWorld
open GSTNativeRationalSelector GSTNativeResidueRootLift GSTNativeResidueSection
variable {R : Type*} [CommRing R]

def powCorrection (u v : R) : ℕ → R
  | 0 => 0
  | n+1 => v * powCorrection u v n - deltaPow u u n

theorem pow_diag_defect (u v : R) (n : ℕ) :
    deltaPow u v n-deltaPow u u n = (u-v)*powCorrection u v n := by
  induction n with
  | zero => simp [deltaPow,powCorrection]
  | succ n ih =>
    change (u^n+v*deltaPow u v n)-(u^n+u*deltaPow u u n) =
      (u-v)*(v*powCorrection u v n-deltaPow u u n)
    calc
      _ = v*(deltaPow u v n-deltaPow u u n)-(u-v)*deltaPow u u n := by ring
      _ = _ := by rw [ih]; ring

def polyCorrection (d : ℕ) (a : ℕ → R) (u v : R) : R :=
  ∑ k ∈ Finset.range (d+1), a k*powCorrection u v k

theorem poly_diag_defect (d:ℕ) (a:ℕ→R) (u v:R) :
    difference d a u v-difference d a u u = (u-v)*polyCorrection d a u v := by
  unfold difference polyCorrection
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = a k*(deltaPow u v k-deltaPow u u k) := by ring
    _ = _ := by rw [pow_diag_defect]; ring

theorem exact_matching (u v k d w c : R)
    (hinv : w*d=1) (hz : (u-v)*k=0)
    (hc : k-d=(u-v)*c) :
    let e := w*k
    e*e=e ∧ (u-v)*e=0 ∧ Ideal.span ({u-v}:Set R)=Ideal.span ({1-e}:Set R) := by
  dsimp only
  let e := w*k
  change e*e=e ∧ (u-v)*e=0 ∧ Ideal.span ({u-v}:Set R)=Ideal.span ({1-e}:Set R)
  have he0 : (u-v)*e=0 := by
    calc
      _ = w*((u-v)*k) := by dsimp [e]; ring
      _ = 0 := by rw [hz,mul_zero]
  have he1 : e-1=(u-v)*(w*c) := by
    calc
      _ = w*(k-d) := by dsimp [e]; rw [mul_sub,hinv]
      _ = _ := by rw [hc]; ring
  have hproj : e*e=e := by
    have hh : e*(e-1)=0 := by
      rw [he1]
      calc
        _ = ((u-v)*e)*(w*c) := by ring
        _ = 0 := by rw [he0,zero_mul]
    linear_combination hh
  refine ⟨hproj,he0,le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    intro z hz'
    obtain rfl := Set.mem_singleton_iff.mp hz'
    change u-v ∈ (Ideal.span ({1-e}:Set R) : Ideal R)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨u-v,?_⟩
    calc
      _ = (u-v)-(u-v)*e := by rw [he0,sub_zero]
      _ = _ := by ring
  · apply Ideal.span_le.mpr
    intro z hz'
    obtain rfl := Set.mem_singleton_iff.mp hz'
    change 1-e ∈ (Ideal.span ({u-v}:Set R) : Ideal R)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-(w*c),?_⟩
    calc
      _ = -(e-1) := by ring
      _ = _ := by rw [he1]; ring

/-- The inverse derivative at a genuine simple root supplies the exact
matching idempotent; its complement generates the literal equality ideal. -/
theorem polynomial_matching {K:Type*} [CommRing K] (P:Polynomial K) (i:K→+*R) (u v w:R)
    (hU:P.eval₂ i u=0) (hV:P.eval₂ i v=0)
    (hinv:w*P.derivative.eval₂ i u=1) :
    let e:=w*difference P.natDegree (fun j=>i (P.coeff j)) u v
    e*e=e ∧ (u-v)*e=0 ∧ Ideal.span ({u-v}:Set R)=Ideal.span ({1-e}:Set R) := by
  let d := P.natDegree
  let a := fun j=>i (P.coeff j)
  have hu : value d a u=0 := (native_value_eq_eval P i u).trans hU
  have hv : value d a v=0 := (native_value_eq_eval P i v).trans hV
  have hd : difference d a u u = P.derivative.eval₂ i u := native_diagonal_derivative P i u
  refine exact_matching u v (difference d a u v) (difference d a u u) w
    (polyCorrection d a u v) (by rw [hd,hinv]) ?_ (poly_diag_defect d a u v)
  rw [←selector_difference,hu,hv,sub_zero]

/-- Coordinate changes do not alter an idempotent if they preserve its
actual complementary equality ideal. -/
theorem matching_unique (e f:R) (he:e*e=e) (hf:f*f=f)
    (h:Ideal.span ({1-e}:Set R)=Ideal.span ({1-f}:Set R)) : e=f := by
  have h₁:1-f∈Ideal.span ({1-e}:Set R) := by rw [h]; exact Ideal.subset_span (by simp)
  have h₂:1-e∈Ideal.span ({1-f}:Set R) := by rw [←h]; exact Ideal.subset_span (by simp)
  obtain ⟨a,ha⟩:=Ideal.mem_span_singleton.mp h₁
  obtain ⟨b,hb⟩:=Ideal.mem_span_singleton.mp h₂
  have h₃:e*(1-f)=0 := by
    rw [ha]
    calc
      _ = a*(e-e*e) := by ring
      _ = 0 := by rw [he,sub_self,mul_zero]
  have h₄:f*(1-e)=0 := by
    rw [hb]
    calc
      _ = b*(f-f*f) := by ring
      _ = 0 := by rw [hf,sub_self,mul_zero]
  linear_combination h₃-h₄

#print axioms polynomial_matching
#print axioms matching_unique
end GSTNativeMatchingWorld
