import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exact algebra kernels for the rational trace-square construction.
The actual spectral evaluation, positivity, lattice, and geometric
divisor receipts are proved independently. -/
namespace GSTNativeTraceSquareSchur

/-- The trace form's inverse is exactly the desired spectral form,
given true inverse matrices. This ring identity does not presume any
geometric source or positivity. -/
theorem trace_inverse_intertwine {R : Type*} [Ring R]
    (E W Wi H G Ht : R) (ht : H = Ht * W * E)
    (tinv : R) (htinv : tinv * Ht = 1)
    (hWi : Wi * W = 1) (hHG : H * G = 1) :
    E * G * Ht = Wi := by
  have h : Ht * (W * (E * G)) = 1 := by
    calc
      Ht * (W * (E * G)) = (Ht * W * E) * G := by simp only [mul_assoc]
      _ = H * G := by rw [← ht]
      _ = 1 := hHG
  have hw : W * (E * G) = tinv := by
    calc
      W * (E * G) = (tinv * Ht) * (W * (E * G)) := by rw [htinv,one_mul]
      _ = tinv * (Ht * (W * (E * G))) := by rw [mul_assoc]
      _ = tinv := by rw [h,mul_one]
  calc
    E * G * Ht = (Wi * W) * (E * G) * Ht := by rw [hWi,one_mul]
    _ = Wi * (W * (E * G)) * Ht := by simp only [mul_assoc]
    _ = Wi * tinv * Ht := by rw [hw]
    _ = Wi * (tinv * Ht) := by rw [mul_assoc]
    _ = Wi := by rw [htinv,mul_one]

/-- Scalar completion of one exact positive LDL pivot. -/
theorem complete_square (a x b c : ℚ) (ha : a ≠ 0) :
    a*x^2 + 2*x*b + c = a*(x + b/a)^2 + (c-b^2/a) := by
  field_simp
  ring

/-- Positivity of the Schur residual follows by actual substitution,
not an unverified positive-matrix assumption. -/
theorem schur_residual_positive (a b c : ℚ) (ha : 0 < a)
    (hpos : ∀ x : ℚ, 0 < a*x^2 + 2*x*b + c) :
    0 < c-b^2/a := by
  have h := hpos (-b/a)
  rw [complete_square a (-b/a) b c ha.ne'] at h
  have hz : -b/a+b/a = 0 := by ring
  simpa [hz] using h

/-- The mixed Gram entry correction is exactly read by the square
of a linear combination; rational coefficients are preserved. -/
theorem fraction_free_pivot (a x b c : ℚ) :
    a*(a*x^2+2*x*b+c) = (a*x+b)^2 + (a*c-b^2) := by
  ring


section Gram
open scoped BigOperators
variable {I : Type*} [Fintype I] {A : Type*} [CommRing A] [Algebra ℚ A]

/-- One rank-one Gram term reads a genuine rational square in a
commutative algebra (here applied to the native lattice algebra Q[T]). -/
theorem rank_one_gram_square (e : I → A) (v : I → ℚ) (c : ℚ) :
    (∑ i, ∑ j, algebraMap ℚ A (c*v i*v j)*(e i*e j)) =
      algebraMap ℚ A c * (∑ i, algebraMap ℚ A (v i)*e i)^2 := by
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul]
  ring

/-- A finite positive-pivot Gram decomposition yields an exact sum of
squares, without a source-existence premise. -/
theorem finite_gram_squares {J : Type*} [Fintype J]
    (e : I → A) (v : J → I → ℚ) (c : J → ℚ) (H : I → I → ℚ)
    (h : ∀ i j, H i j = ∑ k, c k*v k i*v k j) :
    (∑ i, ∑ j, algebraMap ℚ A (H i j)*(e i*e j)) =
      ∑ k, algebraMap ℚ A (c k)*(∑ i, algebraMap ℚ A (v k i)*e i)^2 := by
  simp_rw [h, map_sum, Finset.sum_mul, ← rank_one_gram_square]
  calc
    _ = ∑ i, ∑ k, ∑ j, algebraMap ℚ A (c k*v k i*v k j)*(e i*e j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

end Gram
#print axioms trace_inverse_intertwine
#print axioms complete_square
#print axioms schur_residual_positive
#print axioms fraction_free_pivot
#print axioms rank_one_gram_square
#print axioms finite_gram_squares
end GSTNativeTraceSquareSchur
