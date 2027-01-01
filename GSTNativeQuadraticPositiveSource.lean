import Mathlib.Tactic
namespace GSTNativeQuadraticPositiveSource
theorem exact_cleared {R : Type*} [CommRing R] (t a b : R) (h : t^2-a*t+b=0) : a*(a^2-4*b)*t = b*(a^2-4*b)+(a*t-2*b)^2 := by linear_combination -a^2*h
theorem integer_quadratic {R : Type*} [CommRing R] (t : R) (h : t^2-3*t+1=0) : 15*t=5+(3*t-2)^2 := by linear_combination -9*h
end GSTNativeQuadraticPositiveSource
