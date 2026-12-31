import Mathlib.RingTheory.Trace.Basic
noncomputable section
namespace GSTNativeRamifiedContactTrace
variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] [FiniteDimensional K T]
/-- Full nilpotent contact algebra, not reduced point counting. -/
theorem actual_ramified_trace (x : T) (r : K)
    (hn : IsNilpotent (x-algebraMap K T r)) :
    Algebra.trace K T x = Module.finrank K T • r := by
  have hz : Algebra.trace K T (x-algebraMap K T r)=0 :=
    (Algebra.isNilpotent_trace_of_isNilpotent hn).eq_zero
  rw [map_sub,Algebra.trace_algebraMap] at hz
  exact sub_eq_zero.mp hz
#print axioms actual_ramified_trace
end GSTNativeRamifiedContactTrace
