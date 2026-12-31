import GSTCanonicalSevenAxisBridge

/-! Actual GST mixed rectangle: different interior SURVIVE with identical BIG1
and outer carry readings. This is arithmetic, not a Hodge-source claim. -/
namespace GSTNativeSurviveBoundaryCollision
open GSTCanonicalSevenAxisBridge GST2DMixedEmergence

def mask (R : Nat) : List Int :=
  (List.range 6).map (fun p => infoPotential (digit3 R p))

def source (R : Nat) : Int :=
  ((List.range 6).map (fun p => (3:Int)^p * surviveI (carry4 R p) (digit3 R p))).sum

theorem left_boundary : mask 61 = mask 79 := by decide
theorem right_boundary : mask (4*61) = mask (4*79) := by decide
theorem lower_carry : carry4 61 0 = 0 ∧ carry4 79 0 = 0 := by decide
theorem upper_carry : carry4 61 6 = 0 ∧ carry4 79 6 = 0 := by decide
theorem survive_incidence : source 61 = 0 ∧ source 79 = 72 := by decide
theorem mixed_source_difference : 56*(source 79-source 61) = 4032 := by decide

#print axioms left_boundary
#print axioms right_boundary
#print axioms lower_carry
#print axioms upper_carry
#print axioms survive_incidence
#print axioms mixed_source_difference
end GSTNativeSurviveBoundaryCollision
