import GSTNativePartialCoverCollisionLength
import GSTNativeCompletedBoxLength

namespace GSTNativePartialCoverCollisionLength
open MvPowerSeries GSTNativeCompletedBoxLength

variable {K : Type*} [Field K]

def widths (k d : ℕ) (i : Bool) : ℕ := if i then d else k

theorem completed_pair_box (k d : ℕ) :
    pairIdeal ((X false : MvPowerSeries Bool K)^k) ((X true : MvPowerSeries Bool K)^d) =
      completedIdeal (K := K) (widths k d) := by
  unfold pairIdeal completedIdeal
  congr 1
  ext f
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨false, by simpa [widths] using h.symm⟩
    · exact ⟨true, by simpa [widths] using h.symm⟩
  · rintro ⟨i,rfl⟩
    cases i <;> simp [widths]

/-- Genuine completed scheme intersection multiplicity. The local chart
identification with original geometry must be separately authenticated. -/
theorem completed_partial_cover_length
    (a ai z w zi : MvPowerSeries Bool K) (k d : ℕ)
    (ha : ai*a=1) (hz : zi*(w-z)=1) :
    Module.finrank K
      (MvPowerSeries Bool K ⧸ pairIdeal (X true ^ d-z*(X false ^ k*a))
        (X true ^ d-w*(X false ^ k*a))) = k*d := by
  rw [partial_cover_ideal _ _ _ _ _ _ _ k d ha hz, completed_pair_box,
    completedQuot_finrank]
  simp [widths, mul_comm]

end GSTNativePartialCoverCollisionLength
#print axioms GSTNativePartialCoverCollisionLength.completed_partial_cover_length
