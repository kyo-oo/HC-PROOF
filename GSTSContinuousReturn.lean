module
public import GSTSPhysicalRepair
import all GSTSPhysicalRepair
import all GSTSWave
public import GSTSClosedBirth

/-! Run every pulse, including the first four, without resetting memory.
The programmed births are repaired reserve packets on the same addresses.
Only the full update has to preserve the requested class. -/
public noncomputable section
namespace GSTPermanentDivision.S
open GSTSConstructionField
variable {D K H : Type*} [AddCommGroup K] [Module ℚ K]
  [AddCommGroup H] [Module ℚ H]
variable (B : Packet D →ₗ[ℚ] K) (F : Packet D →ₗ[ℚ] H)
  (U : K →ₗ[ℚ] Packet D) (V : H →ₗ[ℚ] Packet D)

abbrev Cell := Bool × Bool
def entries : List (Wave.Slot Cell Empty) :=
  [ (false,.inl (true,true)), (false,.inl (true,false)),
    (false,.inl (false,true)), (false,.inl (false,false)) ]

def stream (p : Cell → Packet D) (n : ℕ) (m : Packet D × Packet D) :=
  Wave.drive (fun i => repair B F U V (p i)) (fun _ : Empty => 0)
    (entries.take n) (row 15) m

theorem safe_prefix (h : Field B F U V) (p : Cell → Packet D)
    (u v : Packet D) (hv : B v = 0) (n : ℕ) :
    (stream B F U V p n (u,v)).1 = u ∧ B (stream B F U V p n (u,v)).2 = 0 := by
  have hc (i : Cell) := (receipt B F U V h (p i)).1
  obtain ⟨a,b,c,d⟩ := ClosedBirth.physical_signs
  rcases n with _|(_|(_|(_|n))) <;>
    simp [stream,entries,Wave.drive,Wave.fire,Wave.step,Wave.sign,Wave.evalSlot,
      a,b,c,d,map_add,map_neg,hc,hv]

def contrast (p : Cell → Packet D) :=
  p (true,true) - p (true,false) - p (false,true) + p (false,false)

theorem all_four (p : Cell → Packet D) (u v : Packet D) :
    stream B F U V p 4 (u,v) = (u,v + repair B F U V (contrast p)) := by
  obtain ⟨a,b,c,d⟩ := ClosedBirth.physical_signs
  simp [stream,entries,Wave.drive,Wave.fire,Wave.step,Wave.sign,Wave.evalSlot,
    a,b,c,d,contrast,map_sub,map_add]
  abel

theorem full_read (h : Field B F U V) (p : Cell → Packet D) (u v : Packet D) :
    F (stream B F U V p 4 (u,v)).2 = F v + F (contrast p) ↔
      ∃ z, B z = B (contrast p) ∧ F z = 0 := by
  rw [all_four]
  change F (v + (contrast p - debit F U V (B (contrast p)))) = _ ↔ _
  rw [map_add,map_sub,add_right_inj,sub_eq_self,exact_debit B F U V h]

end GSTPermanentDivision.S
#print axioms GSTPermanentDivision.S.safe_prefix
#print axioms GSTPermanentDivision.S.all_four
#print axioms GSTPermanentDivision.S.full_read
