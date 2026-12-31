import Mathlib.Tactic
namespace GSTNativePhaseBalanceMatrix
variable {V : Type*} [AddCommGroup V]
theorem compensated_two_by_two (a b c d : V)
    (hr0 : a+b=0) (hr1 : c+d=0) (hc0 : a+c=0) (hc1 : b+d=0) :
    b = -a ∧ c = -a ∧ d = a := by
  have hb : b = -a := by
    calc b = (a+b)-a := by abel
         _ = -a := by rw [hr0,zero_sub]
  have hc : c = -a := by
    calc c = (a+c)-a := by abel
         _ = -a := by rw [hc0,zero_sub]
  have hd : d = a := by
    calc d = (c+d)-c := by abel
         _ = a := by rw [hr1,hc,zero_sub,neg_neg]
  exact ⟨hb,hc,hd⟩
theorem full_contrast_four (a b c d : V)
    (hr0 : a+b=0) (hr1 : c+d=0) (hc0 : a+c=0) (hc1 : b+d=0) :
    a-b-c+d = (4:ℤ) • a := by
  obtain ⟨hb,hc,hd⟩ := compensated_two_by_two a b c d hr0 hr1 hc0 hc1
  rw [hb,hc,hd]
  abel
end GSTNativePhaseBalanceMatrix
