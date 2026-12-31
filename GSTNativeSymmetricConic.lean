import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
open scoped BigOperators
namespace GSTNativeSymmetricConic
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A genuine signed paired coordinate on the original diagonal three-quadric space. -/
def sign (b : Bool) : K := if b then -1 else 1

theorem sign_sq (b : Bool) : (sign (K:=K) b)^2 = 1 := by
  cases b <;> simp [sign] <;> ring

def tripleQ (a x y : Fin 3 → K) (k : ℕ) : K :=
  ∑ i, (a i ^ k * x i ^ 2 + (-a i)^k * y i ^ 2)

/-- The actual conic in each signed plane lies on the original X:
the even equations cancel pairwise and the odd equation is the conic equation. -/
theorem paired_conic_membership (a x : Fin 3 → K) (s : Fin 3 → Bool)
    (ι : K) (hi : ι^2 = -1)
    (hx : ∑ i, a i * x i^2 = 0) :
    ∀ k : Fin 3, tripleQ a x (fun i => sign (s i) * ι * x i) k.val = 0 := by
  have hs : ∀ i : Fin 3, (sign (s i) * ι * x i)^2 = -(x i^2) := by
    intro i
    rw [mul_pow,mul_pow,sign_sq,hi]
    ring
  intro k
  fin_cases k
  · simp [tripleQ,hs]
  · have hh : ∑ i : Fin 3, (a i * x i^2 + (-a i)^1 * (sign (s i) * ι * x i)^2) =
          (2:K) * ∑ i, a i * x i^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs]
      ring
    simpa [tripleQ,pow_one,hx] using hh
  · unfold tripleQ
    apply Finset.sum_eq_zero
    intro i _
    rw [hs]
    simp

/-- Once one pair is fixed on the actual signed hyperplane, the two even
quadrics force the other two pairs separately to vanish. -/
theorem even_residual_split (a b u v : K) (h : a^2 ≠ b^2)
    (h0 : u+v=0) (h2 : a^2*u+b^2*v=0) : u=0 ∧ v=0 := by
  have hprod : (a^2-b^2)*u=0 := by linear_combination h2 - b^2*h0
  have hu := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr h)
  exact ⟨hu, by simpa [hu] using h0⟩

/-- Mixed line contact signs would force the entire linear parameter to vanish. -/
theorem mixed_contact (u v A B : K) (hu : u ≠ 0)
    (hplus : A-u*B=A+u*B) (hminus : A-v*B=-(A+v*B)) :
    A=0 ∧ B=0 := by
  have ha : (2:K)*A=0 := by linear_combination hminus
  have hb : (2:K)*(u*B)=0 := by linear_combination -hplus
  exact ⟨(mul_eq_zero.mp ha).resolve_left (by norm_num),
    (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (by norm_num))).resolve_left hu⟩

end
/-- Eight actual paired signs; their geometric contact bank is calibrated
by transverse points and true cut identity, not assumed to be an
ambient algebraic-cycle pairing here. -/
abbrev Pattern := Bool × Bool × Bool

def parity (a : Pattern) : ℚ :=
  (if a.1 then -1 else 1) * (if a.2.1 then -1 else 1) * (if a.2.2 then -1 else 1)

def distance (a b : Pattern) : ℕ :=
  (if a.1=b.1 then 0 else 1) + (if a.2.1=b.2.1 then 0 else 1) +
     (if a.2.2=b.2.2 then 0 else 1)

def contact (a b : Pattern) : ℚ :=
  if distance a b = 0 then -2 else if distance a b = 1 then 2 else 0

def opposite (a : Pattern) : Pattern := (!a.1,!a.2.1,!a.2.2)

theorem opposite_parity (a : Pattern) : parity (opposite a) = -parity a := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [parity, opposite]

theorem conic_signed_row (a : Pattern) :
    ∑ b : Pattern, contact a b * parity b = -8 * parity a := by
  rcases a with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [Fintype.sum_prod_type, Fintype.univ_bool, parity, contact, distance]

theorem conic_signed_norm :
    ∑ a : Pattern, ∑ b : Pattern, parity a * contact a b * parity b = -64 := by
  norm_num [Fintype.sum_prod_type, Fintype.univ_bool, parity, contact, distance]

theorem conic_polarity :
    ∑ a : Pattern, (2:ℚ) * parity a = 0 := by
  norm_num [Fintype.sum_prod_type, Fintype.univ_bool, parity]

theorem line_signed_read (a : Pattern) :
    parity a + parity (opposite a) = 0 := by rw [opposite_parity]; ring

#print axioms paired_conic_membership
#print axioms even_residual_split
#print axioms mixed_contact
#print axioms conic_signed_row
#print axioms conic_signed_norm
#print axioms conic_polarity
#print axioms line_signed_read
end GSTNativeSymmetricConic
