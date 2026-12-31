import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Native nonlocal contact-parity birth

Once genuine original-variety component contacts with an independently
calibrated signed intersection read have been established, an odd *weighted
unsigned* contact count suffices. Neither orientations nor cancellation of
the whole complete-intersection class need be computed to select such a
component. The global incidence and class calibration remain actual
geometric receipts: local jets alone do not supply them.
-/

noncomputable section
namespace GSTNativeContactParityBirth
open scoped BigOperators

variable {B C : Type*} [DecidableEq B]

/-- The signed contribution of one actual component contact bank. -/
def signed (T : Finset C) (label : C → B) (w sign : C → ℤ) (b : B) : ℤ :=
  ∑ c ∈ T.filter (fun c => label c = b), w c * sign c

/-- The orientation-independent parity of its weighted contacts. -/
def parity (T : Finset C) (label : C → B) (w : C → ℤ) (b : B) : ZMod 2 :=
  ∑ c ∈ T.filter (fun c => label c = b), (w c : ZMod 2)

/-- Rational chain coefficients are cleared by a common positive denominator.
For an integral chain the weights are its genuine signed simplex coefficients;
the geometric local intersection orientations are independent unit signs. -/
theorem signed_cast_eq_parity (T : Finset C) (label : C → B)
    (w sign : C → ℤ) (hs : ∀ c ∈ T, sign c = 1 ∨ sign c = -1) (b : B) :
    (signed T label w sign b : ZMod 2) = parity T label w b := by
  unfold signed parity
  simp only [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Int.cast_mul]
  rcases hs c (Finset.mem_filter.mp hc).1 with h | h
  · rw [h]
    simp
  · rw [h]
    have htwo : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    rw [htwo, mul_one]

/-- Any genuine odd component is detected, irrespective of all orientations. -/
theorem signed_ne_zero_of_parity (T : Finset C) (label : C → B)
    (w sign : C → ℤ) (hs : ∀ c ∈ T, sign c = 1 ∨ sign c = -1) (b : B)
    (hodd : parity T label w b ≠ 0) : signed T label w sign b ≠ 0 := by
  intro hz
  apply hodd
  rw [← signed_cast_eq_parity T label w sign hs b, hz, Int.cast_zero]

section Read
variable {A : Type*} [AddCommMonoid A]

/-- A finite contact ledger compares a real chain's measured intersection
with the true original atom read, not a formal pulse coordinate. Its
construction, transversality and comparison must be supplied independently. -/
structure ContactReceipt (q : A →+ ℚ) (atom : B → A) where
  contacts : Finset C
  label : C → B
  weight : C → ℤ
  orientation : C → ℤ
  orientation_unit : ∀ c ∈ contacts, orientation c = 1 ∨ orientation c = -1
  denominator : ℕ
  denominator_pos : 0 < denominator
  calibrated : ∀ b, (signed contacts label weight orientation b : ℚ) =
    (denominator : ℚ) * q (atom b)

variable {q : A →+ ℚ} {atom : B → A}

/-- The detector hits an actual retained branch using only its weighted
unsigned contact parity and the independently established calibration. -/
theorem ContactReceipt.hit_of_parity (R : ContactReceipt (C := C) q atom) (b : B)
    (hodd : parity R.contacts R.label R.weight b ≠ 0) : q (atom b) ≠ 0 := by
  intro hq
  have hz : (signed R.contacts R.label R.weight R.orientation b : ℚ) = 0 := by
    rw [R.calibrated, hq, mul_zero]
  exact signed_ne_zero_of_parity R.contacts R.label R.weight R.orientation
    R.orientation_unit b hodd (by exact_mod_cast hz)

/-- Necessary parity obstruction when every actual branch is q-blind. -/
theorem ContactReceipt.blind_even (R : ContactReceipt (C := C) q atom)
    (hblind : ∀ b, q (atom b) = 0) (b : B) :
    parity R.contacts R.label R.weight b = 0 := by
  by_contra h
  exact R.hit_of_parity b h (hblind b)

/-- Weighted total cancellation (for example the q-blind whole
complete-intersection class) imposes a mod-two conservation law across
genuine components. The individual branches need not be q-blind. -/
theorem ContactReceipt.weighted_conservation [Fintype B]
    (R : ContactReceipt (C := C) q atom) (m : B → ℤ)
    (hzero : ∑ b, (m b : ℚ) * q (atom b) = 0) :
    ∑ b, (m b : ZMod 2) * parity R.contacts R.label R.weight b = 0 := by
  have hq : (∑ b, (m b : ℚ) *
      (signed R.contacts R.label R.weight R.orientation b : ℚ)) = 0 := by
    simp_rw [R.calibrated]
    calc
      _ = (R.denominator : ℚ) * ∑ b, (m b : ℚ) * q (atom b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = 0 := by rw [hzero, mul_zero]
  have hz : (∑ b, m b * signed R.contacts R.label R.weight R.orientation b) = 0 := by
    exact_mod_cast hq
  have he := congrArg (fun z : ℤ => (z : ZMod 2)) hz
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero,
    signed_cast_eq_parity R.contacts R.label R.weight R.orientation R.orientation_unit] using he

/-- Native forced-two under whole-class cancellation: one odd weighted
branch forces a second *different* odd weighted branch. Both are actual
nonzero-read components; whole cancellation has not hidden them.
This does not assert either odd branch exists. -/
theorem ContactReceipt.forced_two_of_odd_weighted [Fintype B]
    (R : ContactReceipt (C := C) q atom) (m : B → ℤ)
    (hzero : ∑ b, (m b : ℚ) * q (atom b) = 0) (b : B)
    (hb : (m b : ZMod 2) * parity R.contacts R.label R.weight b ≠ 0) :
    ∃ a : B, a ≠ b ∧ q (atom a) ≠ 0 ∧ q (atom b) ≠ 0 ∧
      (m a : ZMod 2) * parity R.contacts R.label R.weight a ≠ 0 := by
  classical
  have hqb : q (atom b) ≠ 0 := R.hit_of_parity b (fun h => hb (by simp [h]))
  let v : B → ZMod 2 := fun a => (m a : ZMod 2) * parity R.contacts R.label R.weight a
  have hsum : ∑ a, v a = 0 := R.weighted_conservation m hzero
  have hother : ∃ a : B, a ≠ b ∧ v a ≠ 0 := by
    by_contra! hn
    have he : (∑ a, v a) = v b := by
      apply Finset.sum_eq_single b
      · intro a _ hab
        exact hn a hab
      · intro h
        exact False.elim (h (Finset.mem_univ b))
    exact hb (he.symm.trans hsum)
  obtain ⟨a, hab, ha⟩ := hother
  have hqa : q (atom a) ≠ 0 := R.hit_of_parity a (fun h => ha (by simp [v,h]))
  exact ⟨a, hab, hqa, hqb, ha⟩
end Read

section SchemePlacement
open AlgebraicGeometry
universe u
variable {X : Scheme.{u}} [DecidableEq X]
variable (S : Finset X)

/-- Placement data for a grade-p actual component bank. A contact lies on
one and only one component's genuine closed specialization locus; contacts
at inseparable branch junctions are excluded. The location of analytic
chain intersections and their signed reads must still be independently
calibrated. -/
structure BranchContactReceipt (p : ℕ) (q : AlgebraicCycle X ℚ →+ ℚ) where
  grade : ∀ b : S, Order.coheight (b : X) = p
  receipt : ContactReceipt (B := S) (C := C) q
    (fun b => Function.locallyFinsuppWithin.single (b : X) (1 : ℚ))
  point : C → X
  liesOn : ∀ c ∈ receipt.contacts,
    point c ∈ closure ({(receipt.label c : X)} : Set X)
  uniqueBranch : ∀ c ∈ receipt.contacts, ∀ b : S,
    point c ∈ closure ({(b : X)} : Set X) → b = receipt.label c

/-- A genuine original-X component atom with prescribed nonzero read,
whenever its independent contact parity is odd. No cohomology preimage,
prescribed target point, or new q-dependent component is manufactured. -/
theorem BranchContactReceipt.actual_atom_hit {p : ℕ}
    {q : AlgebraicCycle X ℚ →+ ℚ}
    (R : BranchContactReceipt (C := C) S p q)
    (hodd : ∃ b : S, parity R.receipt.contacts R.receipt.label R.receipt.weight b ≠ 0) :
    ∃ x ∈ S, Order.coheight x = p ∧
      q (Function.locallyFinsuppWithin.single x (1 : ℚ)) ≠ 0 := by
  obtain ⟨b,hb⟩ := hodd
  exact ⟨b,b.property,R.grade b,R.receipt.hit_of_parity b hb⟩
end SchemePlacement

#print axioms signed_cast_eq_parity
#print axioms ContactReceipt.blind_even
#print axioms ContactReceipt.weighted_conservation
#print axioms ContactReceipt.forced_two_of_odd_weighted
#print axioms BranchContactReceipt.actual_atom_hit
end GSTNativeContactParityBirth
