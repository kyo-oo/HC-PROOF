module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Finset.Card

/-!
# Permanent reserve division on independent read channels

Use the letter convention of GSTPermanentGeometryReserve and the live
coordinate division of GSTClassicalHodgeHandwrittenPiEquationDerivation.
The chart, probes and raw point readings are independent inputs. There
is no prescribed read on any letter. Each extension uses one address.

S records the requested observations, T those pinned so far, U the
addresses used. A residual at a raw address is evaluated after subtracting
the current packet for that address. Its read therefore vanishes on T.
-/

public noncomputable section
namespace GSTPermanentDivision

universe u v w
variable {D : Type u} {H : Type v} {I : Type w}
  [AddCommGroup H] [Module ℚ H]

abbrev Packet (D : Type u) := D →₀ ℚ

variable (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ)
  (L : H →ₗ[ℚ] Packet D)

def defect : H →ₗ[ℚ] H := LinearMap.id - C.comp L

theorem defect_apply (x : H) : defect C L x = x - C (L x) := by rfl

def pulse (d : D) : Packet D :=
  Finsupp.single d 1 - L (C (Finsupp.single d 1))

theorem pulse_read (d : D) :
    C (pulse C L d) = defect C L (C (Finsupp.single d 1)) := by
  rw [pulse, map_sub, defect_apply]

def extend (i : I) (d : D) : H →ₗ[ℚ] Packet D :=
  L + ((q i).comp (defect C L)).smulRight
    ((q i (C (pulse C L d)))⁻¹ • pulse C L d)

theorem extend_apply (i : I) (d : D) (x : H) :
    extend C q L i d x =
      L x + (q i (defect C L x) / q i (C (pulse C L d))) • pulse C L d := by
  simp only [extend, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, smul_smul, div_eq_mul_inv]

structure Pinned (T : Finset I) (U : Finset D) : Prop where
  count : U.card ≤ T.card
  localize : ∀ x d, d ∉ U → L x d = 0
  pin : ∀ x i, i ∈ T → q i (defect C L x) = 0
  silent : ∀ x, (∀ i ∈ T, q i x = 0) → L x = 0

variable {C q L} {T : Finset I} {U : Finset D}

theorem Pinned.fresh (h : Pinned C q L T U) {i : I} {d : D}
    (live : q i (C (pulse C L d)) ≠ 0) : i ∉ T := by
  intro hi
  apply live
  rw [pulse_read]
  exact h.pin _ i hi

theorem Pinned.advance [DecidableEq I] [DecidableEq D]
    (h : Pinned C q L T U) {i : I} {d : D}
    (live : q i (C (pulse C L d)) ≠ 0) :
    Pinned C q (extend C q L i d) (insert i T) (insert d U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (h.fresh live)]
    exact (Finset.card_insert_le d U).trans (Nat.succ_le_succ h.count)
  · intro x a ha
    have had : a ≠ d := fun e => ha (e ▸ Finset.mem_insert_self _ _)
    have hau : a ∉ U := fun e => ha (Finset.mem_insert_of_mem e)
    have hz : pulse C L d a = 0 := by
      simp [pulse, Finsupp.single_eq_of_ne had, h.localize _ a hau]
    rw [extend_apply]
    simp [hz, h.localize x a hau]
  · intro x j hj
    have eq : defect C (extend C q L i d) x =
        defect C L x - (q i (defect C L x) / q i (C (pulse C L d))) •
        C (pulse C L d) := by
      rw [defect_apply, extend_apply, map_add, map_smul, ← sub_sub, defect_apply]
    rw [eq, map_sub, map_smul, smul_eq_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [div_mul_cancel₀ _ live, sub_self]
    · have hp : q j (C (pulse C L d)) = 0 := by
        rw [pulse_read]
        exact h.pin _ j hj
      rw [hp, mul_zero, h.pin _ j hj, sub_zero]
  · intro x hx
    have hl := h.silent x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    rw [extend_apply, defect_apply, hl, map_zero, sub_zero,
        hx i (Finset.mem_insert_self _ _), zero_div, zero_smul, add_zero]

theorem Pinned.replay (h : Pinned C q L T U) (x : H) :
    L (defect C L x) = 0 :=
  h.silent _ (h.pin x)

theorem Pinned.fixed (h : Pinned C q L T U) (x : H) :
    defect C L (defect C L x) = defect C L x := by
  rw [defect_apply C L (defect C L x), h.replay, map_zero, sub_zero]

theorem Pinned.iterate (h : Pinned C q L T U) (x : H) (n : ℕ) :
    (defect C L)^[n+1] x = defect C L x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h.fixed]

/-- The target has priority. Once no live target coordinate can be
touched, continue with any available channel. -/
@[expose] def Request (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ) (S : Finset I)
    (x : H) (L : H →ₗ[ℚ] Packet D) (i : I) (d : D) : Prop :=
  i ∈ S ∧
  (q i (defect C L x) ≠ 0 ∨
    ¬ ∃ j ∈ S, q j (defect C L x) ≠ 0 ∧ ∃ a, q j (C (pulse C L a)) ≠ 0) ∧
  q i (C (pulse C L d)) ≠ 0

inductive Run (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ) (S : Finset I)
    (x : H) : ℕ → (H →ₗ[ℚ] Packet D) → Prop
  | start : Run C q S x 0 0
  | step {n L i d} : Run C q S x n L → Request C q S x L i d →
      Run C q S x (n+1) (extend C q L i d)

structure Landing (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ) (S : Finset I)
    (x : H) (T : Finset I) (U : Finset D) (L : H →ₗ[ℚ] Packet D) : Prop
    extends Pinned C q L T U where
  inside : T ⊆ S
  trace : Run C q S x T.card L
  stopped : ∀ i d, ¬ Request C q S x L i d

variable {S : Finset I} {x : H}

theorem finish (fuel : ℕ) (h : Pinned C q L T U) (ht : T ⊆ S)
    (hr : Run C q S x T.card L) (budget : S.card ≤ T.card + fuel) :
    ∃ T U L, Landing C q S x T U L := by
  classical
  induction fuel generalizing T U L with
  | zero =>
    refine ⟨T, U, L, h, ht, hr, ?_⟩
    intro i d req
    have he := Finset.eq_of_subset_of_card_le ht (by simpa using budget)
    exact h.fresh req.2.2 (he.symm ▸ req.1)
  | succ n ih =>
    by_cases ask : ∃ i d, Request C q S x L i d
    · obtain ⟨i,d,r⟩ := ask
      refine ih (h.advance r.2.2) (Finset.insert_subset r.1 ht) ?_ ?_
      · rw [Finset.card_insert_of_notMem (h.fresh r.2.2)]
        exact .step hr r
      · rw [Finset.card_insert_of_notMem (h.fresh r.2.2)]
        omega
    · exact ⟨T, U, L, h, ht, hr, fun i d r => ask ⟨i,d,r⟩⟩

theorem navigate (C : Packet D →ₗ[ℚ] H) (q : I → H →ₗ[ℚ] ℚ) (S : Finset I)
    (x : H) : ∃ T U L, Landing C q S x T U L := by
  have start : Pinned C q 0 ∅ ∅ :=
    ⟨by simp, by simp, by simp, by simp⟩
  exact finish S.card start (Finset.empty_subset _) .start (by simp)

/-- Once the run has stopped, each single residualized point is silent
on the entire requested window. -/
theorem Landing.exhausted (h : Landing C q S x T U L)
    {i : I} (hi : i ∈ S) (d : D) : q i (C (pulse C L d)) = 0 := by
  classical
  by_contra live
  by_cases pending : ∃ j ∈ S, q j (defect C L x) ≠ 0 ∧
      ∃ a, q j (C (pulse C L a)) ≠ 0
  · obtain ⟨j,hj,hx,a,ha⟩ := pending
    exact h.stopped j a ⟨hj,Or.inl hx,ha⟩
  · exact h.stopped i d ⟨hi,Or.inr pending,live⟩

/-- Every native packet is reconstructed on the whole window by the
same controller, even for addresses outside the visited set. -/
theorem Landing.invariant (h : Landing C q S x T U L)
    {i : I} (hi : i ∈ S) (a : Packet D) :
    q i (defect C L (C a)) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
  | single d c =>
    have hp : q i (C (pulse C L d)) = 0 :=
      h.exhausted hi d
    rw [pulse_read] at hp
    have hs : Finsupp.single d c = c • Finsupp.single d (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, map_smul, hp, smul_zero]


theorem Landing.cost (h : Landing C q S x T U L) (y : H) :
    (L y).support.card ≤ S.card := by
  apply le_trans _ (h.count.trans (Finset.card_le_card h.inside))
  apply Finset.card_le_card
  intro d hd
  exact Classical.byContradiction fun he =>
    (Finsupp.mem_support_iff.mp hd) (h.localize y d he)

/-- An alternative packet agreeing just on the pinned channels is
subject to the same errors at every failed channel. -/
theorem Landing.rigid (h : Landing C q S x T U L)
    {i : I} (hi : i ∈ S)
    (a : Packet D) (ha : ∀ j ∈ T, q j (C a) = q j x) :
    q i (C a) = q i (C (L x)) := by
  have e := h.silent (C a - x) (by
    intro j hj
    rw [map_sub, ha j hj, sub_self])
  rw [map_sub, sub_eq_zero] at e
  have r := h.invariant hi a
  rw [defect_apply, e, map_sub, sub_eq_zero] at r
  exact r

theorem Landing.exact_window (h : Landing C q S x T U L) :
    (∀ i ∈ S, q i (C (L x)) = q i x) ↔
      ∃ a : Packet D, ∀ i ∈ S, q i (C a) = q i x := by
  refine ⟨fun e => ⟨L x,e⟩, ?_⟩
  rintro ⟨a,ha⟩ i hi
  exact (h.rigid hi a (fun j hj => ha j (h.inside hj))).symm.trans (ha i hi)

/-- At a separating chart, no iteration bound on the final defect can
be manufactured by repeating the return. A failed target is fixed after
one step. This includes zero and one channel charts. -/
theorem Landing.full (h : Landing C q S x T U L)
    (sep : ∀ y : H, (∀ i ∈ S, q i y = 0) → y = 0) :
    (C (L x) = x ↔ ∃ a : Packet D, C a = x) ∧
    (∀ n : ℕ, (defect C L)^[n+1] x = 0 ↔ C (L x) = x) := by
  constructor
  · refine ⟨fun e => ⟨L x,e⟩, ?_⟩
    rintro ⟨a,ha⟩
    apply sub_eq_zero.mp
    apply sep
    intro i hi
    rw [map_sub, h.exact_window.mpr ⟨a,fun j _ => by rw [ha]⟩ i hi, sub_self]
  · intro n
    rw [h.toPinned.iterate, defect_apply, sub_eq_zero, eq_comm]

/-- An integer multiplicity packet on the same addresses, with a
single positive clearing factor. The construction concerns point
coefficients only and makes no assumption about Betti integrality. -/
theorem integral_packet (a : Packet D) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : D →₀ ℤ, ∀ d, (z d : ℚ) = (m : ℚ) * a d := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨1, Nat.zero_lt_one, 0, by simp⟩
  | single d c =>
    refine ⟨c.den, c.den_pos, Finsupp.single d c.num, ?_⟩
    intro j
    by_cases e : j = d
    · subst j
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same, mul_comm, Rat.mul_den_eq_num]
    · simp [Finsupp.single_eq_of_ne e]
  | add a b ha hb =>
    obtain ⟨m,hm,z,hz⟩ := ha
    obtain ⟨n,hn,w,hw⟩ := hb
    refine ⟨m*n, Nat.mul_pos hm hn, n • z + m • w, ?_⟩
    intro j
    simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, hz, hw, Nat.cast_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (n : ℚ) (m : ℚ)]

#print axioms navigate
#print axioms Landing.invariant
#print axioms Landing.cost
#print axioms Landing.rigid
#print axioms Landing.exact_window
#print axioms Landing.full
#print axioms integral_packet
end GSTPermanentDivision
