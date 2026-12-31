module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Group.Units.Basic

/-!
# Signed incidence across a chain of GST worlds

The two-edge source of GSTPolarizedHodgeResidualEnergy is the case
p = 2, q = 2. At every edge impose the divisor and a sheet ratio.
The following elimination works over all commutative test rings, even
with nilpotents. The global projective gluing is treated separately.
-/

public section
namespace GSTIncidenceFold
variable {R : Type*} [CommRing R]

/-- Successive branch equations differ by the equation of the next divisor. -/
def level (q : ℕ) (a : R) (s g : ℕ → R) (k : ℕ) : R :=
  a ^ q + ∑ i ∈ Finset.range k, s i * g i

theorem jump (q : ℕ) (a : R) (s g : ℕ → R) (k : ℕ) :
    level q a s g (k+1) = level q a s g k + s k * g k := by
  simp only [level, Finset.sum_range_succ, add_assoc]

/-- After imposing the first k divisors all k branch values agree. -/
theorem level_on_cut (q : ℕ) (a : R) (s g : ℕ → R) (k : ℕ)
    (hs : ∀ i < k, s i = 0) : level q a s g k = a ^ q := by
  unfold level
  rw [Finset.sum_eq_zero (fun i hi => by rw [hs i (Finset.mem_range.mp hi), zero_mul]),
    add_zero]

def path (a : R) (c : ℕ → R) (k : ℕ) : R :=
  a * ∏ i ∈ Finset.range k, c i

theorem path_step (a : R) (c : ℕ → R) (k : ℕ) :
    path a c (k+1) = path a c k * c k := by
  simp only [path, Finset.prod_range_succ, mul_assoc]

/-- The two ends are fixed. Only the p - 1 interior sheets are free.
Beyond p the path is extended constantly to make literal uniqueness
independent of any choice of coordinates outside the window. -/
def Sheet (p q : ℕ) (a b : R) (s g c t : ℕ → R) : Prop :=
  t 0 = a ∧ t p = b ∧
  (∀ i < p, s i = 0) ∧
  (∀ i ≤ p, t i ^ q = level q a s g i) ∧
  (∀ i < p, t (i+1) = t i * c i) ∧
  (∀ i, p ≤ i → t i = b)

variable {p q : ℕ} {a b : R} {s g c t : ℕ → R}

theorem Sheet.prefix (h : Sheet p q a b s g c t) (k : ℕ) (hk : k ≤ p) :
    t k = path a c k := by
  induction k with
  | zero => simp [path, h.1]
  | succ k ih =>
    rw [h.2.2.2.2.1 k hk, ih (Nat.le_of_succ_le hk), path_step]

theorem Sheet.endpoint (h : Sheet p q a b s g c t) :
    b = path a c p :=
  h.2.1.symm.trans (h.prefix p le_rfl)

theorem path_power (a : R) (hc : ∀ i < p, c i ^ q = 1)
    (k : ℕ) (hk : k ≤ p) : path a c k ^ q = a ^ q := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [path_step, mul_pow, hc k hk, mul_one, ih (Nat.le_of_succ_le hk)]

/-- Eliminate the interior sheets. On the right are only equations
in the base ring. There is exactly one lift, including at branch zeros. -/
theorem unique_sheet (hc : ∀ i < p, c i ^ q = 1) :
    (∃! t : ℕ → R, Sheet p q a b s g c t) ↔
      (∀ i < p, s i = 0) ∧ b = path a c p := by
  constructor
  · rintro ⟨t,h,_⟩
    exact ⟨h.2.2.1,h.endpoint⟩
  · rintro ⟨hs,hb⟩
    let u : ℕ → R := fun i => path a c (min i p)
    have pref (i : ℕ) (hi : i ≤ p) : u i = path a c i := by
      dsimp [u]
      rw [min_eq_left hi]
    have tail' (i : ℕ) (hi : p ≤ i) : u i = b := by
      dsimp [u]
      rw [min_eq_right hi, ← hb]
    refine ⟨u, ⟨?_, tail' p le_rfl, hs, ?_, ?_, tail'⟩, ?_⟩
    · rw [pref 0 (Nat.zero_le _)]
      simp [path]
    · intro i hi
      rw [pref i hi, path_power a hc i hi,
        level_on_cut q a s g i (fun j hj => hs j (lt_of_lt_of_le hj hi))]
    · intro i hi
      rw [pref (i+1) hi, pref i (Nat.le_of_lt hi), path_step]
    · intro t ht
      funext i
      rcases le_total i p with hi | hi
      · exact (ht.prefix i hi).trans (pref i hi).symm
      · exact (ht.2.2.2.2.2 i hi).trans (tail' i hi).symm

/-- Division is unnecessary. The neutral sheet selects equality
of the two given sections over the full scheme intersection. -/
theorem neutral_sheet (p q : ℕ) (a b : R) (s g : ℕ → R) :
    (∃! t : ℕ → R, Sheet p q a b s g (fun _ => 1) t) ↔
      (∀ i < p, s i = 0) ∧ b = a := by
  rw [unique_sheet (fun _ _ => one_pow q)]
  simp [path]

/-- Along any path the deck changes at interior vertices telescope.
Here r i is a unit of the test ring. -/
theorem interior_cancels (p : ℕ) (c : ℕ → R) (r : ℕ → Rˣ) :
    (∏ i ∈ Finset.range p, ((↑((r i)⁻¹) : R) * c i * (r (i+1) : R))) =
      (↑((r 0)⁻¹) : R) * (∏ i ∈ Finset.range p, c i) * (r p : R) := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Finset.prod_range_succ]
    simp only [mul_assoc, ← mul_assoc (r k : R) (↑((r k)⁻¹) : R),
      Units.mul_inv, one_mul]

#print axioms jump
#print axioms unique_sheet
#print axioms neutral_sheet
#print axioms interior_cancels
end GSTIncidenceFold
