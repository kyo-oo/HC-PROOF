import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact weighted multiroot torsion contact Gram.
The actual smooth simultaneous-root geometry supplies the carrier bank,
symmetry, positive weights and generating phases independently. This file
proves the energy and kernel; it does not prove universal source birth. -/
namespace GSTNativeMultiRootTorsionGram
open scoped BigOperators

variable {A : Type*} [Fintype A]

def gramRead (W : A → A → ℚ) (b : A → ℚ) (a : A) : ℚ :=
  ∑ c, W a c * (b c - b a)

def gramEnergy (W : A → A → ℚ) (b : A → ℚ) : ℚ :=
  ∑ a, b a * gramRead W b a

def edgeEnergy (W : A → A → ℚ) (b : A → ℚ) : ℚ :=
  ∑ a, ∑ c, W a c * (b c - b a)^2

/-- Negative weighted graph Laplacian, with each pair counted twice. -/
theorem gram_energy (W : A → A → ℚ) (b : A → ℚ)
    (hs : ∀ a c, W a c = W c a) :
    2 * gramEnergy W b = -edgeEnergy W b := by
  classical
  have hread : gramEnergy W b = ∑ a, ∑ c, b a * (W a c * (b c - b a)) := by
    simp only [gramEnergy, gramRead, Finset.mul_sum]
  have hswap : (∑ a, ∑ c, b c * (W c a * (b a - b c))) =
      ∑ a, ∑ c, b a * (W a c * (b c - b a)) := by
    rw [Finset.sum_comm]
  rw [hread]
  calc
    2 * (∑ a, ∑ c, b a * (W a c * (b c - b a))) =
        (∑ a, ∑ c, b a * (W a c * (b c - b a))) +
        (∑ a, ∑ c, b c * (W c a * (b a - b c))) := by rw [hswap]; ring
    _ = ∑ a, ∑ c, (b a * (W a c * (b c - b a)) +
        b c * (W c a * (b a - b c))) := by simp only [Finset.sum_add_distrib]
    _ = -edgeEnergy W b := by
      unfold edgeEnergy
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rw [hs c a]
      ring

theorem edge_energy_nonneg (W : A → A → ℚ) (b : A → ℚ)
    (hw : ∀ a c, 0 ≤ W a c) : 0 ≤ edgeEnergy W b := by
  unfold edgeEnergy
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (hw a c) (sq_nonneg _)

theorem gram_nonpos (W : A → A → ℚ) (b : A → ℚ)
    (hs : ∀ a c, W a c = W c a) (hw : ∀ a c, 0 ≤ W a c) :
    gramEnergy W b ≤ 0 := by
  linarith [gram_energy W b hs, edge_energy_nonneg W b hw]

/-- Zero Gram energy forces equality across each genuine positive contact. -/
theorem zero_energy_edge_equal (W : A → A → ℚ) (b : A → ℚ)
    (hs : ∀ a c, W a c = W c a) (hw : ∀ a c, 0 ≤ W a c)
    (hz : gramEnergy W b = 0) (a c : A) (hc : 0 < W a c) :
    b a = b c := by
  classical
  have he : edgeEnergy W b = 0 := by linarith [gram_energy W b hs]
  unfold edgeEnergy at he
  have hrow : (∑ t, W a t * (b t - b a)^2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun t _ => mul_nonneg (hw j t) (sq_nonneg _)).mp he a (Finset.mem_univ a)
  have hterm : W a c * (b c - b a)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (hw a t) (sq_nonneg _)).mp
      hrow c (Finset.mem_univ c)
  have hsq : (b c - b a)^2 = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hc)
  nlinarith

section Cayley
variable [AddCommGroup A]
variable {J : Type*} [Fintype J]

/-- Contact weight from all simultaneous-root collapsing phase subgroups. -/
noncomputable def cayleyWeight (K : J → AddSubgroup A) (w : J → ℚ)
    (a c : A) : ℚ := by
  classical
  exact ∑ i, if c - a ∈ K i then w i else 0

theorem cayley_weight_symm (K : J → AddSubgroup A) (w : J → ℚ) (a c : A) :
    cayleyWeight K w a c = cayleyWeight K w c a := by
  classical
  unfold cayleyWeight
  apply Finset.sum_congr rfl
  intro i _
  have hmem : c - a ∈ K i ↔ a - c ∈ K i := by
    constructor <;> intro h
    · simpa only [neg_sub] using (K i).neg_mem h
    · simpa only [neg_sub] using (K i).neg_mem h
  simp only [hmem]

theorem cayley_weight_nonneg (K : J → AddSubgroup A) (w : J → ℚ)
    (hw : ∀ i, 0 < w i) (a c : A) : 0 ≤ cayleyWeight K w a c := by
  classical
  unfold cayleyWeight
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_of_lt (hw i)
  · exact le_rfl

theorem cayley_weight_positive (K : J → AddSubgroup A) (w : J → ℚ)
    (hw : ∀ i, 0 < w i) (i : J) (a c : A) (hc : c - a ∈ K i) :
    0 < cayleyWeight K w a c := by
  classical
  unfold cayleyWeight
  have hle : (if c - a ∈ K i then w i else 0) ≤
      ∑ j, if c - a ∈ K j then w j else 0 :=
    Finset.single_le_sum (f := fun j => if c - a ∈ K j then w j else 0) (fun j _ => by
      split
      · exact le_of_lt (hw j)
      · exact le_rfl) (Finset.mem_univ i)
  rw [if_pos hc] at hle
  exact lt_of_lt_of_le (hw i) hle

/-- Translation periods of an actual finite native phase bank. -/
def periods (b : A → ℚ) : AddSubgroup A where
  carrier := {h | ∀ a, b (a + h) = b a}
  zero_mem' := by intro a; simp
  add_mem' := by
    intro x y hx hy a
    change (∀ a, b (a + x) = b a) at hx
    change (∀ a, b (a + y) = b a) at hy
    change b (a + (x + y)) = b a
    rw [← add_assoc, hy, hx]
  neg_mem' := by
    intro x hx a
    change (∀ a, b (a + x) = b a) at hx
    change b (a + -x) = b a
    have h := hx (a + -x)
    simpa [add_assoc] using h.symm

/-- Generation of the quotient phase bank by the collapsing root axes
forces the true contact Gram kernel to consist only of constants. -/
theorem cayley_energy_zero_iff_constant (K : J → AddSubgroup A) (w : J → ℚ)
    (hw : ∀ i, 0 < w i)
    (hg : AddSubgroup.closure {x : A | ∃ i, x ∈ K i} = ⊤)
    (b : A → ℚ) :
    gramEnergy (cayleyWeight K w) b = 0 ↔ ∀ a c, b a = b c := by
  constructor
  · intro hz
    have hgen : AddSubgroup.closure {x : A | ∃ i, x ∈ K i} ≤ periods b := by
      apply (AddSubgroup.closure_le _).mpr
      rintro t ⟨i,ht⟩
      change ∀ a, b (a + t) = b a
      intro a
      have hc : a + t - a ∈ K i := by simpa using ht
      exact (zero_energy_edge_equal (cayleyWeight K w) b
        (cayley_weight_symm K w) (cayley_weight_nonneg K w hw) hz
        a (a+t) (cayley_weight_positive K w hw i a (a+t) hc)).symm
    rw [hg] at hgen
    intro a c
    have hp : c - a ∈ periods b := hgen trivial
    change ∀ d, b (d + (c - a)) = b d at hp
    simpa [add_sub_cancel_left] using (hp a).symm
  · intro hb
    have hzero : ∀ a, gramRead (cayleyWeight K w) b a = 0 := by
      intro a
      unfold gramRead
      apply Finset.sum_eq_zero
      intro c _
      rw [hb c a, sub_self, mul_zero]
    simp only [gramEnergy, hzero, mul_zero, Finset.sum_const_zero]

theorem cayley_kernel (K : J → AddSubgroup A) (w : J → ℚ)
    (hw : ∀ i, 0 < w i)
    (hg : AddSubgroup.closure {x : A | ∃ i, x ∈ K i} = ⊤)
    (b : A → ℚ) :
    (∀ a, gramRead (cayleyWeight K w) b a = 0) ↔ ∀ a c, b a = b c := by
  constructor
  · intro hb
    apply (cayley_energy_zero_iff_constant K w hw hg b).mp
    simp only [gramEnergy,hb,mul_zero,Finset.sum_const_zero]
  · intro hc a
    unfold gramRead
    apply Finset.sum_eq_zero
    intro c _
    rw [hc c a, sub_self, mul_zero]

theorem zero_sum_constant (b : A → ℚ) (hs : ∑ a, b a = 0)
    (hc : ∀ a c, b a = b c) : b = 0 := by
  classical
  funext a
  change b a = 0
  have he : (∑ c : A, b c) = ∑ _c : A, b a :=
    Finset.sum_congr rfl fun c _ => hc c a
  have hm : (Fintype.card A : ℚ) * b a = 0 := by
    rw [hs] at he
    simpa [Finset.sum_const,nsmul_eq_mul] using he.symm
  have hcard : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
  have hq : 0 < (Fintype.card A : ℚ) := by exact_mod_cast hcard
  exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hq)

/-- All nonzero zero-sum primitive contrasts have strictly negative
Gram energy, witnessed by genuine positive branch intersections. -/
theorem primitive_contrast_negative (K : J → AddSubgroup A) (w : J → ℚ)
    (hw : ∀ i, 0 < w i)
    (hg : AddSubgroup.closure {x : A | ∃ i, x ∈ K i} = ⊤)
    (b : A → ℚ) (hs : ∑ a, b a = 0) (hb : b ≠ 0) :
    gramEnergy (cayleyWeight K w) b < 0 := by
  have hn := gram_nonpos (cayleyWeight K w) b
    (cayley_weight_symm K w) (cayley_weight_nonneg K w hw)
  refine lt_of_le_of_ne hn ?_
  intro he
  exact hb (zero_sum_constant b hs ((cayley_energy_zero_iff_constant K w hw hg b).mp he))

end Cayley

#print axioms gram_energy
#print axioms zero_energy_edge_equal
#print axioms cayley_kernel
#print axioms primitive_contrast_negative
end GSTNativeMultiRootTorsionGram
