module
public import GSTSConstructionField

/-! Connect the finite computation to the uncompressed rows of the
seven-axis graph, with D = 3^p. The carry, digit and boundary jump
are the formulas of GSTCanonicalSevenAxisBridge and Equation III. -/
public section
namespace GSTSConstructionField
def carry (E D : ℕ) := 4 * (E % D) / D
def digit (E D : ℕ) := E / D % 3
def J (E D : ℕ) := jump (carry E D) (digit E D)
def flux (E D A : ℕ) : ℤ := J (A*E) D - (A : ℤ) * J E D

theorem scaled (E D A : ℕ) (hp : 0 < D) :
    A*E/D = A*(E%D)/D + A*(E/D) := by
  have h : A*E = A*(E%D) + D*(A*(E/D)) := by
    calc
      _ = A*(E%D + D*(E/D)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [h, Nat.add_mul_div_left _ _ hp]

theorem unscale (R D a b : ℕ) (hb : 0 < b) :
    (a*b)*R/D/b = a*R/D := by
  rw [Nat.div_div_eq_div_mul, show (a*b)*R = b*(a*R) by ring,
    Nat.mul_comm D b, Nat.mul_div_mul_left _ _ hb]

theorem uncompress (E D : ℕ) (hp : 0 < D) :
    carry E D = cell E D/16 ∧
    carry (4*E) D = cell E D/4%4 ∧
    carry (16*E) D = cell E D%4 ∧
    digit (4*E) D = (cell E D/16+4*digit E D)%3 ∧
    digit (16*E) D = (cell E D/4+16*digit E D)%3 := by
  have a : cell E D/16 = 4*(E%D)/D := unscale _ _ 4 16 (by decide)
  have b : cell E D/4 = 16*(E%D)/D := unscale _ _ 16 4 (by decide)
  have h := scaled E D 4 hp
  have k := scaled E D 16 hp
  have l := scaled E D 64 hp
  have c := scaled (4*E) D 4 hp
  have f := scaled (16*E) D 4 hp
  rw [← Nat.mul_assoc, show 4*4=16 by decide] at c
  rw [← Nat.mul_assoc, show 4*16=64 by decide] at f
  have h4 : 4*(E%D)/D < 4 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have := Nat.mod_lt E hp
    omega
  have h16 : 16*(E%D)/D < 16 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have := Nat.mod_lt E hp
    omega
  unfold carry digit
  unfold cell at *
  omega

theorem field_eq_graph (E D : ℕ) (hp : 0 < D) :
    field E D = read (flux E D 4) (flux E D 16) := by
  obtain ⟨a,b,c,h,k⟩ := uncompress E D hp
  unfold flux J
  rw [a,b,c,h,k]
  rfl

theorem physical_construction (n : ℕ) (s : ℕ → Pulse) :
    ∃ K < 3^n, ∀ i < n, read (flux (4^K) (3^(i+1)) 4)
      (flux (4^K) (3^(i+1)) 16) = s i := by
  obtain ⟨K,hK,h⟩ := construct n s
  refine ⟨K,hK,fun i hi => ?_⟩
  rw [← field_eq_graph _ _ (Nat.pow_pos (by decide))]
  exact h i hi

end GSTSConstructionField
#print axioms GSTSConstructionField.field_eq_graph
#print axioms GSTSConstructionField.physical_construction
