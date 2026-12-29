module
public import GSTSConstructionField
public import Mathlib.Algebra.Field.Rat

/-! Both channels of a rational S scalar are interleaved on the
same exponent. All arithmetic is exact, with no infinite carries. -/
public section
namespace GSTSConstructionField

def number : Pulse → ℤ
  | .minus => -1
  | .idle => 0
  | .plus => 1

def tower (s : ℕ → Pulse) : ℕ → ℤ
  | 0 => 0
  | n+1 => number (s 0) + 3 * tower (fun i => s (i+1)) n

theorem agree {s t : ℕ → Pulse} {n : ℕ} (h : ∀ i < n, s i = t i) :
    tower s n = tower t n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [tower, tower, h 0 (by omega)]
    rw [ih (s := fun i => s (i+1)) (t := fun i => t (i+1)) (fun i hi => h _ (by omega))]

theorem balanced (n : ℕ) (x : ℤ) (h : -(3:ℤ)^n < 2*x ∧ 2*x < (3:ℤ)^n) :
    ∃ s, tower s n = x := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨fun _ => .idle, by rw [tower]; omega⟩
  | succ n ih =>
    rw [pow_succ] at h
    have ho : ∀ m : ℕ, (3:ℤ)^m % 2 = 1 := by
      intro m
      induction m with
      | zero => decide
      | succ m hm =>
        rw [pow_succ, Int.mul_emod, hm]
        decide
    have hn := ho n
    have e : ∃ d : Pulse, ∃ y : ℤ, x = number d + 3*y ∧
        -(3:ℤ)^n < 2*y ∧ 2*y < (3:ℤ)^n := by
      by_cases a : x%3 = 0
      · exact ⟨.idle, x/3, by simp only [number]; omega⟩
      by_cases b : x%3 = 1
      · exact ⟨.plus, x/3, by simp only [number]; omega⟩
      · exact ⟨.minus, x/3+1, by simp only [number]; omega⟩
    obtain ⟨d,y,hy,hr⟩ := e
    obtain ⟨s,hs⟩ := ih y hr
    let t : ℕ → Pulse := fun i => match i with
      | 0 => d
      | j+1 => s j
    refine ⟨t,?_⟩
    change number d + 3*tower s n = x
    rw [hs,hy]

def channel (K a n : ℕ) := tower (fun i => row K (2*i+a)) n

theorem interleave (n : ℕ) (s t : ℕ → Pulse) :
    ∃ K < 3^(2*n), channel K 0 n = tower s n ∧ channel K 1 n = tower t n := by
  let w : ℕ → Pulse := fun j => if j%2 = 0 then s (j/2) else t (j/2)
  obtain ⟨K,hK,h⟩ := construct (2*n) w
  refine ⟨K,hK,?_,?_⟩
  · apply agree
    intro i hi
    rw [h _ (by omega)]
    unfold w
    rw [if_pos (by omega),show (2*i+0)/2=i by omega]
  · apply agree
    intro i hi
    rw [h _ (by omega)]
    unfold w
    rw [if_neg (by omega),show (2*i+1)/2=i by omega]

theorem grows (n : ℕ) : 2*(n : ℤ) < (3:ℤ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    omega

def scalar (K n : ℕ) : ℚ := (channel K 0 n : ℚ) / (channel K 1 n : ℚ)

theorem rational_field (r : ℚ) :
    ∃ n K : ℕ, K < 3^(2*n) ∧ 0 < channel K 1 n ∧ scalar K n = r := by
  let n := r.num.natAbs + r.den
  have h := grows n
  obtain ⟨s,hs⟩ := balanced n r.num (by unfold n at *; omega)
  obtain ⟨t,ht⟩ := balanced n r.den (by unfold n at *; omega)
  obtain ⟨K,hK,h0,h1⟩ := interleave n s t
  rw [hs] at h0
  rw [ht] at h1
  refine ⟨n,K,hK,?_,?_⟩
  · rw [h1]
    exact_mod_cast r.den_pos
  · unfold scalar
    rw [h0,h1,Int.cast_natCast]
    exact Rat.num_div_den r

end GSTSConstructionField
#print axioms GSTSConstructionField.balanced
#print axioms GSTSConstructionField.interleave
#print axioms GSTSConstructionField.rational_field
