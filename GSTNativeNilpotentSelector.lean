import GSTNativeRationalSelector

/-! Native finite root correction in nilpotent residual ideals. The actual
divided difference from the original selector gives an exact error
factorization; a single inverse residue suffices through every finite jet. -/
namespace GSTNativeRationalSelector
open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem deltaPow_residue (N : Ideal R) (x' x y' y : R)
    (hx : x' - x ∈ N) (hy : y' - y ∈ N) (n : ℕ) :
    deltaPow x' y' n - deltaPow x y n ∈ N := by
  induction n with
  | zero => simp [deltaPow]
  | succ n ih =>
    have hp : x'^n - x^n ∈ N := by
      rw [selector_pow_sub]
      simpa only [mul_comm] using N.mul_mem_left (deltaPow x' x n) hx
    have h1 := N.mul_mem_left y' ih
    have h2 := N.mul_mem_left (deltaPow x y n) hy
    have h := N.add_mem (N.add_mem hp h1) h2
    simp only [deltaPow]
    convert h using 1 <;> ring

theorem difference_residue (N : Ideal R) (d : ℕ) (c : ℕ → R)
    (x' x y' y : R) (hx : x'-x ∈ N) (hy : y'-y ∈ N) :
    difference d c x' y' - difference d c x y ∈ N := by
  unfold difference
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  rw [← mul_sub]
  exact N.mul_mem_left (c i) (deltaPow_residue N x' x y' y hx hy i)

theorem inverse_residue_transport (N : Ideal R) (d : ℕ) (c : ℕ → R)
    (x₀ v x y : R)
    (hder : 1-v*difference d c x₀ x₀ ∈ N)
    (hx : x-x₀ ∈ N) (hy : y-x₀ ∈ N) :
    1-v*difference d c x y ∈ N := by
  have hd := difference_residue N d c x x₀ y x₀ hx hy
  have h := N.sub_mem hder (N.mul_mem_left v hd)
  convert h using 1 <;> ring

def nativeNewton (d : ℕ) (c : ℕ → R) (x v : R) : R :=
  x - value d c x * v

theorem nativeNewton_factor (d : ℕ) (c : ℕ → R) (x v : R) :
    value d c (nativeNewton d c x v) =
      value d c x * (1-v*difference d c (nativeNewton d c x v) x) := by
  have h := selector_difference d c (nativeNewton d c x v) x
  have he : nativeNewton d c x v - x = -value d c x * v := by
    unfold nativeNewton
    ring
  rw [he] at h
  linear_combination h

theorem nativeNewton_step (N : Ideal R) (d : ℕ) (c : ℕ → R)
    (x₀ v x : R) (k : ℕ)
    (hder : 1-v*difference d c x₀ x₀ ∈ N)
    (hx : x-x₀ ∈ N) (hf : value d c x ∈ N)
    (hfk : value d c x ∈ N^k) :
    nativeNewton d c x v - x₀ ∈ N ∧
    value d c (nativeNewton d c x v) ∈ N ∧
    value d c (nativeNewton d c x v) ∈ N^(k+1) := by
  have hmove : nativeNewton d c x v - x₀ ∈ N := by
    have h := N.sub_mem hx (N.mul_mem_left v hf)
    unfold nativeNewton
    convert h using 1 <;> ring
  have hfactor := inverse_residue_transport N d c x₀ v _ x hder hmove hx
  refine ⟨hmove, ?_, ?_⟩
  · rw [nativeNewton_factor]
    exact N.mul_mem_left (value d c x) hfactor
  · rw [nativeNewton_factor, pow_succ]
    exact Ideal.mul_mem_mul hfk hfactor

theorem nativeNewton_nilpotent_lift (N : Ideal R) (d : ℕ)
    (c : ℕ → R) (x₀ v : R) (m : ℕ)
    (hN : N^m = ⊥) (hf : value d c x₀ ∈ N)
    (hder : 1-v*difference d c x₀ x₀ ∈ N) :
    ∃! x : R, x-x₀ ∈ N ∧ value d c x=0 := by
  have all : ∀ k : ℕ, ∃ x : R, x-x₀ ∈ N ∧
      value d c x ∈ N ∧ value d c x ∈ N^k := by
    intro k
    induction k with
    | zero => exact ⟨x₀, by simp, hf, by simp⟩
    | succ k ih =>
      obtain ⟨x,hx,h1,hk⟩ := ih
      exact ⟨nativeNewton d c x v, nativeNewton_step N d c x₀ v x k hder hx h1 hk⟩
  obtain ⟨x,hx,_,hm⟩ := all m
  rw [hN] at hm
  have hroot : value d c x = 0 := by simpa using hm
  refine ⟨x, ⟨hx,hroot⟩, ?_⟩
  intro y hy
  have hfactor := inverse_residue_transport N d c x₀ v y x hder hy.1 hx
  have hz : (y-x)*difference d c y x = 0 := by
    rw [← selector_difference, hy.2,hroot,sub_self]
  have hfix : y-x = (y-x)*(1-v*difference d c y x) := by
    linear_combination v*hz
  have hpow : ∀ k : ℕ, y-x ∈ N^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hfix, pow_succ]
      exact Ideal.mul_mem_mul ih hfactor
  have h := hpow m
  rw [hN] at h
  exact sub_eq_zero.mp (by simpa using h)

end GSTNativeRationalSelector
