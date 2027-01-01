import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
A unit Gaussian phase grid for separately mixed-affine functions of a genuine
complex coordinate and its conjugate.  Unlike the real quadratic grid, this
uses four points per complex coordinate, all of modulus at most one.  Geometry
and sparse support for a chosen graph minor are independent inputs.
-/
namespace GSTNativeGaussianPhaseGrid
open Complex

def Grid (z : ℂ) : Prop := z = 0 ∨ z = 1 ∨ z = -1 ∨ z = I

def mixed (a b c d z : ℂ) : ℂ := a + b*z + c*star z + d*(z*star z)

theorem four_point_zero (a b c d : ℂ)
    (h0 : mixed a b c d 0 = 0) (hp : mixed a b c d 1 = 0)
    (hm : mixed a b c d (-1) = 0) (hi : mixed a b c d I = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a = 0 := by simpa [mixed] using h0
  subst a
  have h1 : b + c + d = 0 := by simpa [mixed] using hp
  have h2 : -b - c + d = 0 := by
    simpa [mixed, sub_eq_add_neg] using hm
  have hd : d = 0 := by linear_combination (h1 + h2) / 2
  subst d
  have hbc : b + c = 0 := by simpa using h1
  have hI : b*I - c*I = 0 := by simpa [mixed, sub_eq_add_neg] using hi
  have hminus : b - c = 0 := by
    have hz : (b-c)*I = 0 := by linear_combination hI
    exact (mul_eq_zero.mp hz).resolve_right I_ne_zero
  have hb : b = 0 := by linear_combination (hbc+hminus) / 2
  have hc : c = 0 := by linear_combination (hbc-hminus) / 2
  exact ⟨rfl,hb,hc,rfl⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

def SeparateMixed (f : (J → ℂ) → ℂ) : Prop :=
  ∀ (j : J) (x : J → ℂ), ∃ a b c d : ℂ,
    ∀ z, mixed a b c d z = f (Function.update x j z)

def SeparateAffine (f : (J → ℂ) → ℂ) : Prop :=
  ∀ (j : J) (x : J → ℂ), ∃ a b : ℂ,
    ∀ z, a+b*z = f (Function.update x j z)

theorem affine_pair_mixed (f g : (J → ℂ) → ℂ)
    (hf : SeparateAffine f) (hg : SeparateAffine g) :
    SeparateMixed (fun x => f x * star (g x)) := by
  intro j x
  obtain ⟨a,b,ha⟩ := hf j x
  obtain ⟨c,d,hc⟩ := hg j x
  refine ⟨a*star c,b*star c,a*star d,b*star d,?_⟩
  intro z
  dsimp only
  rw [← ha z, ← hc z]
  simp [mixed]
  ring

theorem mixed_add (f g : (J → ℂ) → ℂ)
    (hf : SeparateMixed f) (hg : SeparateMixed g) :
    SeparateMixed (fun x => f x + g x) := by
  intro j x
  obtain ⟨a,b,c,d,he⟩ := hf j x
  obtain ⟨a',b',c',d',he'⟩ := hg j x
  refine ⟨a+a',b+b',c+c',d+d',?_⟩
  intro z
  dsimp only
  rw [← he z, ← he' z]
  unfold mixed
  ring

theorem mixed_const_mul (a : ℂ) (f : (J → ℂ) → ℂ)
    (hf : SeparateMixed f) : SeparateMixed (fun x => a*f x) := by
  intro j x
  obtain ⟨b,c,d,e,he⟩ := hf j x
  refine ⟨a*b,a*c,a*d,a*e,?_⟩
  intro z
  dsimp only
  rw [← he z]
  unfold mixed
  ring

open scoped BigOperators in
theorem mixed_moment {K : Type*} (S : Finset K)
    (a : K → ℂ) (f g : K → (J → ℂ) → ℂ)
    (hf : ∀ j ∈ S, SeparateAffine (f j))
    (hg : ∀ j ∈ S, SeparateAffine (g j)) :
    SeparateMixed (fun x => ∑ j ∈ S, a j * (f j x * star (g j x))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j x
    exact ⟨0,0,0,0,by simp [mixed]⟩
  | @insert k S hk ih =>
    have hhead := mixed_const_mul (a k) _ (affine_pair_mixed
      (f k) (g k) (hf k (Finset.mem_insert_self k S))
      (hg k (Finset.mem_insert_self k S)))
    have htail := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hk] using mixed_add _ _ hhead htail

theorem grid_normSq_le (z : ℂ) (hz : Grid z) : Complex.normSq z ≤ 1 := by
  rcases hz with h | h | h | h <;> subst z <;> norm_num

open scoped BigOperators in
theorem sparse_column_bound (z : J → ℂ) (hz : ∀ j, Grid (z j))
    (hcard : ((Finset.univ : Finset J).filter (fun j => z j ≠ 0)).card ≤ 2) :
    1 + ∑ j, Complex.normSq (z j) ≤ 3 := by
  classical
  have heq : (∑ j : J, Complex.normSq (z j)) =
      ∑ j ∈ (Finset.univ : Finset J).filter (fun j => z j ≠ 0), Complex.normSq (z j) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : z j = 0 <;> simp [h]
  rw [heq]
  have hle := Finset.sum_le_sum (f := fun j => Complex.normSq (z j))
    (g := fun _ => (1 : ℝ))
    (fun j _ => grid_normSq_le (z j) (hz j))
    (s := (Finset.univ : Finset J).filter (fun j => z j ≠ 0))
  simp at hle
  have hc : (((Finset.univ : Finset J).filter (fun j => z j ≠ 0)).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  linarith

theorem grid_vanishing (f : (J → ℂ) → ℂ) (hf : SeparateMixed f)
    (hg : ∀ x : J → ℂ, (∀ j, Grid (x j)) → f x = 0) :
    ∀ x, f x = 0 := by
  classical
  have free : ∀ S : Finset J, ∀ x : J → ℂ,
      (∀ j ∉ S, Grid (x j)) → f x = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      exact hg x (fun j => hx j (by simp))
    | @insert j S hj ih =>
      intro x hx
      obtain ⟨a,b,c,d,he⟩ := hf j x
      have hzero : ∀ z, Grid z → mixed a b c d z = 0 := by
        intro z hz
        rw [he]
        apply ih
        intro k hk
        by_cases hkj : k = j
        · subst k
          simpa using hz
        · rw [Function.update_of_ne hkj]
          exact hx k (by simp [hkj,hk])
      obtain ⟨ha,hb,hc,hd⟩ := four_point_zero a b c d
        (hzero 0 (Or.inl rfl)) (hzero 1 (Or.inr (Or.inl rfl)))
        (hzero (-1) (Or.inr (Or.inr (Or.inl rfl))))
        (hzero I (Or.inr (Or.inr (Or.inr rfl))))
      have hx' := he (x j)
      simpa [mixed,ha,hb,hc,hd] using hx'.symm
  intro x
  exact free Finset.univ x (by simp)

theorem grid_nonzero (f : (J → ℂ) → ℂ) (hf : SeparateMixed f)
    (x : J → ℂ) (hx : f x ≠ 0) :
    ∃ y : J → ℂ, (∀ j, Grid (y j)) ∧ f y ≠ 0 := by
  classical
  by_contra hn
  apply hx
  apply grid_vanishing f hf
  intro y hy
  by_contra hyz
  exact hn ⟨y,hy,hyz⟩

end GSTNativeGaussianPhaseGrid

#print axioms GSTNativeGaussianPhaseGrid.four_point_zero
#print axioms GSTNativeGaussianPhaseGrid.affine_pair_mixed
#print axioms GSTNativeGaussianPhaseGrid.mixed_add
#print axioms GSTNativeGaussianPhaseGrid.mixed_const_mul
#print axioms GSTNativeGaussianPhaseGrid.mixed_moment
#print axioms GSTNativeGaussianPhaseGrid.grid_normSq_le
#print axioms GSTNativeGaussianPhaseGrid.sparse_column_bound
#print axioms GSTNativeGaussianPhaseGrid.grid_vanishing
#print axioms GSTNativeGaussianPhaseGrid.grid_nonzero
