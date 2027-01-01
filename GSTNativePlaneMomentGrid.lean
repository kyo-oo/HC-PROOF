import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
A finite exact moment dictionary for the GST complex tangent frame construction.
Every coordinate is separately quadratic: it occurs at most once in each of
the two Plücker minors. The degree certificate is independent of any assertion
about lifting tangent frames to global algebraic sources.
-/

namespace GSTNativePlaneMomentGrid

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

def GridPoint (t : K) : Prop := t = 0 ∨ t = 1 ∨ t = 2

theorem quadratic_zero_of_three (p : K[X]) (hdeg : p.natDegree ≤ 2)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) (h2 : p.eval 2 = 0) :
    p = 0 := by
  classical
  by_contra hp
  have hsub : ({0, 1, 2} : Finset K) ⊆ p.roots.toFinset := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h
    · subst a
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0)
    · subst a
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h1)
    · subst a
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h2)
  have hcard : ({0, 1, 2} : Finset K).card = 3 := by
    have h02 : (0 : K) ≠ 2 := by norm_num
    have h12 : (1 : K) ≠ 2 := by norm_num
    simp [h02, h12, zero_ne_one]
  have hbound := Finset.card_le_card hsub
  rw [hcard] at hbound
  have hroot := Multiset.toFinset_card_le p.roots
  have hpbound := Polynomial.card_roots' p
  omega

section FiniteGrid

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Actual coordinatewise quadratic certificate: no condition on the target's
nonvanishing or on the existence of a source is inserted here. -/
def SeparateQuadratic (f : (ι → K) → K) : Prop :=
  ∀ (i : ι) (x : ι → K), ∃ p : K[X],
    p.natDegree ≤ 2 ∧ ∀ t : K, p.eval t = f (Function.update x i t)

/-- A Plücker coordinate has this certificate after either substitution
A = U + iV or B = U - iV, since each entry occurs at most once. -/
def SeparateAffine (f : (ι → K) → K) : Prop :=
  ∀ (i : ι) (x : ι → K), ∃ p : K[X],
    p.natDegree ≤ 1 ∧ ∀ t : K, p.eval t = f (Function.update x i t)

theorem affine_product_quadratic (f g : (ι → K) → K)
    (hf : SeparateAffine f) (hg : SeparateAffine g) :
    SeparateQuadratic (fun x => f x * g x) := by
  intro i x
  obtain ⟨p, hp, hpe⟩ := hf i x
  obtain ⟨q, hq, hqe⟩ := hg i x
  refine ⟨p * q, ?_, ?_⟩
  · calc
      (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ 2 := by omega
  · intro t
    rw [eval_mul, hpe, hqe]

theorem quadratic_add (f g : (ι → K) → K)
    (hf : SeparateQuadratic f) (hg : SeparateQuadratic g) :
    SeparateQuadratic (fun x => f x + g x) := by
  intro i x
  obtain ⟨p, hp, hpe⟩ := hf i x
  obtain ⟨q, hq, hqe⟩ := hg i x
  refine ⟨p + q, ?_, ?_⟩
  · exact (natDegree_add_le p q).trans (max_le hp hq)
  · intro t
    rw [eval_add, hpe, hqe]

theorem quadratic_const_mul (a : K) (f : (ι → K) → K)
    (hf : SeparateQuadratic f) :
    SeparateQuadratic (fun x => a * f x) := by
  intro i x
  obtain ⟨p, hp, hpe⟩ := hf i x
  refine ⟨C a * p, (natDegree_C_mul_le a p).trans hp, ?_⟩
  intro t
  rw [eval_mul, eval_C, hpe]

open scoped BigOperators in
/-- Any weighted finite bilinear moment of separately affine coordinates is
separately quadratic. This is the certificate required by grid_vanishing. -/
theorem bilinear_moment_quadratic {σ : Type*} (S : Finset σ)
    (a : σ → K) (f g : σ → (ι → K) → K)
    (hf : ∀ j ∈ S, SeparateAffine (f j))
    (hg : ∀ j ∈ S, SeparateAffine (g j)) :
    SeparateQuadratic (fun x => ∑ j ∈ S, a j * (f j x * g j x)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro i x
    exact ⟨0, by simp, by simp⟩
  | @insert j S hj ih =>
    have hhead := quadratic_const_mul (a j) _ (affine_product_quadratic
      (f j) (g j) (hf j (Finset.mem_insert_self j S))
      (hg j (Finset.mem_insert_self j S)))
    have htail := ih
      (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hg k (Finset.mem_insert_of_mem hk))
    simpa [Finset.sum_insert hj] using quadratic_add _ _ hhead htail

theorem grid_vanishing (f : (ι → K) → K) (hline : SeparateQuadratic f)
    (hgrid : ∀ x : ι → K, (∀ i, GridPoint (x i)) → f x = 0) :
    ∀ x : ι → K, f x = 0 := by
  classical
  have free : ∀ S : Finset ι, ∀ x : ι → K,
      (∀ j ∉ S, GridPoint (x j)) → f x = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      exact hgrid x (fun j => hx j (by simp))
    | @insert i S hi ih =>
      intro x hx
      obtain ⟨p, hp, he⟩ := hline i x
      have hzero : ∀ t : K, GridPoint t → f (Function.update x i t) = 0 := by
        intro t ht
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j
          simpa using ht
        · rw [Function.update_of_ne hji]
          exact hx j (by simp [hji, hj])
      have h0 : p.eval 0 = 0 := (he 0).trans (hzero 0 (Or.inl rfl))
      have h1 : p.eval 1 = 0 := (he 1).trans (hzero 1 (Or.inr (Or.inl rfl)))
      have h2 : p.eval 2 = 0 := (he 2).trans (hzero 2 (Or.inr (Or.inr rfl)))
      have hpz := quadratic_zero_of_three p hp h0 h1 h2
      have heq : f x = p.eval (x i) := by
        simpa using (he (x i)).symm
      rw [heq, hpz, eval_zero]
  intro x
  exact free Finset.univ x (by simp)

/-- Exact finite grid specialization for a genuinely nonzero moment. -/
theorem grid_nonzero (f : (ι → K) → K) (hline : SeparateQuadratic f)
    (x : ι → K) (hx : f x ≠ 0) :
    ∃ y : ι → K, (∀ i, GridPoint (y i)) ∧ f y ≠ 0 := by
  classical
  by_contra hn
  apply hx
  apply grid_vanishing f hline
  intro y hy
  by_contra hyz
  exact hn ⟨y, hy, hyz⟩

end FiniteGrid
end GSTNativePlaneMomentGrid
