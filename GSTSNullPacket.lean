module
public import GSTSNullCollision
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
A single packet with zero class, arbitrarily many different rows.
An address is either shared by a prescribed family of input differences
or private to at most one such difference. The read sees no address labels.
-/
public section
namespace GSTSConstructionField.NullCollision

variable {I J H : Type*} [Fintype I] [DecidableEq I] [AddCommGroup H]
abbrev Packet (I J : Type*) := (I ⊕ J) → ℤ

def collect (f : I → ℕ → Packet I J) (n : I → ℕ) : Packet I J :=
  ∑ i, ∑ k ∈ Finset.range (n i), f i k

omit [DecidableEq I] in
theorem calibration (cl : Packet I J →+ H) (f : I → ℕ → Packet I J)
    (hf : ∀ i k, cl (f i k) = 0) (n : I → ℕ) :
    cl (collect f n) = 0 := by
  simp [collect, map_sum, hf]

theorem core_value (f : I → ℕ → Packet I J) (n : I → ℕ)
    (hc : ∀ i k, k < n i → ∀ a, f i k (.inl a) = if i = a then 1 else 0)
    (a : I) : collect f n (.inl a) = n a := by
  unfold collect
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · have e : ∑ k ∈ Finset.range (n a), f a k (.inl a) =
        ∑ _k ∈ Finset.range (n a), (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hc _ _ (Finset.mem_range.mp hk), if_pos rfl]
    rw [e]
    simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro k hk
    rw [hc i k (Finset.mem_range.mp hk), if_neg hi]
  · simp

omit [DecidableEq I] in
theorem private_value (f : I → ℕ → Packet I J)
    (hp : ∀ i k b, -1 ≤ f i k (.inr b) ∧ f i k (.inr b) ≤ 1)
    (hu : ∀ b i k a r, f i k (.inr b) ≠ 0 → f a r (.inr b) ≠ 0 →
      i = a ∧ k = r)
    (n : I → ℕ) (b : J) :
    -1 ≤ collect f n (.inr b) ∧ collect f n (.inr b) ≤ 1 := by
  unfold collect
  simp only [Finset.sum_apply]
  by_cases he : ∃ i k, k < n i ∧ f i k (.inr b) ≠ 0
  · obtain ⟨a,r,hr,h⟩ := he
    have u : ∀ i k, f i k (.inr b) ≠ 0 → i = a ∧ k = r :=
      fun i k hk => hu b i k a r hk h
    have e : ∑ i, ∑ k ∈ Finset.range (n i), f i k (.inr b) = f a r (.inr b) := by
      rw [Finset.sum_eq_single a]
      · apply Finset.sum_eq_single r
        · intro k _ hk
          by_contra hn
          exact hk (u a k hn).2
        · simp [hr]
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro k _
        by_contra hn
        exact hi (u i k hn).1
      · simp
    rw [e]
    exact hp a r b
  · have e : ∑ i, ∑ k ∈ Finset.range (n i), f i k (.inr b) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro k hk
      by_contra hn
      exact he ⟨i,k,Finset.mem_range.mp hk,hn⟩
    rw [e]
    decide

/-- Input equalities are on equal-class raw pairs, before any request.
Each pair contributes one shared occurrence and disjoint unit residues.
No class of an output address is specified. -/
theorem many_from_one (cl : Packet I J →+ H) (m : ℕ)
    (pos neg : I → ℕ → Packet I J)
    (hequal : ∀ i k, cl (pos i k) = cl (neg i k))
    (hc : ∀ i k, k < 3^(m+4) → ∀ a, (pos i k - neg i k) (.inl a) = if i = a then 1 else 0)
    (hp : ∀ i k b, -1 ≤ (pos i k - neg i k) (.inr b) ∧
      (pos i k - neg i k) (.inr b) ≤ 1)
    (hu : ∀ b i k a r, (pos i k - neg i k) (.inr b) ≠ 0 →
      (pos a r - neg a r) (.inr b) ≠ 0 → i = a ∧ k = r)
    (s : I → ℕ → Pulse) :
    ∃ n : I → ℕ, (∀ i, 2 ≤ n i ∧ n i+1 < 3^(m+4)) ∧
      let w := collect (fun i k => pos i k - neg i k) n
      cl w = 0 ∧ ∀ j < m, ∀ x : I ⊕ J,
        expose (w x) j = Sum.elim (fun i => signal (s i j)) (fun _ => 0) x := by
  let f := fun i k => pos i k - neg i k
  have hz : ∀ i k, cl (f i k) = 0 := by
    intro i k
    rw [show f i k = pos i k - neg i k by rfl, map_sub, hequal, sub_self]
  have h := fun i => shared_code m (s i)
  let n := fun i => Classical.choose (h i)
  have hn := fun i => Classical.choose_spec (h i)
  refine ⟨n,fun i => ⟨(hn i).1,(hn i).2.1⟩,calibration cl f hz n,?_⟩
  intro j hj a
  cases a with
  | inl i =>
    change expose (collect f n (.inl i)) j = signal (s i j)
    have hc' : ∀ i k, k < n i → ∀ a, f i k (.inl a) = if i = a then 1 else 0 := by
      intro r k hk
      have hnr : n r + 1 < 3^(m+4) := (hn r).2.1
      exact hc r k (by omega)
    rw [core_value f n hc' i]
    exact (hn i).2.2 j hj
  | inr b =>
    exact private_zero _ (private_value f hp hu n b) j

end GSTSConstructionField.NullCollision
#print axioms GSTSConstructionField.NullCollision.calibration
#print axioms GSTSConstructionField.NullCollision.core_value
#print axioms GSTSConstructionField.NullCollision.private_value
#print axioms GSTSConstructionField.NullCollision.many_from_one
