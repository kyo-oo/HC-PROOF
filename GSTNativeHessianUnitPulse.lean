import GSTNativeJacobianPulse
open scoped BigOperators
namespace GSTNativeJacobianPulse
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem hessian_rows_span (x g : I → R) (A B : I → I → R)
    (rows : ∀ i, g i = ∑ j, A i j * x j)
    (inv : ∀ k j, (∑ i, B k i * A i j) = if k = j then 1 else 0) :
    Ideal.span (Set.range g) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [rows i]
    apply Submodule.sum_mem
    intro j hj
    exact (Ideal.span (Set.range x)).mul_mem_left _ (Ideal.subset_span ⟨j,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have h : (∑ i, B k i * g i) = x k := by
      calc
        _ = ∑ i, ∑ j, B k i * A i j * x j := by simp only [rows, Finset.mul_sum, mul_assoc]
        _ = ∑ j, ∑ i, B k i * A i j * x j := Finset.sum_comm
        _ = ∑ j, (∑ i, B k i * A i j) * x j := by simp only [Finset.sum_mul]
        _ = x k := by simp [inv, eq_comm]
    rw [← h]
    apply Submodule.sum_mem
    intro i hi
    exact (Ideal.span (Set.range g)).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)

theorem unit_normal_hessian_jacIdeal (f : R) (x g : I → R) (A B : I → I → R)
    (hf : f ∈ Ideal.span (Set.range x))
    (rows : ∀ i, g i = ∑ j, A i j * x j)
    (inv : ∀ k j, (∑ i, B k i * A i j) = if k = j then 1 else 0) :
    jacIdeal f g = Ideal.span (Set.range x) := by
  have e := hessian_rows_span x g A B rows inv
  rw [← e] at hf
  rw [jacIdeal_eq_rows f g hf, e]

theorem unit_normal_hessian_full_jacIdeal {D : Type*}
    (f : R) (x : I → R) (g : D → R) (sel : I → D)
    (A B : I → I → R) (hf : f ∈ Ideal.span (Set.range x))
    (hall : ∀ d, g d ∈ Ideal.span (Set.range x))
    (rows : ∀ i, g (sel i) = ∑ j, A i j * x j)
    (inv : ∀ k j, (∑ i, B k i * A i j) = if k = j then 1 else 0) :
    jacIdeal f g = Ideal.span (Set.range x) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz | hz
    · have h : z = f := by simpa using hz
      subst z
      exact hf
    · rcases hz with ⟨d,rfl⟩
      exact hall d
  · rw [← hessian_rows_span x (fun i => g (sel i)) A B rows inv]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact row_mem f g (sel i)
end GSTNativeJacobianPulse
