import GSTNativeQFluxDissipation

/-! # Native Quanta-Flux global placement plaquettes

The two primitive GST navigation directions may carry actual original-X
cycle repairs even when neither individual path returns a target class.
A mixed seam curl can be measured independently at four actual chart
transitions. Its negative is the prescribed-q read of the signed sum of
the four repair cycles. No arbitrary Hodge preimage or commutator escape
from an old orbit is used. The seam receipts must be actual global
placement comparisons; a pure change of local coordinates is gauge-flat
and cannot pay the nonzero curvature premise.
-/
noncomputable section
open scoped BigOperators
namespace GSTNativeQFluxPlaquette

variable {A H : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H]

/-- Edge scalar reads on two genuine navigation axes.  For each transition
there is an actual original-X repair; only its scalar read is used. -/
structure Placement (cl : A →ₗ[ℚ] H) (q : H →ₗ[ℚ] ℚ) where
  value : ℕ → ℕ → ℚ
  xRepair : ℕ → ℕ → A
  yRepair : ℕ → ℕ → A
  xSeam : ℕ → ℕ → ℚ
  ySeam : ℕ → ℕ → ℚ
  xExact : ∀ i j, value i j - value (i+1) j =
    q (cl (xRepair i j)) + xSeam i j
  yExact : ∀ i j, value i j - value i (j+1) =
    q (cl (yRepair i j)) + ySeam i j

variable {cl : A →ₗ[ℚ] H} {q : H →ₗ[ℚ] ℚ}

def cycle (P : Placement cl q) (i j : ℕ) : A :=
  P.xRepair i j + P.yRepair (i+1) j -
    P.xRepair i (j+1) - P.yRepair i j

def curl (P : Placement cl q) (i j : ℕ) : ℚ :=
  P.xSeam i j + P.ySeam (i+1) j - P.xSeam i (j+1) - P.ySeam i j

/-- Exact curvature source: the two orders have precisely the same
endpoint read, yet their seam contrast can expose a cycle. -/
theorem plaquette_read (P : Placement cl q) (i j : ℕ) :
    q (cl (cycle P i j)) = - curl P i j := by
  simp only [cycle, curl, map_add, map_sub]
  have hx := P.xExact i j
  have hy := P.yExact (i+1) j
  have hx' := P.xExact i (j+1)
  have hy' := P.yExact i j
  linarith

theorem source_of_curvature (P : Placement cl q) (i j : ℕ)
    (h : curl P i j ≠ 0) :
    ∃ z : A, q (cl z) ≠ 0 := by
  refine ⟨cycle P i j, ?_⟩
  rw [plaquette_read]
  exact neg_ne_zero.mpr h

/-- Changes of independently measured chart scalar potentials cannot
alter genuine curvature at any plaquette. -/
theorem gauge_invariant (P : Placement cl q)
    (g : ℕ → ℕ → ℚ) (i j : ℕ) :
    (P.xSeam i j + g i j - g (i+1) j) +
      (P.ySeam (i+1) j + g (i+1) j - g (i+1) (j+1)) -
      (P.xSeam i (j+1) + g i (j+1) - g (i+1) (j+1)) -
      (P.ySeam i j + g i j - g i (j+1)) = curl P i j := by
  unfold curl
  ring

/-- A pure coordinate transport (a single genuine scalar chart potential)
has exactly zero curvature. This excludes the gauge artifact even if
the underlying address permutations fail to commute. -/
theorem gauge_flat (P : Placement cl q)
    (g : ℕ → ℕ → ℚ)
    (hx : ∀ i j, P.xSeam i j = g i j - g (i+1) j)
    (hy : ∀ i j, P.ySeam i j = g i j - g i (j+1))
    (i j : ℕ) : q (cl (cycle P i j)) = 0 := by
  rw [plaquette_read, curl, hx,hy,hx,hy]
  ring

/-- If the original-X detector annihilates all authentic cycles then
every mixed seam curvature is zero, not just the total path flux. -/
theorem blind_flat (P : Placement cl q)
    (hblind : ∀ z : A, q (cl z) = 0) (i j : ℕ) :
    curl P i j = 0 := by
  have h := plaquette_read P i j
  rw [hblind] at h
  linarith

/-- Two-dimensional telescope with the genuine physical outer boundary.
A nonzero observed outer seam flux forces a local square with nonzero
curl; the rectangle does not have to be realized by a single class. -/
theorem sum_shift (a : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (a i - a (i+1))) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

theorem rectangle_curl (P : Placement cl q) (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, curl P i j) =
      (∑ i ∈ Finset.range m, (P.xSeam i 0 - P.xSeam i n)) -
      (∑ j ∈ Finset.range n, (P.ySeam 0 j - P.ySeam m j)) := by
  have he (i j : ℕ) :
      curl P i j =
      (P.xSeam i j - P.xSeam i (j+1)) -
      (P.ySeam i j - P.ySeam (i+1) j) := by unfold curl; ring
  calc
    _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, (P.xSeam i j - P.xSeam i (j+1))) -
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, (P.ySeam i j - P.ySeam (i+1) j)) := by
      simp_rw [he, Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.sum_comm (s := Finset.range m) (t := Finset.range n)
        (f := fun i j => P.ySeam i j - P.ySeam (i+1) j)]
      simp_rw [sum_shift]

theorem source_of_outer_curvature (P : Placement cl q) (m n : ℕ)
    (h : (∑ i ∈ Finset.range m, (P.xSeam i 0 - P.xSeam i n)) -
      (∑ j ∈ Finset.range n, (P.ySeam 0 j - P.ySeam m j)) ≠ 0) :
    ∃ i < m, ∃ j < n, q (cl (cycle P i j)) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hzero (i : ℕ) (hi : i ∈ Finset.range m) :
      ∑ j ∈ Finset.range n, curl P i j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have he := hn i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    rw [plaquette_read] at he
    exact neg_eq_zero.mp he
  apply h
  rw [← rectangle_curl P m n]
  exact Finset.sum_eq_zero hzero

#print axioms plaquette_read
#print axioms source_of_curvature
#print axioms gauge_invariant
#print axioms gauge_flat
#print axioms blind_flat
#print axioms rectangle_curl
#print axioms source_of_outer_curvature
end GSTNativeQFluxPlaquette
