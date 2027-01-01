import Mathlib

/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W35)

Fold-supply half of closure gate C-2 (`GSTCanonicalGenuineFamily.lean:365-366`) as pure
ℚ-linear algebra (`F` a ℚ-vector space, `U` a fibre).  Mathlib only; no repository import.
Part A (obstruction): a projector supply — `d` pairwise-orthogonal idempotents summing to
`1`, every licensed word diagonal `W = ∑ i, c i • π i` — has Krylov span inside
`span {π i z}` at every seed and is cyclic only on fibres of rank ≤ `d`.
Part B (supply): with a basis `α : Fin (k+1) → F` of `U` and dual functionals `e`
(`e i (α j) = δ i j`), the rank-one shift letters `(e i).smulRight (α (i+1))` sum to the
nilpotent shift `S` (`S α_i = α_{i+1}`, `S α_k = 0`); the single word `W = 1 + S` is cyclic
on `U` from every seed `z ∈ U` with `e 0 z ≠ 0` (`cyclic_of_shift_supply`).
-/

open scoped BigOperators

namespace GLMS37W35

/-! ## Part A — a projector supply is never cyclic above rank `d` -/

section Obstruction

variable {F : Type*} [AddCommGroup F] [Module ℚ F] {d : ℕ}
variable (π : Fin d → Module.End ℚ F)

/-- Diagonal operators multiply coordinatewise. (The idempotence and orthogonality of the
projectors are explicit arguments, so the statement is self-contained.) -/
theorem diag_mul (hidem : ∀ i, π i * π i = π i) (horth : ∀ i j, i ≠ j → π i * π j = 0)
    (c b : Fin d → ℚ) :
    (∑ i, c i • π i) * (∑ j, b j • π j) = ∑ i, (c i * b i) • π i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_eq_single i (fun j _ hj => ?_)
    fun h => absurd (Finset.mem_univ i) h) ?_
  · rw [smul_mul_smul, horth i j (Ne.symm hj), smul_zero]
  · rw [smul_mul_smul, hidem i]

/-- (a) Every power of a diagonal word is diagonal. -/
theorem diag_pow (hidem : ∀ i, π i * π i = π i) (horth : ∀ i j, i ≠ j → π i * π j = 0)
    (hsum : ∑ i, π i = 1) {W : Module.End ℚ F} {c : Fin d → ℚ} (hW : W = ∑ i, c i • π i) (n : ℕ) :
    W ^ n = ∑ i, (c i ^ n) • π i := by
  induction n with
  | zero => simp [pow_zero, one_smul, hsum]
  | succ n ih =>
      rw [pow_succ', ih, hW, diag_mul π hidem horth c (fun i => c i ^ n)]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']

/-- (b) The Krylov span of a diagonal word is carried by the `d` projector orbits. -/
theorem diag_orbit_le (hidem : ∀ i, π i * π i = π i) (horth : ∀ i j, i ≠ j → π i * π j = 0)
    (hsum : ∑ i, π i = 1) {W : Module.End ℚ F} {c : Fin d → ℚ} (hW : W = ∑ i, c i • π i) (z : F) :
    Submodule.span ℚ (Set.range (fun n : ℕ => (W ^ n) z)) ≤
      Submodule.span ℚ (Set.range (fun i : Fin d => π i z)) := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun n => ?_)
  rw [diag_pow π hidem horth hsum hW n]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- (c) **Obstruction.** A projector-type letter supply is cyclic on a fibre only if the
fibre has rank ≤ `d`; no Hodge-theoretic input changes this. -/
theorem diag_cyclic_rank_le [FiniteDimensional ℚ F] (hidem : ∀ i, π i * π i = π i)
    (horth : ∀ i j, i ≠ j → π i * π j = 0) (hsum : ∑ i, π i = 1)
    {W : Module.End ℚ F} {c : Fin d → ℚ}
    (hW : W = ∑ i, c i • π i) (U : Submodule ℚ F) (z : F) (_hz : z ∈ U)
    (hcyc : Submodule.span ℚ (Set.range (fun n : ℕ => (W ^ n) z)) = U) :
    Module.finrank ℚ U ≤ d := by
  classical
  have h1 : U ≤ Submodule.span ℚ (Set.range (fun i : Fin d => π i z)) := by
    rw [← hcyc]; exact diag_orbit_le π hidem horth hsum hW z
  have h2 := Submodule.finrank_mono (R := ℚ) h1
  have h3 := finrank_span_le_card (R := ℚ) (Set.range (fun i : Fin d => π i z))
  have h4 : Fintype.card (Set.range (fun i : Fin d => π i z)) ≤ d := by
    simpa using Fintype.card_range_le (fun i : Fin d => π i z)
  rw [Set.toFinset_card] at h3
  omega

end Obstruction

/-! ## Part B — shift-letter supply: one cyclic word -/

section Supply

variable {F : Type*} [AddCommGroup F] [Module ℚ F] {k : ℕ}
variable (α : Fin (k + 1) → F) (e : Fin (k + 1) → (F →ₗ[ℚ] ℚ))
/- The duality hypothesis `∀ i j, e i (α j) = if i = j then 1 else 0` is an explicit argument
`(hα : ...)` of every theorem below that needs it, so each statement is self-contained.  The
abbreviations `shift`, `shiftWord`, `shift_apply`, `shiftWord_apply` and the invariance lemma
`pow_apply_mem_of_invariant` do not need it. -/
/-- The nilpotent shift: the sum of the `k` rank-one shift letters `(e i).smulRight (α (i+1))`
(the `LinearMap.smulRight` shape of `quadricFoldOperatorOf`, GSTQuadricRulingLetterSupply.lean:139-140). -/
noncomputable def shift : Module.End ℚ F := ∑ i : Fin k, (e i.castSucc).smulRight (α i.succ)
/-- The single licensed word `W = 1 + S`. -/
noncomputable def shiftWord : Module.End ℚ F := 1 + shift α e
theorem shift_apply (v : F) : shift α e v = ∑ i : Fin k, e i.castSucc v • α i.succ := by
  simp only [shift, LinearMap.sum_apply, LinearMap.smulRight_apply]
theorem shiftWord_apply (v : F) : shiftWord α e v = v + shift α e v := by
  simp only [shiftWord, LinearMap.add_apply, Module.End.one_apply]
/-- (d) `S α_i = α_{i+1}` for `i < k`. -/
theorem shift_apply_castSucc (hα : ∀ i j, e i (α j) = if i = j then 1 else 0) (j : Fin k) :
    shift α e (α j.castSucc) = α j.succ := by
  rw [shift_apply]; simp only [hα]
  refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hb => ?_).trans ?_
  · have hne : b.castSucc ≠ j.castSucc := fun h => hb (Fin.ext (by
      have hv := congrArg Fin.val h; rwa [Fin.val_castSucc, Fin.val_castSucc] at hv))
    rw [if_neg hne, zero_smul]
  · rw [if_pos rfl, one_smul]
/-- (d) `S α_k = 0`: the shift is nilpotent. -/
theorem shift_apply_last (hα : ∀ i j, e i (α j) = if i = j then 1 else 0) :
    shift α e (α (Fin.last k)) = 0 := by
  have hne : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i h => by
    have hv := congrArg Fin.val h; rw [Fin.val_castSucc, Fin.val_last] at hv
    have hi := i.isLt; omega
  rw [shift_apply]; simp only [hα]
  exact Finset.sum_eq_zero fun i _ => by rw [if_neg (hne i), zero_smul]
/-- (d) `S x` in index form, below the top. -/
theorem shift_apply_lt (hα : ∀ i j, e i (α j) = if i = j then 1 else 0) (x : Fin (k + 1))
    (hx : x.val + 1 < k + 1) :
    shift α e (α x) = α ⟨x.val + 1, hx⟩ := by
  revert hx; refine Fin.lastCases ?_ (fun i : Fin k => ?_) x
  · intro h; rw [Fin.val_last] at h; omega
  · intro _; rw [shift_apply_castSucc α e hα i]; exact congrArg α (Fin.ext (by simp))
/-- (d′) `S^p α_j = α_{j+p}` while `j + p ≤ k`, and `0` above. -/
theorem shift_pow_apply_lt (hα : ∀ i j, e i (α j) = if i = j then 1 else 0) :
    ∀ (p : ℕ) (j : Fin (k + 1)) (h : j.val + p < k + 1),
    (shift α e ^ p) (α j) = α ⟨j.val + p, h⟩ := by
  intro p; induction p with
  | zero => intro j _; simp only [pow_zero, Module.End.one_apply]; exact congrArg α (Fin.ext (by simp))
  | succ p ih =>
      intro j h
      have hp : j.val + p < k + 1 := by have hj := j.isLt; omega
      rw [pow_succ', Module.End.mul_apply, ih j hp,
        shift_apply_lt α e hα ⟨j.val + p, hp⟩ (by show j.val + p + 1 < k + 1; omega)]
      exact congrArg α (Fin.ext (by show j.val + p + 1 = j.val + (p + 1); omega))
theorem shift_pow_apply_ge (hα : ∀ i j, e i (α j) = if i = j then 1 else 0) :
    ∀ (p : ℕ) (j : Fin (k + 1)) (h : k + 1 ≤ j.val + p),
    (shift α e ^ p) (α j) = 0 := by
  intro p; induction p with
  | zero => intro j h; have hj := j.isLt; omega
  | succ p ih =>
      intro j h
      by_cases hlt : j.val + p < k + 1
      · have hk : (⟨j.val + p, hlt⟩ : Fin (k + 1)) = Fin.last k := by
          refine Fin.ext ?_
          simp only [Fin.val_mk, Fin.val_last]
          omega
        rw [pow_succ', Module.End.mul_apply, shift_pow_apply_lt α e hα p j hlt, hk,
          shift_apply_last α e hα]
      · rw [pow_succ', Module.End.mul_apply, ih j (by omega), map_zero]
/-- Dual-basis expansion: every `x ∈ U` is `∑ i, e i x • α i`. -/
theorem dual_expansion (hα : ∀ i j, e i (α j) = if i = j then 1 else 0)
    (U : Submodule ℚ F) (hU : Submodule.span ℚ (Set.range α) = U) :
    ∀ x ∈ U, x = ∑ i, e i x • α i := by
  intro x hx
  refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ (hU.ge hx)
  · obtain ⟨j, rfl⟩ := hy
    have hsingle : ∑ i, e i (α j) • α i = e j (α j) • α j :=
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun b _ hb => by
        rw [hα b j, if_neg hb, zero_smul]
    rw [hsingle, hα j j, if_pos rfl, one_smul]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, add_smul, Finset.sum_add_distrib]; rw [← hx, ← hy]
  · intro a x _ hx
    conv_lhs => rw [hx]
    simp only [map_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
/-- Orbit membership from invariance (the idiom of `GLMSingleWord`). -/
theorem pow_apply_mem_of_invariant (T : Module.End ℚ F) (K : Submodule ℚ F) {z : F} (hz : z ∈ K)
    (hinv : ∀ w ∈ K, T w ∈ K) (n : ℕ) : (T ^ n) z ∈ K := by
  induction n with
  | zero => simpa [pow_zero, Module.End.one_apply] using hz
  | succ n ih => simpa [pow_succ', Module.End.mul_apply] using hinv _ ih
/-- `U` is invariant under the shift. -/
theorem shift_mem_U (hα : ∀ i j, e i (α j) = if i = j then 1 else 0)
    (U : Submodule ℚ F) (hU : Submodule.span ℚ (Set.range α) = U) :
    ∀ x ∈ U, shift α e x ∈ U := by
  intro x hx
  refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ (hU.ge hx)
  · obtain ⟨j, rfl⟩ := hy
    refine Fin.lastCases ?_ (fun i : Fin k => ?_) j
    · rw [shift_apply_last α e hα]; exact Submodule.zero_mem U
    · rw [shift_apply_castSucc α e hα i]
      have hmem : α i.succ ∈ Submodule.span ℚ (Set.range α) :=
        Submodule.subset_span (Set.mem_range_self i.succ)
      rw [← hU]
      exact hmem
  · rw [map_zero]; exact Submodule.zero_mem U
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
/-- `S^p z = ∑ j, e j z • S^p α_j`. -/
theorem shift_pow_z (hα : ∀ i j, e i (α j) = if i = j then 1 else 0)
    (U : Submodule ℚ F) (hU : Submodule.span ℚ (Set.range α) = U) {z : F}
    (hz : z ∈ U) (p : ℕ) : (shift α e ^ p) z = ∑ j, e j z • (shift α e ^ p) (α j) := by
  conv_lhs => rw [dual_expansion α e hα U hU z hz]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
/-- Triangular step: the coefficient of `α i` in `S^i z` is `e 0 z ≠ 0`, and every other
basis vector occurring in `S^i z` lies above `α i`. -/
theorem tri_step (hα : ∀ i j, e i (α j) = if i = j then 1 else 0)
    (U : Submodule ℚ F) (hU : Submodule.span ℚ (Set.range α) = U) {z : F} (hz : z ∈ U)
    (h0 : e 0 z ≠ 0) (i : Fin (k + 1)) (hknown : ∀ l : Fin (k + 1), i.val < l.val →
      α l ∈ Submodule.span ℚ (Set.range (fun p : ℕ => (shift α e ^ p) z))) :
    α i ∈ Submodule.span ℚ (Set.range (fun p : ℕ => (shift α e ^ p) z)) := by
  have hi := i.isLt
  have hterm0 : (shift α e ^ i.val) (α 0) = α i := by
    rw [shift_pow_apply_lt α e hα i.val 0 (by simpa using hi)]; exact congrArg α (Fin.ext (by simp))
  have hsplit : e 0 z • α i = (shift α e ^ i.val) z -
      ∑ j ∈ Finset.univ.erase 0, e j z • (shift α e ^ i.val) (α j) := by
    rw [shift_pow_z α e hα U hU hz i.val, ← Finset.sum_erase_add Finset.univ
      (fun j => e j z • (shift α e ^ i.val) (α j)) (Finset.mem_univ 0), hterm0, add_sub_cancel_left]
  have hmem : e 0 z • α i ∈ Submodule.span ℚ (Set.range (fun p : ℕ => (shift α e ^ p) z)) := by
    rw [hsplit]
    refine Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i.val))
      (Submodule.sum_mem _ fun j hj => ?_)
    rw [Finset.mem_erase] at hj
    have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext (by simpa using h))
    have hjlt := j.isLt
    by_cases hlt : j.val + i.val < k + 1
    · rw [shift_pow_apply_lt α e hα i.val j hlt]
      exact Submodule.smul_mem _ _ (hknown ⟨j.val + i.val, hlt⟩ (by show i.val < j.val + i.val; omega))
    · rw [shift_pow_apply_ge α e hα i.val j (by omega), smul_zero]; exact Submodule.zero_mem _
  rw [← inv_smul_smul₀ h0 (α i)]
  exact Submodule.smul_mem _ _ hmem
/-- Every basis vector is a rational combination of the shift orbit of `z`: downward
induction on the basis, by co-distance `k - i` from the top. -/
theorem all_basis_mem (hα : ∀ i j, e i (α j) = if i = j then 1 else 0)
    (U : Submodule ℚ F) (hU : Submodule.span ℚ (Set.range α) = U) {z : F}
    (hz : z ∈ U) (h0 : e 0 z ≠ 0) :
    ∀ i : Fin (k + 1), α i ∈ Submodule.span ℚ (Set.range (fun p : ℕ => (shift α e ^ p) z)) := by
  have key : ∀ n : ℕ, ∀ i : Fin (k + 1), k - i.val ≤ n →
      α i ∈ Submodule.span ℚ (Set.range (fun p : ℕ => (shift α e ^ p) z)) := by
    intro n; induction n with
    | zero =>
        intro i h; have hi := i.isLt
        exact tri_step α e hα U hU hz h0 i fun l hl => absurd hl (by have := l.isLt; omega)
    | succ n ih =>
        intro i h
        exact tri_step α e hα U hU hz h0 i fun l hl => ih l (by have := l.isLt; omega)
  exact fun i => key (k - i.val) i (Nat.le_refl _)
/-- (e) Every shift iterate `S^m z` is a rational combination of the orbit of `W = 1 + S`. -/
theorem shift_pow_mem_span (z : F) : ∀ m : ℕ, (shift α e ^ m) z ∈
    Submodule.span ℚ (Set.range (fun n : ℕ => (shiftWord α e ^ n) z)) := by
  have hS : ∀ w ∈ Submodule.span ℚ (Set.range (fun n : ℕ => (shiftWord α e ^ n) z)),
      shift α e w ∈ Submodule.span ℚ (Set.range (fun n : ℕ => (shiftWord α e ^ n) z)) := by
    intro w hw
    refine Submodule.span_induction (fun y hy => ?_) ?_ ?_ ?_ hw
    · obtain ⟨n, rfl⟩ := hy
      have h1 : shift α e ((shiftWord α e ^ n) z) =
          (shiftWord α e ^ (n + 1)) z - (shiftWord α e ^ n) z := by
        rw [pow_succ', Module.End.mul_apply, shiftWord_apply, add_sub_cancel_left]
      rw [h1]
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self (n + 1)))
        (Submodule.subset_span (Set.mem_range_self n))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  intro m
  refine pow_apply_mem_of_invariant (shift α e) _ ?_ hS m
  have h0 := Submodule.subset_span (R := ℚ)
    (s := Set.range (fun n : ℕ => (shiftWord α e ^ n) z)) (Set.mem_range_self 0)
  simp only [pow_zero, Module.End.one_apply] at h0
  exact h0
/-- (f) **Supply lemma.** If the fibre `U` is spanned by the basis `α` (the Hodge side) and
the licensed letters include the rank-one shift letters, then the ONE word `W = 1 + S` is
cyclic on `U` from every seed `z ∈ U` with `e 0 z ≠ 0`.  (The `W`-orbit of `z` stays in
`U`, so the Krylov span is `≤ U`; the reverse inclusion is the triangular argument.) -/
theorem cyclic_of_shift_supply (hα : ∀ i j, e i (α j) = if i = j then 1 else 0)
    (U : Submodule ℚ F) (hU : Submodule.span ℚ (Set.range α) = U)
    {z : F} (hz : z ∈ U) (h0 : e 0 z ≠ 0) :
    Submodule.span ℚ (Set.range (fun n : ℕ => (shiftWord α e ^ n) z)) = U := by
  have hW : ∀ x ∈ U, shiftWord α e x ∈ U := fun x hx => by
    rw [shiftWord_apply]; exact Submodule.add_mem U hx (shift_mem_U α e hα U hU x hx)
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2
    fun n => pow_apply_mem_of_invariant (shiftWord α e) U hz hW n)) ?_
  have hA : U ≤ Submodule.span ℚ (Set.range (fun p : ℕ => (shift α e ^ p) z)) :=
    hU.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 (all_basis_mem α e hα U hU hz h0)))
  refine hA.trans (Submodule.span_le.2 (Set.range_subset_iff.2 ?_))
  exact shift_pow_mem_span α e z

end Supply
#print axioms diag_mul
#print axioms diag_pow
#print axioms diag_orbit_le
#print axioms diag_cyclic_rank_le
#print axioms shift_apply
#print axioms shiftWord_apply
#print axioms shift_apply_castSucc
#print axioms shift_apply_last
#print axioms shift_apply_lt
#print axioms shift_pow_apply_lt
#print axioms shift_pow_apply_ge
#print axioms dual_expansion
#print axioms pow_apply_mem_of_invariant
#print axioms shift_mem_U
#print axioms shift_pow_z
#print axioms tri_step
#print axioms all_basis_mem
#print axioms shift_pow_mem_span
#print axioms cyclic_of_shift_supply

end GLMS37W35
