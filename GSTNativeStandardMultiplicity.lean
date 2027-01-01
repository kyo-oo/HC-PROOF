import Mathlib.Tactic

/-! Exact coordinate multiplicity of a finite permutation-stable, zero-sum
actual read bank. The geometry supplying the bank is not inferred here. -/
namespace GSTNativeStandardMultiplicity
open scoped BigOperators

variable {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℚ V]

def pairVector (i j : I) (v : V) : I → V :=
  fun k => (if k = i then v else 0) - (if k = j then v else 0)

theorem swap_sub_eq (f : I → V) (i j : I) :
    (fun k => f k - f (Equiv.swap i j k)) = pairVector i j (f i - f j) := by
  ext k
  by_cases hij : i = j
  · subst j
    simp [pairVector]
  · by_cases hki : k = i
    · subst k
      simp [pairVector, hij]
    · by_cases hkj : k = j
      · subst k
        simp [pairVector, hki, Equiv.swap_apply_right]
      · simp [pairVector, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem pairVector_sum (f : I → V) (a : I) (hf : ∑ i, f i = 0) :
    (∑ i, pairVector i a (f i)) = f := by
  ext k
  simp only [Finset.sum_apply, pairVector, Finset.sum_sub_distrib]
  have hs : (∑ i : I, if k = i then f i else 0) = f k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ h
      simp [Ne.symm h]
    · simp
  rw [hs]
  by_cases hk : k = a
  · simp [hk, hf]
  · simp [hk]

theorem coordinate_average (f : I → V) (a : I) (hf : ∑ i, f i = 0) :
    f a = ((Fintype.card I : ℚ)⁻¹) • ∑ j, (f a - f j) := by
  have hcard : (Fintype.card I : ℚ) ≠ 0 := by
    letI : Nonempty I := ⟨a⟩
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0)
  rw [Finset.sum_sub_distrib, hf, sub_zero, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

def rowDifferences (E : Submodule ℚ (I → V)) : Set V :=
  {v | ∃ f ∈ E, ∃ a b : I, v = f a - f b}

def multiplicity (E : Submodule ℚ (I → V)) : Submodule ℚ V :=
  Submodule.span ℚ (rowDifferences E)

theorem coordinate_mem (E : Submodule ℚ (I → V))
    (hsum : ∀ f ∈ E, ∑ i, f i = 0)
    (f : I → V) (hf : f ∈ E) (a : I) : f a ∈ multiplicity E := by
  rw [coordinate_average f a (hsum f hf)]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span ⟨f,hf,a,j,rfl⟩)

private theorem exists_pair_relabel (i j a b : I) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ e : I ≃ I, e i = a ∧ e j = b := by
  let s := Equiv.swap i a
  let t := Equiv.swap (s j) b
  have hsi : s i = a := Equiv.swap_apply_left i a
  have hsj : s j ≠ a := by
    intro hc
    exact hij (s.injective (hsi.trans hc.symm))
  refine ⟨s.trans t, ?_, ?_⟩
  · change t (s i) = a
    rw [hsi]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hsj) hab
  · exact Equiv.swap_apply_left (s j) b

private theorem pair_precomp (i j a b : I) (v : V) (e : I ≃ I)
    (hi : e i = a) (hj : e j = b) :
    (fun k => pairVector a b v (e k)) = pairVector i j v := by
  funext k
  have hki : e k = a ↔ k = i := by rw [← hi, e.apply_eq_iff_eq]
  have hkj : e k = b ↔ k = j := by rw [← hj, e.apply_eq_iff_eq]
  simp [pairVector,hki,hkj]

def pairLinear (i j : I) : V →ₗ[ℚ] (I → V) where
  toFun := pairVector i j
  map_add' x y := by
    funext k
    change (if k=i then x+y else 0) - (if k=j then x+y else 0) =
      ((if k=i then x else 0) - (if k=j then x else 0)) +
      ((if k=i then y else 0) - (if k=j then y else 0))
    split_ifs <;> abel
  map_smul' a x := by
    funext k
    change (if k=i then a • x else 0) - (if k=j then a • x else 0) =
      a • ((if k=i then x else 0) - (if k=j then x else 0))
    split_ifs <;> simp [smul_sub]

theorem all_pairs_mem (E : Submodule ℚ (I → V))
    (hperm : ∀ (f : I → V), f ∈ E → ∀ e : I ≃ I, (fun k => f (e k)) ∈ E)
    (i j : I) (v : V) (hv : v ∈ multiplicity E) :
    pairVector i j v ∈ E := by
  by_cases hij : i=j
  · subst j
    have h0 : pairVector i i v = 0 := by funext k; simp [pairVector]
    rw [h0]
    exact E.zero_mem
  have hspan : multiplicity E ≤ E.comap (pairLinear i j) := by
    apply Submodule.span_le.mpr
    rintro v ⟨f,hf,a,b,rfl⟩
    change pairVector i j (f a-f b) ∈ E
    by_cases hab : a=b
    · subst b
      have hzero : pairVector i j (f a - f a) = 0 := by
        funext k
        simp [pairVector]
      rw [hzero]
      exact E.zero_mem
    · obtain ⟨e,he₁,he₂⟩ := exists_pair_relabel i j a b hij hab
      have hm : (fun k => f k - f (Equiv.swap a b k)) ∈ E :=
        E.sub_mem hf (hperm f hf (Equiv.swap a b))
      rw [swap_sub_eq] at hm
      have hp := hperm _ hm e
      rwa [pair_precomp i j a b (f a-f b) e he₁ he₂] at hp
  exact hspan hv

/-- The entire permutation-stable zero-sum read bank is determined exactly
by its actual covector multiplicity, not merely by one nonzero orbit. -/
theorem bank_iff (E : Submodule ℚ (I → V))
    (hsum : ∀ f ∈ E, ∑ i, f i = 0)
    (hperm : ∀ (f : I → V), f ∈ E → ∀ e : I ≃ I, (fun k => f (e k)) ∈ E)
    (f : I → V) :
    f ∈ E ↔ (∑ i, f i = 0) ∧ ∀ i, f i ∈ multiplicity E := by
  constructor
  · intro hf
    exact ⟨hsum f hf,coordinate_mem E hsum f hf⟩
  · rintro ⟨hs,hf⟩
    by_cases hI : Nonempty I
    · let a := Classical.choice hI
      rw [← pairVector_sum f a hs]
      exact Submodule.sum_mem E fun i _ => all_pairs_mem E hperm i a (f i) (hf i)
    · have hzero : f = 0 := by funext i; exact (hI ⟨i⟩).elim
      rw [hzero]
      exact E.zero_mem

/-- Whole actual coordinate span coincides with the difference multiplicity. -/
theorem multiplicity_eq_coordinate_span (E : Submodule ℚ (I → V))
    (hsum : ∀ f ∈ E, ∑ i, f i = 0) :
    multiplicity E = Submodule.span ℚ {v | ∃ f ∈ E, ∃ a : I, v = f a} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨f,hf,a,b,rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨f,hf,a,rfl⟩)
      (Submodule.subset_span ⟨f,hf,b,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨f,hf,a,rfl⟩
    exact coordinate_mem E hsum f hf a

end GSTNativeStandardMultiplicity
