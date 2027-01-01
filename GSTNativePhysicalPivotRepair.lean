import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Integer physical-face pivot correction. The real matrix is the exact
coefficient matrix of an independently identified bank of face currents;
these lemmas neither produce such a bank nor identify merely labelled faces. -/
namespace GSTNativePhysicalPivotRepair
open scoped BigOperators Matrix
open Matrix
noncomputable section

theorem det_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : ℝ) (hK : 0 ≤ K) (h : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ (n.factorial : ℝ) * K^n := by
  classical
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm (Fin n), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin n), |(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), K^n := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul, Finset.abs_prod]
      have hsign : |(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ)| = 1 := by
        norm_cast
        exact Equiv.Perm.sign_abs σ
      rw [hsign, one_mul]
      calc
        _ ≤ ∏ _i : Fin n, K :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
        _ = K^n := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- The adjugate gives the exact correction. Each cofactor is bounded by the
Leibniz determinant expansion, hence the bound is factorial and explicit. -/
theorem pivot_correction {r : ℕ} (A : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (b : Fin (r+1) → ℝ) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hA : ∀ i j, |A i j| ≤ K) (hb : ∀ i, |b i| ≤ ε)
    (hD : 1 ≤ |A.det|) :
    ∃ y : Fin (r+1) → ℝ, A *ᵥ y = b ∧
      ∀ i, |y i| ≤ ((r+1).factorial : ℝ) * K^r * ε := by
  classical
  let y : Fin (r+1) → ℝ := A.det⁻¹ • Matrix.cramer A b
  have hne : A.det ≠ 0 := by
    intro hzero
    rw [hzero, abs_zero] at hD
    norm_num at hD
  refine ⟨y, ?_, ?_⟩
  · dsimp [y]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · intro i
    have hcof : ∀ j, |A.adjugate i j| ≤ (r.factorial:ℝ)*K^r := by
      intro j
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]
      apply det_entry_bound _ K hK
      intro s t
      exact hA _ _
    have hcr : |Matrix.cramer A b i| ≤ ((r+1).factorial:ℝ)*K^r*ε := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_apply_eq_sum]
      calc
        _ ≤ ∑ j, |A.adjugate i j * b j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (r+1), ((r.factorial:ℝ)*K^r*ε) := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (hcof j) (hb j) (abs_nonneg _) (by positivity)
        _ = _ := by
          simp [Nat.factorial_succ]
          ring
    change |A.det⁻¹ * Matrix.cramer A b i| ≤ _
    rw [abs_mul, abs_inv]
    have hinv : |A.det|⁻¹ ≤ (1:ℝ) := inv_le_one_of_one_le₀ hD
    calc
      _ ≤ 1 * |Matrix.cramer A b i| := mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      _ ≤ _ := by simpa using hcr

/-- An integer determinant, once nonzero, supplies the pivot's unit lower bound. -/
theorem integer_det_gap {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℤ)
    (h : Z.det ≠ 0) :
    (1:ℝ) ≤ |(Z.map (Int.castRingHom ℝ)).det| := by
  change (1:ℝ) ≤ |((Int.castRingHom ℝ).mapMatrix Z).det|
  rw [← RingHom.map_det]
  have hz : (1:ℤ) ≤ |Z.det| := by
    have hh : 0 < |Z.det| := abs_pos.mpr h
    omega
  change (1:ℝ) ≤ |(Z.det:ℝ)|
  exact_mod_cast hz

/-- A full rectangular physical-face system is repaired by a selected
nonzero minor, provided the residual lies in the real span of the selected
columns. The selected rows alone are used to solve; the independent span
receipt proves that EVERY actual face row, including unselected ones, closes. -/
theorem rectangular_pivot_correction {M : Type*} {r : ℕ}
    (U : Matrix M (Fin (r+1)) ℤ) (rows : Fin (r+1) → M)
    (b : M → ℝ) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hA : ∀ i j, |(U i j:ℝ)| ≤ K) (hb : ∀ i, |b i| ≤ ε)
    (hD : (U.submatrix rows id).det ≠ 0)
    (hspan : ∃ v : Fin (r+1) → ℝ, (U.map (Int.castRingHom ℝ)) *ᵥ v = b) :
    ∃ y : Fin (r+1) → ℝ, (U.map (Int.castRingHom ℝ)) *ᵥ y = b ∧
      ∀ i, |y i| ≤ ((r+1).factorial:ℝ)*K^r*ε := by
  classical
  let A := (U.submatrix rows id).map (Int.castRingHom ℝ)
  have hdet : 1 ≤ |A.det| := integer_det_gap _ hD
  obtain ⟨y,hy,hyb⟩ := pivot_correction A (b ∘ rows) K ε hK hε
    (fun i j => hA (rows i) j) (fun i => hb (rows i)) hdet
  obtain ⟨v,hv⟩ := hspan
  have hv' : A *ᵥ v = b ∘ rows := by
    funext i
    exact congrFun hv (rows i)
  have hinj : Function.Injective (A.mulVec) := Matrix.mulVec_injective_iff_isUnit.mpr (by
    apply (Matrix.isUnit_iff_isUnit_det A).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    rw [hzero, abs_zero] at hdet
    norm_num at hdet)
  have he : y = v := hinj (hy.trans hv'.symm)
  exact ⟨y, he ▸ hv, hyb⟩

/-- A pivot correction on at most r coordinates preserves the actual signed read
and positivity, provided the independently measured margins dominate the
cofactor error. -/
theorem margins {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (x y q : I → ℝ) (C Q : ℝ) (hC : 0≤C) (hQ : 0≤Q)
    (hy : ∀ i, |y i| ≤ C) (hzero : ∀ i, i∉S → y i=0)
    (hx : ∀ i, C < x i) (hq : ∀ i, |q i| ≤ Q)
    (hm : (S.card:ℝ)*Q*C < ∑ i, q i*x i) :
    (∀ i, 0 < x i-y i) ∧ 0 < ∑ i, q i*(x i-y i) := by
  classical
  constructor
  · intro i
    linarith [le_abs_self (y i), hy i, hx i]
  · have he : (∑ i, q i*y i) = ∑ i∈S, q i*y i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [hzero i hi]
    have hbound : (∑ i, q i*y i) ≤ (S.card:ℝ)*Q*C := by
      rw [he]
      calc
        _ ≤ ∑ _i∈S, Q*C := by
          apply Finset.sum_le_sum
          intro i _
          calc
            q i*y i ≤ |q i*y i| := le_abs_self _
            _ ≤ Q*C := by rw [abs_mul]; exact mul_le_mul (hq i) (hy i) (abs_nonneg _) hQ
        _ = _ := by simp; ring
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith
/-- Exact full coefficient bank repair. Selected pivot columns may move;
every other genuine disk coefficient is preserved literally. -/
theorem full_bank_repair {M J : Type*} [Fintype J] {r : ℕ}
    (B : Matrix M (Fin (r+1) ⊕ J) ℤ) (rows : Fin (r+1) → M)
    (x q : Fin (r+1) ⊕ J → ℝ) (K ε Q : ℝ)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hQ : 0 ≤ Q)
    (hA : ∀ i j, |(B i (Sum.inl j):ℝ)| ≤ K)
    (hb : ∀ i, |((B.map (Int.castRingHom ℝ)) *ᵥ x) i| ≤ ε)
    (hD : (B.submatrix rows Sum.inl).det ≠ 0)
    (hspan : ∃ v : Fin (r+1) → ℝ,
      ((B.submatrix id Sum.inl).map (Int.castRingHom ℝ)) *ᵥ v
       = (B.map (Int.castRingHom ℝ)) *ᵥ x)
    (hx : ∀ i, ((r+1).factorial:ℝ)*K^r*ε < x (Sum.inl i))
    (hx' : ∀ j, 0 < x (Sum.inr j))
    (hq : ∀ i, |q i| ≤ Q)
    (hm : ((r+1):ℝ)*Q*(((r+1).factorial:ℝ)*K^r*ε) < ∑ i, q i*x i) :
    ∃ z : Fin (r+1) ⊕ J → ℝ,
      (B.map (Int.castRingHom ℝ)) *ᵥ z = 0 ∧
      (∀ i, 0 < z i) ∧ (∀ j, z (Sum.inr j) = x (Sum.inr j)) ∧
      0 < ∑ i, q i*z i := by
  classical
  let C : ℝ := ((r+1).factorial:ℝ)*K^r*ε
  obtain ⟨y,hy,hyb⟩ := rectangular_pivot_correction (B.submatrix id Sum.inl) rows
    ((B.map (Int.castRingHom ℝ)) *ᵥ x) K ε hK hε hA hb hD hspan
  let w : Fin (r+1) ⊕ J → ℝ := Sum.elim y (fun _ => 0)
  let z := x-w
  have hw : (B.map (Int.castRingHom ℝ)) *ᵥ w = (B.map (Int.castRingHom ℝ)) *ᵥ x := by
    funext i
    have hi := congrFun hy i
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Fintype.sum_sum_type,
      w, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    simpa [Matrix.mulVec_apply_eq_sum, Fintype.sum_sum_type] using hi
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · change (B.map (Int.castRingHom ℝ)) *ᵥ (x-w) = 0
    rw [Matrix.mulVec_sub, hw, sub_self]
  · intro i
    cases i with
    | inl i =>
      change 0 < x (Sum.inl i)-y i
      linarith [hx i,hyb i,le_abs_self (y i)]
    | inr j => simpa [z,w] using hx' j
  · intro j
    simp [z,w]
  · have he : (∑ i : Fin (r+1) ⊕ J, q i*w i) = ∑ i : Fin (r+1), q (Sum.inl i)*y i := by
      simp [Fintype.sum_sum_type,w]
    have hbound : (∑ i : Fin (r+1) ⊕ J, q i*w i) ≤ ((r+1):ℝ)*Q*C := by
      rw [he]
      calc
        _ ≤ ∑ _i : Fin (r+1), Q*C := by
          apply Finset.sum_le_sum
          intro i _
          calc
            _ ≤ |q (Sum.inl i)*y i| := le_abs_self _
            _ ≤ _ := by rw [abs_mul]; exact mul_le_mul (hq _) (hyb i) (abs_nonneg _) hQ
        _ = _ := by simp; ring
    change 0 < ∑ i, q i*(x i-w i)
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith [hm]
end
end GSTNativePhysicalPivotRepair

#print axioms GSTNativePhysicalPivotRepair.det_entry_bound
#print axioms GSTNativePhysicalPivotRepair.pivot_correction
#print axioms GSTNativePhysicalPivotRepair.integer_det_gap
#print axioms GSTNativePhysicalPivotRepair.rectangular_pivot_correction
#print axioms GSTNativePhysicalPivotRepair.margins
#print axioms GSTNativePhysicalPivotRepair.full_bank_repair
