import GSTNativeForcedSupport
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Fintype.Card

/-! Actual local rank threshold after an independently authenticated
invertible pivot. No radical substitution. This is the literal determinant
ideal, including all row and column selections (non-injective selections
only contribute zero). -/
namespace GSTNativePivotMinorIdeal
open Matrix
variable {R I J : Type*} [CommRing R]

noncomputable def residualIdeal (M : Matrix I J R) : Ideal R :=
  Ideal.span (Set.range (fun x : I × J => M x.1 x.2))

noncomputable def minorIdeal {U V T : Type*} [Fintype T] [DecidableEq T]
    (M : Matrix U V R) : Ideal R :=
  Ideal.span (Set.range (fun x : (T → U) × (T → V) => (M.submatrix x.1 x.2).det))

noncomputable def normalMatrix (n : ℕ) (M : Matrix I J R) :
    Matrix (Fin n ⊕ I) (Fin n ⊕ J) R :=
  Matrix.fromBlocks 1 0 0 M

theorem normal_minorIdeal_eq (n : ℕ) (M : Matrix I J R) :
    minorIdeal (T := Fin n ⊕ Unit) (normalMatrix n M) = residualIdeal M := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨ρ,κ⟩,rfl⟩
    let q := Ideal.Quotient.mk (residualIdeal M)
    let A := (normalMatrix n M).submatrix ρ κ
    change A.det ∈ residualIdeal M
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [RingHom.map_det]
    by_cases h : ∃ i, ∃ r : I, ρ i = Sum.inr r
    · obtain ⟨i,r,hr⟩ := h
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      change q (normalMatrix n M (ρ i) (κ j)) = 0
      rw [hr]
      cases hj : κ j with
      | inl c => simp [normalMatrix]
      | inr c =>
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.subset_span ⟨(r,c),by simp [normalMatrix]⟩
    · have hex : ∀ i, ∃ r : Fin n, ρ i = Sum.inl r := by
        intro i
        cases hi : ρ i with
        | inl r => exact ⟨r,rfl⟩
        | inr r => exact False.elim (h ⟨i,r,hi⟩)
      let f : Fin n ⊕ Unit → Fin n := fun i => (hex i).choose
      have hf : ¬Function.Injective f := Fintype.not_injective_of_card_lt f (by simp)
      unfold Function.Injective at hf
      push Not at hf
      obtain ⟨i,j,hij,hn⟩ := hf
      have he : ρ i = ρ j := by
        rw [(hex i).choose_spec, (hex j).choose_spec]
        exact congrArg Sum.inl hij
      apply Matrix.det_zero_of_row_eq hn
      funext k
      change q (normalMatrix n M (ρ i) (κ k)) = q (normalMatrix n M (ρ j) (κ k))
      rw [he]
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨r,c⟩,rfl⟩
    let ρ : Fin n ⊕ Unit → Fin n ⊕ I := Sum.elim Sum.inl (fun _ => Sum.inr r)
    let κ : Fin n ⊕ Unit → Fin n ⊕ J := Sum.elim Sum.inl (fun _ => Sum.inr c)
    apply Ideal.subset_span
    refine ⟨(ρ,κ),?_⟩
    have he : (normalMatrix n M).submatrix ρ κ =
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R) 0 0
          (fun _ _ : Unit => M r c) := by
      ext i j
      cases i <;> cases j <;> rfl
    change ((normalMatrix n M).submatrix ρ κ).det = M r c
    rw [he]
    calc
      _ = (1 : Matrix (Fin n) (Fin n) R).det * Matrix.det (fun _ _ : Unit => M r c) :=
        Matrix.det_fromBlocks_zero₂₁ 1 0 (fun _ _ : Unit => M r c)
      _ = M r c := by rw [Matrix.det_one, one_mul]; exact Matrix.det_unique (fun _ _ : Unit => M r c)

variable {S : Type*} [CommRing S]

theorem residualIdeal_map (q : R →+* S) (M : Matrix I J R) :
    Ideal.map q (residualIdeal M) = residualIdeal (M.map q) := by
  rw [residualIdeal, Ideal.map_span, residualIdeal]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨⟨i,j⟩,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨M i j,⟨(i,j),rfl⟩,rfl⟩

/-- After a true normal pivot, annihilator columns vanish modulo the actual
lower-grade ideal. No determinant condition is replaced by a radical. -/
theorem quotient_residual_eq {K : Type*} (P : Ideal R)
    (M : Matrix I (J ⊕ K) R)
    (hzero : ∀ i k, M i (Sum.inr k) ∈ P) :
    residualIdeal (M.map (Ideal.Quotient.mk P)) =
    residualIdeal ((M.submatrix id Sum.inl).map (Ideal.Quotient.mk P)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    cases j with
    | inl j => exact Ideal.subset_span ⟨(i,j),rfl⟩
    | inr k =>
      change Ideal.Quotient.mk P (M i (Sum.inr k)) ∈ _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hzero i k)]
      exact Ideal.zero_mem _
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Ideal.subset_span ⟨(i,Sum.inl j),rfl⟩

/-- Exact local intrinsic collapse on the original chart. The retained
columns are the intrinsic quotient rows and the other columns are genuine
annihilator columns. Each support generator has an independently witnessed
unit residual. The resulting determinant ideal is the precise preimage of
the intrinsic residual ideal, including multiplicity. -/
theorem intrinsic_minorIdeal_eq_preimage {K L : Type*} (n : ℕ)
    (M : Matrix I (J ⊕ K) R) (f u : L → R)
    (r : L → I) (c : L → K)
    (hu : ∀ l, IsUnit (u l))
    (hforce : ∀ l, M (r l) (Sum.inr (c l)) = f l * u l)
    (hzero : ∀ i k, M i (Sum.inr k) ∈ Ideal.span (Set.range f)) :
    minorIdeal (T := Fin n ⊕ Unit) (normalMatrix n M) =
      Ideal.comap (Ideal.Quotient.mk (Ideal.span (Set.range f)))
        (residualIdeal ((M.submatrix id Sum.inl).map
          (Ideal.Quotient.mk (Ideal.span (Set.range f))))) := by
  rw [normal_minorIdeal_eq]
  have hP : Ideal.span (Set.range f) ≤ residualIdeal M := by
    apply GSTNativeForcedSupport.forced_ideal_le _ f u hu
    intro l
    rw [← hforce l]
    exact Ideal.subset_span ⟨(r l, Sum.inr (c l)),rfl⟩
  rw [← quotient_residual_eq (Ideal.span (Set.range f)) M hzero]
  rw [← residualIdeal_map]
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hP]

end GSTNativePivotMinorIdeal

#print axioms GSTNativePivotMinorIdeal.normal_minorIdeal_eq
#print axioms GSTNativePivotMinorIdeal.intrinsic_minorIdeal_eq_preimage
