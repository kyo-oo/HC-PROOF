import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Exact normal derivations imply local regularity. The native normal
coordinates need no assumed dimension equality. Use scalar differential
recurrence and Krull intersection to prove each successive coordinate
regular, then actual quotient dimension equality. -/
noncomputable section
namespace GSTNativeNormalDerivationRegularity

open IsLocalRing
open scoped BigOperators
universe u
variable {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R]

/-- A residue-identity derivative matrix corrects to an exact derivative
matrix over the actual local ring, not just over its residue field. -/
theorem exact_normal_derivations [IsLocalRing R] {n : ℕ}
    (x : Fin n → R) (δ : Fin n → Derivation K R R)
    (hδ : ∀ i j, residue R (δ i (x j)) = if i=j then 1 else 0) :
    ∃ D : Fin n → Derivation K R R, ∀ i j,
      D i (x j) = if i=j then 1 else 0 := by
  classical
  let A : Matrix (Fin n) (Fin n) R := Matrix.of (fun i j => δ i (x j))
  have hm : A.map (residue R) = 1 := by
    ext i j
    change residue R (δ i (x j)) = (1 : Matrix (Fin n) (Fin n) (ResidueField R)) i j
    rw [hδ, Matrix.one_apply]
  have hd : residue R A.det ≠ 0 := by
    rw [(residue R).map_det]
    change (A.map (residue R)).det ≠ 0
    rw [hm, Matrix.det_one]
    exact one_ne_zero
  have hu := (residue_ne_zero_iff_isUnit A.det).mp hd
  refine ⟨fun i => ∑ k, A⁻¹ i k • δ k,?_⟩
  intro i j
  let ev : Derivation K R R →+ R :=
    { toFun := fun d => d (x j)
      map_zero' := rfl
      map_add' _ _ := rfl }
  change ev (∑ k, A⁻¹ i k • δ k) = _
  rw [map_sum]
  have h := congrArg (fun B : Matrix (Fin n) (Fin n) R => B i j)
    (Matrix.nonsing_inv_mul A hu)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  change (∑ k, A⁻¹ i k * δ k (x j)) = _ at h
  exact h

/-- A single exact normal derivation makes its coordinate a nonzero
divisor. Repeated differentiation of a putative zero product forces the
annihilator into every power of the maximal ideal. -/
theorem exact_derivative_regular [IsLocalRing R] [IsNoetherianRing R]
    (x : R) (hx : x ∈ maximalIdeal R) (D : Derivation K R R)
    (hD : D x = 1) : IsSMulRegular R x := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro a ha
  change x*a = 0 at ha
  let w : ℕ → R := Nat.rec a (fun _ y => D y)
  have hs (n : ℕ) : D (w n) = w (n+1) := rfl
  have hr (n : ℕ) : x*w (n+1) + ((n+1 : ℕ) : R)*w n = 0 := by
    induction n with
    | zero =>
      have he := congrArg (fun z : R => D z) ha
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, hD, mul_one, map_zero] at he
      simpa [w, add_comm] using he
    | succ n ih =>
      have he := congrArg (fun z : R => D z) ih
      rw [map_add, D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, D.map_natCast, hD, mul_zero, mul_one,
        add_zero, map_zero] at he
      simp only [hs] at he
      push_cast
      push_cast at he
      linear_combination he
  let m := maximalIdeal R
  have hm (n : ℕ) : ∀ k : ℕ, w k ∈ m^n := by
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      have hp : x*w (k+1) ∈ m^(n+1) := by
        rw [pow_succ']
        exact Ideal.mul_mem_mul hx (ih (k+1))
      have hneg := (m^(n+1)).neg_mem hp
      have he : - (x*w (k+1)) = ((k+1 : ℕ) : R)*w k :=
        by linear_combination -(hr k)
      rw [he] at hneg
      have hu : IsUnit (((k+1 : ℕ) : R)) := by
        rw [← map_natCast (algebraMap K R)]
        exact (isUnit_iff_ne_zero.mpr (show ((k+1 : ℕ) : K) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)).map _
      exact ((m^(n+1)).unit_mul_mem_iff_mem hu).mp hneg
  have ha' : a ∈ ⨅ n : ℕ, m^n := by
    rw [Submodule.mem_iInf]
    intro n
    exact hm n 0
  rw [m.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal.isMaximal R).ne_top] at ha'
  exact ha'

/-- Removing one normal variable preserves all later derivations, since
the first coordinate's principal ideal is stable under them. -/
theorem exact_normal_dimension (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [Algebra K R] [IsLocalRing R]
      [IsNoetherianRing R] (x : Fin n → R) (D : Fin n → Derivation K R R),
      Ideal.span (Set.range x) = maximalIdeal R →
      (∀ i j, D i (x j) = if i=j then 1 else 0) →
      ringKrullDim R = n := by
  induction n with
  | zero =>
    intro R _ _ _ _ x D hx hD
    have he : maximalIdeal R = ⊥ := by
      rw [← hx]
      simp
    simpa using ringKrullDim_eq_zero_of_isField ((isField_iff_maximalIdeal_eq).mpr he)
  | succ n ih =>
    intro R _ _ _ _ x D hx hD
    let I : Ideal R := Ideal.span {x 0}
    have hx0 : x 0 ∈ maximalIdeal R := by
      rw [← hx]
      exact Ideal.subset_span ⟨0,rfl⟩
    have hI : I ≤ maximalIdeal R := by
      apply Ideal.span_le.mpr
      simpa using hx0
    have hproper : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI
    let Q := R ⧸ I
    letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hproper
    letI : IsLocalRing Q :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    let q : R →ₐ[K] Q := Ideal.Quotient.mkₐ K I
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    let y : Fin n → Q := fun j => q (x j.succ)
    have hxq : q (x 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hstable (i : Fin n) (z : R) (hz : q z = 0) : q (D i.succ z) = 0 := by
      have hmem : z ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hmem
      rw [(D i.succ).leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hxq,
        hD]
      simp
    let E : Fin n → Derivation K Q Q := fun i =>
      (D i.succ).liftOfSurjective (f := q) hq (hstable i)
    have hE (i j : Fin n) : E i (y j) = if i=j then 1 else 0 := by
      change (D i.succ).liftOfSurjective (f := q) hq (hstable i)
        (q (x j.succ)) = _
      rw [Derivation.liftOfSurjective_apply (f := q) hq (hstable i),hD]
      by_cases h : i=j <;> simp [h]
    have hy : Ideal.span (Set.range y) = maximalIdeal Q := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
        ← hx, Fin.range_fin_succ, Ideal.span_insert, Ideal.map_sup]
      have hbot : Ideal.map (Ideal.Quotient.mk I) I = ⊥ := by
        rw [Ideal.map_eq_bot_iff_le_ker,Ideal.mk_ker]
      change Ideal.span (Set.range y) = I.map (Ideal.Quotient.mk I) ⊔ _
      rw [hbot,bot_sup_eq,Ideal.map_span,← Set.range_comp]
      rfl
    have hd := ih Q y E hy hE
    have hreg := exact_derivative_regular (K:=K) (R:=R) (x 0) hx0 (D 0)
      (by rw [hD]; simp)
    have he := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg hx0
    change ringKrullDim Q + 1 = ringKrullDim R at he
    rw [hd] at he
    rw [Nat.cast_succ]
    exact he.symm

#print axioms exact_normal_derivations
#print axioms exact_derivative_regular
#print axioms exact_normal_dimension
end GSTNativeNormalDerivationRegularity
