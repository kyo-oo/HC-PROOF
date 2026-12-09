/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import Mathlib

/-!
# The Vandermonde-Krylov spanning law (Wave 6, lane 6-b-i)

Two forms of one law: a diagonal action with pairwise distinct eigenvalues on a
vector with all-nonzero coordinates (in a finite index/basis model) has a
Krylov orbit spanning the whole space.

* `krylov_span_eq_top_of_diagonal_distinct` — the function-space form: the
  family `k ↦ (i ↦ lam i ^ k * v i)` spans `ι → ℚ` whenever `lam` is injective
  and every `v i ≠ 0`.
* `krylov_span_eq_top_of_basis_diagonal` — the transported form: a linear
  endomorphism `O` of a space with a finite basis `B`, acting diagonally on
  the basis with pairwise distinct eigenvalues, applied to a vector `s` whose
  `B`-coordinates are all nonzero, has `Submodule.span ℚ (range fun k => (O ^ k) s) = ⊤`.

The system matrix is `(vandermonde lamf)ᵀ * diagonal vf` (Mathlib's
`vandermonde v i j = v i ^ j` is the TRANSPOSE of the power/table convention;
transposing gives rows = powers, columns = points, and the diagonal scales the
point columns).  Its determinant is nonzero (det_transpose turns it into the
Vandermonde product times the diagonal product; injectivity kills every
Vandermonde factor, nowhere-vanishing kills the diagonal product), so its
scaled adjugate rows give explicit interpolation coefficients — the adjugate
form of the wave-5 mod-3 regular-seed module (`GSTMod3RegularSeed`).

Pure linear algebra over `ℚ`; no geometric input; no repository imports.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace GSTVandermondeKrylov

open Matrix

/-! ## The Vandermonde system core (over `Fin n`) -/

/-- **The Vandermonde system determinant is nonzero.**  For an injective
`lamf` and a nowhere-vanishing `vf` on `Fin n`, the determinant of the
power/table system `k i ↦ lamf i ^ k * vf i` (which is
`(vandermonde lamf)ᵀ * diagonal vf`) is nonzero. -/
theorem vandermonde_system_det_ne_zero {n : ℕ}
    (lamf : Fin n → ℚ) (hinj : ∀ a b : Fin n, lamf a = lamf b → a = b)
    (vf : Fin n → ℚ) (hvne : ∀ i : Fin n, vf i ≠ 0) :
    ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf).det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde,
    Matrix.det_diagonal]
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp ‹_›)
    exact sub_ne_zero.mpr fun h => hij (hinj j i h).symm
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact hvne i

/-- **The scaled adjugate interpolation row.**  The `jj`-th adjugate row of
the Vandermonde system, scaled by the inverse of its determinant: the
explicit coefficients that turn orbit power-evaluations into Kronecker
deltas. -/
def scaledAdjugateRow {n : ℕ} (lamf : Fin n → ℚ) (vf : Fin n → ℚ)
    (jj : Fin n) : Fin n → ℚ :=
  fun k => (((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf).det)⁻¹ *
    (Matrix.adjugate ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf)) jj k

/-- **The explicit interpolation coefficients (adjugate form).**  For target
index `jj` and evaluation index `i`, the scaled `jj`-th adjugate row of the
Vandermonde system gives coefficients whose power-evaluation at `i` is
exactly the Kronecker delta — membership coefficients extracted from one
invertible matrix identity (the sibling of `GSTMod3RegularSeed`'s
`F * F.adjugate` extraction). -/
theorem fin_coefficients {n : ℕ}
    (lamf : Fin n → ℚ) (hinj : ∀ a b : Fin n, lamf a = lamf b → a = b)
    (vf : Fin n → ℚ) (hvne : ∀ i : Fin n, vf i ≠ 0)
    (jj i : Fin n) :
    (∑ k : Fin n,
      scaledAdjugateRow lamf vf jj k * (lamf i ^ (k : ℕ) * vf i))
      = if jj = i then (1 : ℚ) else 0 := by
  classical
  have hdet := vandermonde_system_det_ne_zero lamf hinj vf hvne
  -- the adjugate identity, in the wave-5 green module's entry form
  have hadj : (∑ k : Fin n,
      (Matrix.adjugate ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf)) jj k
        * (((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf) k i))
      = if jj = i then
          ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf).det else 0 := by
    have h1 : ((Matrix.adjugate ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf))
        * ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf)) jj i
        = if jj = i then
            ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf).det else 0 := by
      rw [Matrix.adjugate_mul]
      simp [Matrix.one_apply]
    simpa [Matrix.mul_apply] using h1
  -- the system entry: transposed vandermonde times the diagonal
  have hentry : ∀ k : Fin n,
      ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf) k i
        = lamf i ^ (k : ℕ) * vf i := by
    intro k
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp [Matrix.vandermonde, Matrix.of_apply]
  -- pull the det-inverse scalar out of the sum
  have hstep : ∀ k : Fin n,
      scaledAdjugateRow lamf vf jj k * (lamf i ^ (k : ℕ) * vf i)
      = (((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf).det)⁻¹ *
        ((Matrix.adjugate ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf)) jj k
          * (lamf i ^ (k : ℕ) * vf i)) := by
    intro k
    simp only [scaledAdjugateRow]
    ring
  rw [Finset.sum_congr rfl fun k _ => hstep k, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ => by rw [← hentry k]]
  rw [hadj]
  by_cases hji : jj = i
  · rw [if_pos hji, if_pos hji,
      show ((((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf).det)⁻¹ *
            ((Matrix.vandermonde lamf)ᵀ * Matrix.diagonal vf).det) = 1 from
        inv_mul_cancel₀ hdet]
  · rw [if_neg hji, if_neg hji]
    ring

/-! ## Form 1 — the function-space spanning law -/

/-- **The Vandermonde-Krylov spanning law, function-space form.**  If `lam`
is injective on `ι` and every `v i ≠ 0`, then the power family
`k ↦ (i ↦ lam i ^ k * v i)` spans the whole function space `ι → ℚ`. -/
theorem krylov_span_eq_top_of_diagonal_distinct {ι : Type} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℚ) (hdist : ∀ i j : ι, lam i = lam j → i = j)
    (v : ι → ℚ) (hv : ∀ i : ι, v i ≠ 0) :
    Submodule.span ℚ (Set.range fun k : ℕ => (fun i => lam i ^ k * v i : ι → ℚ)) = ⊤ := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  have hlamf : ∀ a b : Fin (Fintype.card ι),
      lam (e.symm a) = lam (e.symm b) → a = b :=
    fun a b hab => e.symm.injective (hdist _ _ hab)
  have hvf : ∀ a : Fin (Fintype.card ι), v (e.symm a) ≠ 0 :=
    fun a => hv (e.symm a)
  -- Step 1: every Kronecker indicator lies in the orbit span.
  have hind : ∀ j : ι,
      (fun i => if j = i then (1 : ℚ) else 0) ∈
        Submodule.span ℚ
          (Set.range fun k : ℕ => (fun i => lam i ^ k * v i : ι → ℚ)) := by
    intro j
    have hmem : (∑ k : Fin (Fintype.card ι),
        scaledAdjugateRow (fun a => lam (e.symm a)) (fun a => v (e.symm a)) (e j) k
          • (fun i => lam i ^ ((k : ℕ)) * v i : ι → ℚ)) ∈
        Submodule.span ℚ
          (Set.range fun k : ℕ => (fun i => lam i ^ k * v i : ι → ℚ)) := by
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Set.mem_range_self ((k : ℕ)))
    have hval : (∑ k : Fin (Fintype.card ι),
        scaledAdjugateRow (fun a => lam (e.symm a)) (fun a => v (e.symm a)) (e j) k
          • (fun i => lam i ^ ((k : ℕ)) * v i : ι → ℚ))
        = (fun i => if j = i then (1 : ℚ) else 0) := by
      funext i
      have h1 := fin_coefficients (fun a => lam (e.symm a)) hlamf
        (fun a => v (e.symm a)) hvf (e j) (e i)
      have h1' : (∑ k : Fin (Fintype.card ι),
          scaledAdjugateRow (fun a => lam (e.symm a)) (fun a => v (e.symm a)) (e j) k
            * (lam (e.symm (e i)) ^ ((k : ℕ)) * v (e.symm (e i))))
          = if e j = e i then (1 : ℚ) else 0 := h1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1'
      simp only [e.injective.eq_iff] at h1'
      rw [Finset.sum_apply]
      rw [Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul]]
      exact h1'
    rw [hval] at hmem
    exact hmem
  -- Step 2: every function decomposes through the indicators.
  have hx : ∀ x : ι → ℚ, x ∈
      Submodule.span ℚ
        (Set.range fun k : ℕ => (fun i => lam i ^ k * v i : ι → ℚ)) := by
    intro x
    have hdecomp : x = ∑ j : ι, x j • (fun i => if j = i then (1 : ℚ) else 0) := by
      funext i
      simp [Finset.sum_apply, mul_ite]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hind j)
  exact Submodule.eq_top_iff'.mpr hx

/-! ## Form 2 — the basis-diagonal transported form -/

/-- **The Vandermonde-Krylov spanning law, basis form.**  Let `W` carry a
finite basis `B`, let `O` be a linear endomorphism acting diagonally on the
basis with pairwise distinct eigenvalues `lam`, and let `s` be a vector whose
`B`-coordinates are all nonzero.  Then the Krylov orbit
`k ↦ (O ^ k) s` spans `W`.  This is the engine consumed by the
multi-component weight-zero discharge. -/
theorem krylov_span_eq_top_of_basis_diagonal {W : Type} [AddCommGroup W] [Module ℚ W]
    {ι : Type} [Fintype ι] (B : Module.Basis ι ℚ W)
    (O : W →ₗ[ℚ] W) (lam : ι → ℚ) (hdist : ∀ i j : ι, lam i = lam j → i = j)
    (hdiag : ∀ i : ι, O (B i) = lam i • B i)
    (s : W) (hs : ∀ i : ι, (B.repr s) i ≠ 0) :
    Submodule.span ℚ (Set.range fun k : ℕ => (O ^ k) s) = ⊤ := by
  classical
  -- Step 1: the orbit formula — (O ^ k) s in the B-basis.
  have horb : ∀ k : ℕ, (O ^ k) s = ∑ i : ι, (lam i ^ k * (B.repr s) i) • B i := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      have h1 : ((1 : W →ₗ[ℚ] W) s) = s := rfl
      rw [h1]
      refine Eq.trans (B.sum_repr s).symm ?_
      exact Finset.sum_congr rfl fun i _ => by rw [pow_zero, one_mul]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hdiag i, ← mul_smul]
      congr 1
      rw [pow_succ']
      ring
  -- Step 2: every basis vector lies in the orbit span.
  have hB : ∀ j : ι, B j ∈ Submodule.span ℚ (Set.range fun k : ℕ => (O ^ k) s) := by
    intro j
    set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
    have hlamf : ∀ a b : Fin (Fintype.card ι),
        lam (e.symm a) = lam (e.symm b) → a = b :=
      fun a b hab => e.symm.injective (hdist _ _ hab)
    have hvf : ∀ a : Fin (Fintype.card ι), (B.repr s) (e.symm a) ≠ 0 :=
      fun a => hs (e.symm a)
    have hmem : (∑ k : Fin (Fintype.card ι),
        scaledAdjugateRow (fun a => lam (e.symm a))
          (fun a => (B.repr s) (e.symm a)) (e j) k
          • ((O ^ ((k : ℕ))) s)) ∈
        Submodule.span ℚ (Set.range fun k : ℕ => (O ^ k) s) := by
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Set.mem_range_self ((k : ℕ)))
    have hyv : (∑ k : Fin (Fintype.card ι),
        scaledAdjugateRow (fun a => lam (e.symm a))
          (fun a => (B.repr s) (e.symm a)) (e j) k
          • ((O ^ ((k : ℕ))) s)) = B j := by
      -- expand each orbit vector in the B-basis and pull the coefficient out
      have hstep : ∀ k : Fin (Fintype.card ι),
          scaledAdjugateRow (fun a => lam (e.symm a))
              (fun a => (B.repr s) (e.symm a)) (e j) k
            • ((O ^ ((k : ℕ))) s)
          = ∑ m : ι,
              (scaledAdjugateRow (fun a => lam (e.symm a))
                  (fun a => (B.repr s) (e.symm a)) (e j) k
                * (lam m ^ ((k : ℕ)) * (B.repr s) m)) • B m := by
        intro k
        rw [horb ((k : ℕ)), Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_smul]
      -- the coefficient identities, one per basis index
      have hcoeff : ∀ m : ι,
          (∑ k : Fin (Fintype.card ι),
              scaledAdjugateRow (fun a => lam (e.symm a))
                (fun a => (B.repr s) (e.symm a)) (e j) k
                * (lam m ^ ((k : ℕ)) * (B.repr s) m))
          = if j = m then (1 : ℚ) else 0 := by
        intro m
        have h1 := fin_coefficients (fun a => lam (e.symm a)) hlamf
          (fun a => (B.repr s) (e.symm a)) hvf (e j) (e m)
        have h1' : (∑ k : Fin (Fintype.card ι),
            scaledAdjugateRow (fun a => lam (e.symm a)) (fun a => (B.repr s) (e.symm a)) (e j) k
              * (lam (e.symm (e m)) ^ ((k : ℕ)) * (B.repr s) (e.symm (e m))))
          = if e j = e m then (1 : ℚ) else 0 := h1
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1'
        simp only [e.injective.eq_iff] at h1'
        exact h1'
      -- expand, swap the sums, pull the coefficients, apply the deltas
      have hsum2 : ∀ m : ι,
          (∑ k : Fin (Fintype.card ι),
              (scaledAdjugateRow (fun a => lam (e.symm a))
                  (fun a => (B.repr s) (e.symm a)) (e j) k
                * (lam m ^ ((k : ℕ)) * (B.repr s) m)) • B m)
          = ((if j = m then (1 : ℚ) else 0) • B m) := by
        intro m
        rw [← Finset.sum_smul, hcoeff m]
      have hsmul : ∀ m : ι,
          ((if j = m then (1 : ℚ) else 0) • B m)
          = if j = m then B m else 0 := by
        intro m
        by_cases h : j = m
        · rw [if_pos h, if_pos h, one_smul]
        · rw [if_neg h, if_neg h, zero_smul]
      rw [Finset.sum_congr rfl fun k _ => hstep k, Finset.sum_comm,
        Finset.sum_congr rfl fun m _ => hsum2 m,
        Finset.sum_congr rfl fun m _ => hsmul m]
      simp [Finset.sum_ite_eq]
    rw [hyv] at hmem
    exact hmem
  -- Step 3: every element decomposes through the basis.
  have hx : ∀ x : W, x ∈ Submodule.span ℚ (Set.range fun k : ℕ => (O ^ k) s) := by
    intro x
    rw [← B.sum_repr x]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hB j)
  exact Submodule.eq_top_iff'.mpr hx

/-!
RECEIPTS (commander repair map — Mathlib API, in order of risk):

1. `Matrix.adjugate_mul : adjugate A * A = A.det • 1` — the sibling of the
   GREEN-verified `Matrix.mul_adjugate` (GSTMod3RegularSeed.lean:97).
2. `Matrix.transpose_apply : Aᵀ i j = A j i` — the system entry's transpose hop.
3. `Matrix.det_transpose`, `Matrix.det_mul`, `Matrix.det_vandermonde`,
   `Matrix.det_diagonal` — green/certain.
4. `simp [Matrix.vandermonde, Matrix.of_apply]` — the vandermonde entry
   unfold (confirmed live in the round-3 CI: the def IS the transposed
   convention `v i ^ j`, hence the system `(vandermonde lamf)ᵀ * diagonal vf`).
5. `Finset.sum_smul` (the `(∑ i, f i) • b = ∑ i, f i • b` direction, used ← )
   and `Finset.smul_sum` — distinct siblings.
6. `simp only [e.injective.eq_iff] at h1` — the if-CONDITION rewrite needs
   simp's ite-congruence for the dependent Decidable instance (plain rw fails
   with motive-is-not-type-correct — confirmed live in round 3).
7. `inv_mul_cancel₀`, `if_pos`/`if_neg`, `one_smul`, `zero_smul`,
   `Finset.sum_ite_eq`, `mul_smul` (←), `Pi.smul_apply`, `smul_eq_mul`,
   `Finset.sum_apply`, `Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_congr`,
   `Submodule.eq_top_iff'`, `Submodule.sum_mem`/`smul_mem`/`subset_span`,
   `Set.mem_range_self`, `Equiv.symm.injective`,
   `Function.Injective.eq_iff`, `Fintype.equivFin`, `pow_succ'`,
   `Module.End.mul_apply`, `map_sum`, `map_smul`, `B.sum_repr` (dot — the
   true namespace is `Module.Basis`), `(1 : W →ₗ[ℚ] W) s = s` by `rfl`.

Expected axiom audit: `[propext, Classical.choice, Quot.sound]` only.
-/

end GSTVandermondeKrylov
