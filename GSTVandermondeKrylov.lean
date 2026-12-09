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

The proof is the classical Vandermonde argument: the square system of the
first `n = card ι` orbit vectors (powers against the diagonal) has determinant
`det (vandermonde lam) * ∏ v ≠ 0` (injectivity kills every Vandermonde factor,
`v` nonzero kills the diagonal product), hence the system is invertible and
every basis vector is an explicit finite linear combination of orbit vectors.

Pure linear algebra over `ℚ`; no geometric input; no repository imports.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace GSTVandermondeKrylov

open Matrix

/-! ## The Vandermonde system core (over `Fin n`) -/

/-- **The Vandermonde system determinant is nonzero.**  For an injective
`lamf` and a nowhere-vanishing `vf` on `Fin n`, the determinant of the
system `k i ↦ lamf i ^ k * vf i` (which is `vandermonde lamf * diagonal vf`)
is nonzero: the Vandermonde product contributes `∏_{i < j} (lamf j - lamf i)`
with every factor killed only by an eigenvalue collision, and the diagonal
contributes `∏ vf ≠ 0`. -/
theorem vandermonde_system_det_ne_zero {n : ℕ}
    (lamf : Fin n → ℚ) (hinj : ∀ a b : Fin n, lamf a = lamf b → a = b)
    (vf : Fin n → ℚ) (hvne : ∀ i : Fin n, vf i ≠ 0) :
    (Matrix.vandermonde lamf * Matrix.diagonal vf).det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_diagonal]
  refine mul_ne_zero ?_ ?_
  · -- the Vandermonde product: every factor (lamf j - lamf i) with i < j is nonzero
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp ‹_›)
    refine sub_ne_zero.mpr fun h => hij (hinj j i h)
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact hvne i

/-- **The explicit interpolation coefficients.**  For target index `jj` and
evaluation index `i`, the `jj`-th row of the inverse Vandermonde system
gives coefficients whose power-evaluation at `i` is exactly the Kronecker
delta.  This is the entire content of the spanning law: membership
coefficients extracted from one invertible matrix identity. -/
theorem fin_coefficients {n : ℕ}
    (lamf : Fin n → ℚ) (hinj : ∀ a b : Fin n, lamf a = lamf b → a = b)
    (vf : Fin n → ℚ) (hvne : ∀ i : Fin n, vf i ≠ 0)
    (jj i : Fin n) :
    ∑ k : Fin n,
        (Matrix.vandermonde lamf * Matrix.diagonal vf).nonsingInv jj k
          * (lamf i ^ (k : ℕ) * vf i)
      = if jj = i then (1 : ℚ) else 0 := by
  have hdetU : IsUnit (Matrix.vandermonde lamf * Matrix.diagonal vf).det :=
    isUnit_iff_ne_zero.mpr
      (vandermonde_system_det_ne_zero lamf hinj vf hvne)
  have hinv : (Matrix.vandermonde lamf * Matrix.diagonal vf).nonsingInv
      * (Matrix.vandermonde lamf * Matrix.diagonal vf)
      = 1 := Matrix.nonsing_inv_mul _ hdetU
  have h1 : ((Matrix.vandermonde lamf * Matrix.diagonal vf).nonsingInv
      * (Matrix.vandermonde lamf * Matrix.diagonal vf)) jj i
      = (1 : Matrix (Fin n) (Fin n) ℚ) jj i :=
    congrFun (congrFun hinv jj) i
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- the system entry: (vandermonde * diagonal) k i = lamf i ^ k * vf i
  rw [Matrix.mul_diagonal]
  rfl

/-! ## Form 1 — the function-space spanning law -/

/-- **The Vandermonde-Krylov spanning law, function-space form.**  If `lam`
is injective on `ι` and every `v i ≠ 0`, then the power family
`k ↦ (i ↦ lam i ^ k * v i)` spans the whole function space `ι → ℚ`:
the Krylov orbit of the diagonal operator on the nowhere-vanishing
function `v` is everything. -/
theorem krylov_span_eq_top_of_diagonal_distinct {ι : Type} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℚ) (hdist : ∀ i j : ι, lam i = lam j → i = j)
    (v : ι → ℚ) (hv : ∀ i : ι, v i ≠ 0) :
    Submodule.span ℚ (Set.range fun k : ℕ => (fun i => lam i ^ k * v i : ι → ℚ)) = ⊤ := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  -- the transported system data on `Fin n`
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
        (Matrix.vandermonde (fun a => lam (e.symm a))
            * Matrix.diagonal (fun a => v (e.symm a))).nonsingInv (e j) k
          • (fun i => lam i ^ ((k : ℕ)) * v i : ι → ℚ)) ∈
        Submodule.span ℚ
          (Set.range fun k : ℕ => (fun i => lam i ^ k * v i : ι → ℚ)) := by
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Set.mem_range_self ((k : ℕ)))
    have hval : (∑ k : Fin (Fintype.card ι),
        (Matrix.vandermonde (fun a => lam (e.symm a))
            * Matrix.diagonal (fun a => v (e.symm a))).nonsingInv (e j) k
          • (fun i => lam i ^ ((k : ℕ)) * v i : ι → ℚ))
        = (fun i => if j = i then (1 : ℚ) else 0) := by
      funext i
      have h1 := fin_coefficients (fun a => lam (e.symm a)) hlamf
        (fun a => v (e.symm a)) hvf (e j) (e i)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      rw [e.injective.eq_iff] at h1
      -- now: ∑ k, c k * (lam i ^ k * v i) = if j = i then 1 else 0
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact h1
    rw [hval] at hmem
    exact hmem
  -- Step 2: every function decomposes through the indicators.
  have hx : ∀ x : ι → ℚ, x ∈
      Submodule.span ℚ
        (Set.range fun k : ℕ => (fun i => lam i ^ k * v i : ι → ℚ)) := by
    intro x
    have hdecomp : x = ∑ j : ι, x j • (fun i => if j = i then (1 : ℚ) else 0) := by
      funext i
      simp [Finset.sum_apply, mul_ite, Finset.sum_ite_eq]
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
      rw [pow_zero, LinearMap.one_apply]
      refine Eq.trans (Basis.sum_repr B s).symm ?_
      exact Finset.sum_congr rfl fun i _ => by rw [pow_zero, one_mul]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hdiag i, ← mul_smul]
      congr 1
      rw [pow_succ']
      ring
  -- Step 2: the orbit's equivFun coordinates.
  have horbE : ∀ (k : ℕ) (i : ι),
      B.equivFun ((O ^ k) s) i = lam i ^ k * (B.repr s) i := by
    intro k i
    rw [Basis.equivFun_apply, horb k, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
    simp [mul_ite, Finset.sum_ite_eq]
  -- Step 3: every basis vector lies in the orbit span.
  have hB : ∀ j : ι, B j ∈ Submodule.span ℚ (Set.range fun k : ℕ => (O ^ k) s) := by
    intro j
    set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
    have hlamf : ∀ a b : Fin (Fintype.card ι),
        lam (e.symm a) = lam (e.symm b) → a = b :=
      fun a b hab => e.symm.injective (hdist _ _ hab)
    have hvf : ∀ a : Fin (Fintype.card ι), (B.repr s) (e.symm a) ≠ 0 :=
      fun a => hs (e.symm a)
    have hmem : (∑ k : Fin (Fintype.card ι),
        (Matrix.vandermonde (fun a => lam (e.symm a))
            * Matrix.diagonal (fun a => (B.repr s) (e.symm a))).nonsingInv (e j) k
          • ((O ^ ((k : ℕ))) s)) ∈
        Submodule.span ℚ (Set.range fun k : ℕ => (O ^ k) s) := by
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Set.mem_range_self ((k : ℕ)))
    have hfun : B.equivFun (∑ k : Fin (Fintype.card ι),
        (Matrix.vandermonde (fun a => lam (e.symm a))
            * Matrix.diagonal (fun a => (B.repr s) (e.symm a))).nonsingInv (e j) k
          • ((O ^ ((k : ℕ))) s))
        = B.equivFun (B j) := by
      funext i
      have h1 := fin_coefficients (fun a => lam (e.symm a)) hlamf
        (fun a => (B.repr s) (e.symm a)) hvf (e j) (e i)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
      rw [e.injective.eq_iff] at h1
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Basis.equivFun_apply, Basis.equivFun_apply, horbE, smul_eq_mul]
      exact h1
    have hyv : (∑ k : Fin (Fintype.card ι),
        (Matrix.vandermonde (fun a => lam (e.symm a))
            * Matrix.diagonal (fun a => (B.repr s) (e.symm a))).nonsingInv (e j) k
          • ((O ^ ((k : ℕ))) s)) = B j :=
      (B.equivFun).injective hfun
    rw [hyv] at hmem
    exact hmem
  -- Step 4: every element decomposes through the basis.
  have hx : ∀ x : W, x ∈ Submodule.span ℚ (Set.range fun k : ℕ => (O ^ k) s) := by
    intro x
    rw [← Basis.sum_repr B x]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hB j)
  exact Submodule.eq_top_iff'.mpr hx

/-!
RECEIPTS (commander repair map — flagged Mathlib API, in order of risk):

1. `Matrix.nonsing_inv_mul (A) (h : IsUnit A.det) : A.nonsingInv * A = 1` —
   if the name/order differs, the fix is `Matrix.mul_nonsing_inv _ hdetU`
   (then transpose the `mul_apply` extraction).
2. `Matrix.mul_diagonal : (M * diagonal d) i j = M i j * d j` — fallback:
   `simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_ite_eq]` at the
   entry; the trailing `rfl` closes the vandermonde entry by defeq.
3. `Submodule.eq_top_iff' : S = ⊤ ↔ ∀ x, x ∈ S` — fallback `Submodule.eq_top_iff`.
4. `Finset.prod_ne_zero_iff` — fallback `Finset.prod_ne_zero_iff` under
   `CommMonoidWithZero`; if missing, decompose via `Finset.prod_induction`.
5. `Matrix.det_vandermonde` orientation: `∏ i, ∏ j ∈ Ioi i, (v j - v i)` —
   the factor argument uses `sub_ne_zero` on `lamf j - lamf i`.
6. `Matrix.det_diagonal : (diagonal v).det = ∏ i, v i`.
7. `LinearMap.one_apply`, `Module.End.mul_apply`, `pow_succ'` — standard;
   `Module.End.mul_apply` fallback: `LinearMap.mul_apply`.
8. `Basis.sum_repr (B) (x) : ∑ i, B.repr x i • B i = x`;
   `Basis.equivFun_apply : B.equivFun x i = B.repr x i`;
   `Basis.repr_self : B.repr (B i) = Finsupp.single i 1` —
   fallback for repr_self: `Basis.repr_self` under `Module.Free` namespace
   variants; `Finsupp.single_apply` orientation handled by `simp`.
9. `Function.Injective.eq_iff`, `Equiv.injective`, `Equiv.symm.injective` —
   standard.
10. `LinearEquiv.injective` (via EquivLike) — fallback:
    `(B.equivFun).toEquiv.injective` or `EquivLike.injective`.
11. The `Pow` instance seam: `(O ^ k)` for `O : W →ₗ[ℚ] W` resolves through
    `Module.End`'s monoid; if instance search fails on the raw spelling,
    ascribe `(O : Module.End ℚ W)` at the binder (defeq; also fix the caller).
12. `Finset.sum_apply` (Pi-sums), `Pi.smul_apply`, `Finset.sum_ite_eq`,
    `Finset.mem_Ioi` — standard.

Expected axiom audit: `[propext, Classical.choice, Quot.sound]` only.
-/

end GSTVandermondeKrylov
