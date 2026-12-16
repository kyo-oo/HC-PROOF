# 6-b-i — THE VANDERMONDE-KRYLOV CORE (commander-authored)

## Provenance
Three sub-agent attempts on this content died (two context deadlines, one empty
response) — the META-THINKING verdict: the module carries the highest
Mathlib-API risk density (nonsingInv extraction, vandermonde determinant
orientation, Fin/ℕ power bridging) and the deepest verified-context holder is
the commander. Commander-authored; the pinned interface was dictated to lane
6-b-ii BEFORE authoring (the discharge module consumes
`krylov_span_eq_top_of_basis_diagonal B O lam hdist hdiag s hs` by that exact
spelling — verified at the call site, GSTWeightZeroVandermondeDischarge.lean:183).

## Content (pure Mathlib import; no repo imports)
1. `vandermonde_system_det_ne_zero` — det(vandermonde lamf * diagonal vf) ≠ 0
   from injectivity + nowhere-vanishing (det_vandermonde orientation:
   ∏_{i<j} (lamf j − lamf i); det_diagonal: ∏ vf).
2. `fin_coefficients` — the entire spanning content: the jj-row of the
   nonsingInv gives coefficients whose power-evaluation is the Kronecker delta
   (one Matrix.nonsing_inv_mul identity + mul_apply/one_apply extraction).
3. `krylov_span_eq_top_of_diagonal_distinct` — function-space form: the
   power family spans ι → ℚ (indicators in the span via fin_coefficients;
   every function decomposes through the indicators).
4. `krylov_span_eq_top_of_basis_diagonal` — basis form (the pinned interface):
   orbit formula by induction (pow_succ' + Module.End.mul_apply), equivFun
   coordinates (Basis.equivFun_apply + repr_self + single_apply), the same
   fin_coefficients extraction, LinearEquiv injectivity, Basis.sum_repr
   decomposition.

## Flagged API (the repair map, in-module footer)
Matrix.nonsing_inv_mul (order fallback mul_nonsing_inv), Matrix.mul_diagonal,
Submodule.eq_top_iff' (fallback eq_top_iff), Finset.prod_ne_zero_iff,
det_vandermonde orientation, LinearMap.one_apply / Module.End.mul_apply /
pow_succ', Basis.sum_repr / equivFun_apply / repr_self, Finsupp.single_apply
orientation (simp), Function.Injective.eq_iff, LinearEquiv.injective
(EquivLike), the Module.End Pow-instance seam on the raw (W →ₗ[ℚ] W) spelling.
