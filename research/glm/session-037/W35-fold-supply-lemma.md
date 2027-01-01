# W35 — Fold-supply lemma: one cyclic word from rank-one shift letters (GLM session 037)

## Assignment
Task E.35: formalise the exact letter-supply condition under which the Hodge statement at a
chart yields ONE cyclic word, and its dual obstruction (the fold-supply half of gate C-2,
`GSTCanonicalGenuineFamily.lean:365-366`).  Files: `GLMProposed/GLMS37W35.lean` (new).

## Answer in one sentence
A projector-type letter supply (`d` orthogonal idempotents summing to `1`, every word
diagonal) is cyclic only on fibres of rank ≤ `d`; a shift-letter supply (`k` rank-one
letters `eᵢ ⊗ α_{i+1}` for a basis `α₀,…,α_k` of the fibre with dual functionals `e`) makes
the single word `W = 1 + S` cyclic on the fibre from every Hodge seed `z` with `e₀(z) ≠ 0`
— so "Hodge + shift-letter supply ⇒ one cyclic word at the chart" and "projector supply ⇒
no cyclic word above rank `d`".  The shift supply itself is a condition on which
correspondences exist, is not constructed in the repo for arbitrary `X`, and is OPEN there.
Label: ABSTRACT-LEAN-UNCHECKED (both halves, Mathlib-only Lean written, never compiled).

## Exact statements relied on (file:line, quoted)
* `GSTCanonicalGenuineFamily.lean:365-366`: "C-2 itself is chart-Hodge (HC, certified by
  `hodge_of_closure_gates`) ∧ fold supply (operator) — never a mere technical gate."
* `GSTQuadricRulingLetterSupply.lean:139-140`:
  `noncomputable def quadricFoldOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X :=
  LinearMap.smulRight f β` (abstract; receipts `quadricFoldOperatorOf_α :148`,
  `quadricFoldOperatorOf_β :153`).  Realised only on the quadric world:
  `QuadricRulingLetterRealized :545`, `quadric_supply_of_letterRealized :740`.
* `GSTBlockPairLetter.lean:74-77`: "The only liberty is the extension off the span to the
  ambient `H²` — spent on `LinearMap.exists_extend` … the shift instance is
  `(c, c') := (j, j+1)`."  `blockPairReadFunctional` `:228-232`
  (`Classical.choose (LinearMap.exists_extend …)`), `blockPairShiftOperator` `:295-300`
  (`LinearMap.smulRight (blockPairReadFunctional M ω hω c) …`), `blockPairLetter_supply`
  `:558-575` (licences `hfiber`, `hcoheight`, `hweight`, `hline` — a finite closed
  correspondence on `finiteLineWorld M`).
* `GLMSingleWord.lean` (CI green, run 52994871661, job `verify-glm-universal`):
  `pow_apply_mem_of_invariant` (`:98-102`), `finrank_le_two_of_cyclic_smulRight`
  (`:386-399`: `Submodule.finrank_mono`, `finrank_span_le_card`, `Fintype.card_range_le`,
  `Set.toFinset_card`) — the proof idioms copied here.
* BRIEF §3 F2: a cyclic certificate (`IsKrylovCyclic`, span of `hodgeOrbit = ⊤`) implies the
  Hodge statement for honest letters.

## Result

**Setting.** `F` a ℚ-vector space, `U ≤ F` the Hodge fibre, `α : Fin (k+1) → F` a basis of
`U`, `e : Fin (k+1) → (F →ₗ ℚ)` dual functionals, `e i (α j) = δ_{ij}` (taken as a
hypothesis; the owner manufactures them with `LinearMap.exists_extend`).

**Part A — obstruction (projector supply).** Let `π : Fin d → End(F)` with
`π_i² = π_i`, `π_i π_j = 0` (`i ≠ j`), `∑ π_i = 1`, and let every licensed word be diagonal,
`W = ∑ c_i π_i`.  Then
(a) `W^n = ∑ c_i^n π_i` for all `n` (induction; `∑ c_i π_i · ∑ b_j π_j = ∑ c_i b_i π_i` by
    orthogonality and idempotency);
(b) `span{(W^n) z : n ∈ ℕ} ≤ span{π_i z : i < d}` (apply (a) to `z`);
(c) if the orbit of `z` is cyclic on `U` (`span = U`) then `finrank U ≤ d`.
*Proof of (c).* `U ≤ span{π_i z}` by (b), `finrank (span{π_i z}) ≤ #{π_i z} ≤ d`.
This is the dual of F3 (`pow_mem_of_quadratic`, `smulRight_span_le`: a single rank-one
letter is cyclic only up to rank 2): *no Hodge-theoretic input makes a projector-type
supply cyclic on a fibre of rank > d*.  Lefschetz-star-type supplies are of this form.

**Part B — supply lemma (rank-one shift letters).** Define the nilpotent shift
`S := ∑_{i<k} (e i).smulRight (α (i+1))`, i.e. `S v = ∑_{i<k} e_i(v) α_{i+1}`, and the
single word `W := 1 + S`.  Then
(d) `S α_i = α_{i+1}` for `i < k` and `S α_k = 0`; more generally `S^p α_j = α_{j+p}` if
    `j + p ≤ k`, and `S^p α_j = 0` if `j + p > k` (so `S^{k+1} = 0`);
(e) `S^m z ∈ span{(W^n) z : n}` for all `m` (the span is invariant under `S = W − 1`
    because it is invariant under `W`; no binomial expansion is needed);
(f) **Main.** If `z ∈ U` and `e 0 z ≠ 0` then `span{(W^n) z : n ∈ ℕ} = U`.
*Proof of (f).* Dual expansion `z = ∑ e_j(z) α_j` (`span_induction` on `U = span α`).
Downward induction on the basis, by co-distance `n = k − i`: if every `α_l` with `l > i` lies
in `K := span{(S^p) z}`, then `α_i ∈ K`.  Indeed `(S^i) z = ∑_j e_j(z) S^i α_j =
e₀(z) α_i + (a combination of `α_l`, `l > i`)`, so `e₀(z) α_i ∈ K`, and `e₀(z) ≠ 0` gives
`α_i = e₀(z)⁻¹ • (e₀(z) α_i) ∈ K`.  Hence `U = span α ≤ K`.  By (e), `K ≤ span{(W^n) z}`;
conversely `U` is invariant under `S` (each `S α_j ∈ U`) hence under `W`, so
`span{(W^n) z} ≤ U`.  ∎

**Remark on the task's "careful".**  The task text worried that the downward step at index
`i` needs `e_{k−1−i}(z) ≠ 0`, i.e. all coefficients nonzero.  That is not so: at step `i`
the *new* vector is `α_i` (the `j = 0` term of `S^i z`), with coefficient `e₀(z)`; the top
term `e_{k−1−i}(z) α_{k−1}` is one of the *already known* vectors.  So the main theorem is
stated and proved with the weaker hypothesis `e 0 z ≠ 0` (a seed outside one coordinate
hyperplane) — as the task originally asked, and stronger than the "all `e i z ≠ 0`" version.

**Why the supply condition is not Hodge-strength, and why it is still open.**  The supply
lemma is a *conditional* statement about the operator algebra of a chart: if the licensed
letters (cohomology operators of realised correspondences) contain the `k` rank-one maps
`v ↦ e_i(v) α_{i+1}` for some basis of the Hodge fibre, then `1 + S` is a cyclic word.
As a linear-algebra statement it carries no Hodge-theoretic content and asserts no
existence; it cannot be Hodge-strength.  What *would* be Hodge-strength (by F2) is the
existence, on arbitrary smooth projective `X` and arbitrary `p`, of honest, Hodge-compatible
letters realising those rank-one maps together with a Hodge seed `z` with `e₀(z) ≠ 0` — and
that existence is not constructed anywhere in the repo (next section).  The obstruction
half applies symmetrically: a supply whose words are all diagonal in a Lefschetz-type
projector family can never close C-2 on a fibre of rank > d, however strong the Hodge input.

## Lean file
`GLMProposed/GLMS37W35.lean` (273 lines — over the 230 target because the full proof of
(f) is delivered rather than stopping at (e); `import Mathlib`, no repo imports).  Label:
ABSTRACT-LEAN-UNCHECKED.  Theorems: `diag_mul`, `diag_pow` (a), `diag_orbit_le` (b),
`diag_cyclic_rank_le` (c), `shift`, `shiftWord`, `shift_apply`, `shiftWord_apply`,
`shift_apply_castSucc`, `shift_apply_last` (d), `shift_apply_lt`, `shift_pow_apply_lt`,
`shift_pow_apply_ge` (d′), `dual_expansion`, `pow_apply_mem_of_invariant`, `shift_mem_U`
(`U` invariant), `shift_pow_z`, `tri_step`, `all_basis_mem`, `shift_pow_mem_span` (e),
`cyclic_of_shift_supply` (f, MAIN).  `#print axioms` for all 19 theorems.
Identifier audit: every Mathlib name used occurs in a repo `.lean` file (grep):
`Finset.sum_mul/mul_sum/sum_eq_single/sum_eq_single_of_mem/sum_eq_zero/sum_erase_add/
mem_erase/mem_univ/smul_sum/sum_add_distrib/sum_congr`, `smul_mul_smul` (1 file),
`LinearMap.sum_apply/smulRight_apply/add_apply/smul_apply`, `Submodule.span_le/
span_induction/sum_mem/sub_mem/add_mem/smul_mem/zero_mem/subset_span/finrank_mono`,
`finrank_span_le_card`, `Fintype.card_range_le`, `Set.toFinset_card`, `Set.range_subset_iff`,
`Set.mem_range_self`, `Fin.ext/val_castSucc/val_succ/val_last/lastCases`, `add_sub_cancel_left`,
`inv_smul_smul₀`, `pow_succ'`, `pow_zero`, `Module.End.mul_apply/one_apply`, `map_sum`,
`map_smul`, `map_add`, `map_zero`, `if_pos`, `if_neg`, `zero_smul`, `one_smul`, `omega`.
`Commute.add_pow`, `Nat.succ_choose`, `Finset.sum_mul_sum`, `Submodule.finrank_le_finrank_of_le`,
`Set_finrank_range_le` do NOT occur in the repo and are NOT used (replaced by `diag_mul`, the
invariance argument for (e), and `Submodule.finrank_mono`).
Elaboration risks for the CI job (unverifiable here, no toolchain): (i) `hα` is a `variable`
used only in proofs, relying on Lean's inclusion of proof-used variables; (ii) `LinearMap.sum_apply`
is applied to a `Module.End ℚ F`-typed sum and `smul_mul_smul` to `Module.End` scalars (both
rely on `Module.End` being reducible, as the owner's `GSTOwnerExoticPairCollision.lean:18-24`
`jetReturn` idiom does for plain `Y →ₗ[ℚ] Y`); (iii) `Submodule.span_induction` is called in the
argument order `(mem) (zero) (add) (smul) (h)` seen in the owner usages
`refine Submodule.span_induction ?_ ?_ ?_ ?_ hx` (`GSTBirthIntegralExactness.lean:201`,
`GSTAmbientProjectiveChartLaw.lean:151`, `GSTPositiveDimensionalLiveWeightLaw.lean:401`) and in
`GLMSingleWord.lean:136`.
In `diag_cyclic_rank_le` the hypothesis `z ∈ U` is kept for fidelity to the assignment but is
not needed (it follows from `W^0 = 1`).

## Places that supply the wanted cycle under another name
* `GSTQuadricRulingLetterSupply.lean:139-148` — `quadricFoldOperatorOf`: ONE rank-one letter
  `v ↦ f(v) β` for arbitrary `α β f g`; by F3 (`smulRight_span_le`) a word built from one such
  letter is cyclic only up to rank 2.  Realised (`QuadricRulingLetterRealized :545`,
  `quadric_supply_of_letterRealized :740`) only on the quadric world `quadricWorld m`.
* `GSTBlockPairLetter.lean:295-300, :558-575` — `blockPairShiftOperator c c'`, a single
  `LinearMap.smulRight` shift instance `(c, c') := (j, j+1)` with the functional manufactured
  by `LinearMap.exists_extend` (`:228-232`); `blockPairLetter_supply` packages a HodgeCompatible
  letter under the geometric licences `hfiber/hcoheight/hweight/hline` on `finiteLineWorld M`
  only.  This is exactly the shape `shift` sums — but it is supplied for the finite-line world,
  not for arbitrary `X`, and one block-pair letter is one matrix unit, not the whole bank
  `e_i ⊗ α_{i+1}` (`i < k`) with a dual basis that Part B needs.
* None found that constructs, for arbitrary `V` and `p`, a basis of `ClassicalHodgeFiber V H p`
  with dual functionals and the `k` rank-one shift letters as honest letters.

## What remains
1. **Geometric shift-letter supply (OPEN, Hodge-strength by F2 if honest):** for every chart
   `(V, H, p)`, produce `k + 1` honest (`HodgeCompatible`, naturality square) letters whose
   cohomology operators are `v ↦ e_i(v) α_{i+1}` (`i < k`) for a basis `α` of the rational
   Hodge fibre, and a Hodge seed `z` with `e₀(z) ≠ 0`.  Then `GLMS37W35.cyclic_of_shift_supply`
   gives `span{(W^n) z} = U` for the single word `W = 1 + S`, which is `IsKrylovCyclic`
   (`GSTHodgeSingleHypothesisOrbitCore.lean:34`) as soon as the fibre is `U`.
2. **Link to the owner's statement** (`LEAN-UNCHECKED`, repo-typed): a wrapper reading
   `cyclic_of_shift_supply` for `F := ClassicalHodgeFiber`, `U := ⊤`.  Not written here.
3. **Seed condition:** `e 0 z ≠ 0` is needed (for `k ≥ 1` the seed `z = α_1` has `e₀(z) = 0`
   and `span{(W^n) z} = span{α_1,…}` ≠ `U`); which Hodge classes satisfy it at a given chart
   is a geometric question not addressed here.
4. Kernel check of `GLMS37W35.lean` on the `verify-glm-proposed-mathlib` matrix.
