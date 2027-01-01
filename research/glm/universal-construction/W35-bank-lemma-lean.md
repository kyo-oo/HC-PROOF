# W35 (E.35) — Formalize the strongest new bank lemma (GLM worker 35, 2027-01-01)

Labels: GLM-PROPOSED (Lean, UNCHECKED — no toolchain in the sandbox) / GLM-INFERENCE (paper) / OPEN.
File: `GLMProposed/GLMUCW35.lean` (318 lines, `import Mathlib` only, namespace `GLMUC35`, 21 theorems
each ending in `#print axioms`, no placeholder/axiom/`native`-style escape). Pinned Mathlib
`/tmp/mathlib-src/mathlib4-4.33.0-rc2` is PRESENT; every name below was read in it. Names are disjoint
from the parallel session (`GLMS37W14`: integer-digit superincreasing decoding; `GLMS37W16`: pairing
witness; `GLMS37W35`: fold supply); neither defines `pushRead`. Siblings `GLMUCW36` (conductor) and
`GLMUCW37` (live seeds) are in their own namespaces; no shared declaration.
`lakefile.toml` and the CI matrix were edited by ANOTHER party at 17:43 to register `GLMProposed.GLMUCW35`
(not by this worker, who committed nothing); the file stays UNCHECKED until that run reports.
CHECK, not a proof: `python3 -I /tmp/w35_check/check_w35.py` — exact rationals, 3000 random banks
covering every statement below, plus 1500 random schedules for minimality — 0 failures.

## 1. Target statement (exact Lean types; `variable {N : ℕ}`)

Abstract read (W06 §3, W14 §3, W16 §2.1 (F)): `base = q (cl Z_I)`, `v i = q (cl [W_i])`, `d = p - c`.

| # | declaration | statement |
|---|---|---|
| 1 | `pushRead (base : ℚ) (v : Fin N → ℚ) (d : ℕ) (m : Fin N → ℕ) : ℚ` | `base - ∑ i, v i * (m i : ℚ) ^ d` |
| 1 | `one : Fin N → ℕ`, `two (i : Fin N) : Fin N → ℕ` | `fun _ => 1`, `Function.update one i 2` |
| 2 | `pushRead_sub_update base v d m i k` | `pushRead base v d (update m i k) - pushRead base v d m = -(v i * ((k : ℚ) ^ d - (m i : ℚ) ^ d))` |
| 2 | `two_pow_sub_one_ne_zero (hd : 0 < d)` | `(2 : ℚ) ^ d - 1 ≠ 0` |
| 2 | `pushRead_two_sub_one base v d i` | `pushRead base v d (two i) - pushRead base v d one = -(v i * ((2 : ℚ) ^ d - 1))` |
| 2 | `decode (hd : 0 < d) base v i` | `-(pushRead base v d (two i) - pushRead base v d one) / ((2 : ℚ) ^ d - 1) = v i` |
| 2 | `visible_iff (hd : 0 < d) base v` | `(∃ i, v i ≠ 0) ↔ ∃ i, pushRead base v d (two i) ≠ pushRead base v d one` |
| 3 | `pushRead_ne_zero_of_dominant base v d m i₀ (h)` | `h : |base| + ∑ j ∈ univ.erase i₀, |v j| * (m j : ℚ) ^ d < |v i₀| * (m i₀ : ℚ) ^ d → pushRead base v d m ≠ 0` |
| 3 | `pushRead_ne_zero_of_step base v d i₀ M (h)` | `h : |base| + ∑ j, |v j| < (M : ℚ) ^ d * |v i₀| → pushRead base v d (Function.update one i₀ M) ≠ 0` (ANY `i₀`) |
| 3 | `pushRead_ne_zero_superincreasing_last base v d M (hM : 1 ≤ M) (h)` (`v : Fin (n+1) → ℚ`) | `h : |base| + ∑ j, |v j| < (M : ℚ) ^ d * |v (Fin.last n)| → pushRead base v d (fun i => M ^ ((i : ℕ) + 1)) ≠ 0` |
| 4 | `killer_read m* d i₁ i₂` | `pushRead 0 (killer m* d i₁ i₂) d m* = 0` (no hypothesis) |
| 4 | `killer_ne_zero m* d i₁ i₂ (h : i₂ ≠ i₁) (h₁)` | `h₁ : ((m* i₁ : ℕ) : ℚ) ^ d ≠ 0 → killer m* d i₁ i₂ ≠ 0` |
| 4 | `single_pattern_killed (hN : 2 ≤ N) (hd : 0 < d) m*` | `∃ v : Fin N → ℚ, v ≠ 0 ∧ pushRead 0 v d m* = 0` |
| 4 | `all_steps_eq_one_iff (hd : 0 < d) base v` | `(∀ i, pushRead base v d (two i) = pushRead base v d one) ↔ v = 0` |
| 4 | `schedule_failure_set base v d` | `pushRead base v d one = 0 ∧ v = 0 ↔ base = 0 ∧ v = 0` |
| 4 | `schedule_detects (hd : 0 < d) base v (h : ¬ (base = 0 ∧ v = 0))` | `∃ m, (m = one ∨ ∃ i, m = two i) ∧ pushRead base v d m ≠ 0` |
| 4 | `schedule_detects_set …` | `∃ m ∈ ({one} ∪ Set.range two : Set (Fin N → ℕ)), pushRead base v d m ≠ 0` |
| 5 | `dichotomy (hd : 0 < d) base v` | `(∃ m, pushRead base v d m ≠ 0) ↔ (base ≠ 0 ∨ ∃ i, v i ≠ 0)` |

Helpers: `one_apply`, `sum_split (f i) : ∑ j, f j = (∑ j ∈ univ.erase i, f j) + f i`, `sum_update`,
`pushRead_one : pushRead base v d one = base - ∑ i, v i`, `sum_single`. `killer m* d i₁ i₂ j :=
(if j = i₁ then 1 else 0) * (m* i₂ : ℚ) ^ d + (if j = i₂ then 1 else 0) * -((m* i₁ : ℚ) ^ d)`, i.e.
`v i₁ = (m* i₂)^d`, `v i₂ = -(m* i₁)^d`, zero elsewhere (the item's `v i₁ (m* i₁)^d + v i₂ (m* i₂)^d = b = 0`).

## 2. Proofs (GLM-PROPOSED) and the paper behind them

* (2) `sum_update` splits the read-sum with `Finset.sum_erase_add` and rewrites the untouched terms with
  `Function.update_of_ne`; everything else is `ring`. `decode` is `pushRead_two_sub_one`, `neg_neg`,
  `div_eq_iff`. Decoding is UNCONDITIONAL (no bound on `v`, `N+1` reads) — W06 L1 / W14 C1.
* (3) `pushRead_ne_zero_of_dominant`: from `pushRead = 0`, `v i₀ (m i₀)^d = base - ∑_{j≠i₀} …` (`linarith`);
  `Finset.abs_sum_le_sum_abs` + `Finset.sum_le_sum` + `abs_mul` bound the tail, `abs_add_le` + `abs_neg`
  the baseline; contradiction. `pushRead_ne_zero_of_step` applies it to `update one i₀ M` (the other
  coordinates have weight `1^d = 1`). `pushRead_ne_zero_superincreasing_last` puts `T := (M : ℚ)^d ≥ 1`
  (`one_le_pow₀`), rewrites `((M ^ (j+1) : ℕ) : ℚ) ^ d = T ^ (j+1)` (`Nat.cast_pow`, `pow_mul`), bounds
  `T ^ (j+1) ≤ T ^ n` for `j ≠ last n` (`pow_le_pow_right₀`, `Fin.val_injective` + `Fin.val_last` for
  `j.val ≠ n`), multiplies the hypothesis by `T ^ n > 0` (`mul_lt_mul_of_pos_left`) — W06 L2 / W14 C2.
* (4) `single_pattern_killed` (W16 §4.2 CM1): if some `m* i₀ ≠ 0`, pick `i₂ ≠ i₀` by `Fin.lastCases`
  (`Fin.castSucc_ne_last`) and use `killer` at `(i₀, i₂)`, nonzero because `(m* i₀)^d ≠ 0`
  (`pow_ne_zero`, `Nat.cast_ne_zero`); if `m* ≡ 0` then `v ≡ 1` reads `0 - ∑ 1 · 0^d = 0` (`zero_pow hd`).
  `all_steps_eq_one_iff` ← is `decode` with equal reads; → is `simp [pushRead]`. `schedule_detects` is
  the contrapositive: all `N+1` reads zero ⇒ `v = 0` ⇒ `pushRead base v d one = base = 0`.
* (5) Forward (W16 S3): `base = 0`, `v = 0` ⇒ every read is `0`. Backward: `schedule_detects`.

## 3. Mathlib names (pinned source, file:line) — all read in `/tmp/mathlib-src/mathlib4-4.33.0-rc2`

| name | file:line | note |
|---|---|---|
| `Finset.sum_erase_add` | `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:746-748` | `to_additive` of `prod_erase_mul (s) (f) (h : a ∈ s)`; 12 owner files |
| `Finset.sum_add_distrib` | `…/Group/Finset/Basic.lean:301-302` | `to_additive` of `prod_mul_distrib`; 100 owner files |
| `Finset.sum_eq_single_of_mem` | `…/Group/Finset/Basic.lean:335-337` | `to_additive`; 8 owner files |
| `Finset.sum_const_zero` | `Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean:391-392` | `to_additive` of `prod_const_one`; 15 owner files |
| `Finset.sum_le_sum` | `Mathlib/Algebra/Order/BigOperators/Group/Finset.lean:108-109` | `to_additive` of `prod_le_prod'`; 37 owner files |
| `Finset.abs_sum_le_sum_abs` | `Mathlib/Algebra/Order/BigOperators/Group/Finset.lean:315-317` | `(f) (s)` explicit; 6 owner files |
| `Finset.mem_erase` | `Mathlib/Data/Finset/Erase.lean:57` | `a ∈ erase s b ↔ a ≠ b ∧ a ∈ s` |
| `Function.update_self` / `update_of_ne` | `Mathlib/Logic/Function/Basic.lean:642` / `:646` | `update_of_ne (h : a ≠ a') v f : update f a' v a = f a` |
| `abs_mul` | `Mathlib/Algebra/Order/Ring/Abs.lean:49` | 13 owner files |
| `pow_nonneg` | `Mathlib/Algebra/Order/GroupWithZero/Basic.lean:378` | `(ha : 0 ≤ a) (n) : 0 ≤ a ^ n` |
| `one_le_pow₀` / `one_lt_pow₀` | `Mathlib/Algebra/Order/GroupWithZero/Basic.lean:440` / `:443` | `0`-suffixed names of this Mathlib; NOT used by owner files |
| `pow_le_pow_right₀` | `Mathlib/Algebra/Order/GroupWithZero/Basic.lean:457` | `(ha : 1 ≤ a) (hmn : m ≤ n)`; NOT used by owner files |
| `pow_ne_zero` | `Mathlib/Algebra/GroupWithZero/Basic.lean:258` | `(n) (h : a ≠ 0)`; 34 owner files |
| `div_eq_iff` | `Mathlib/Algebra/GroupWithZero/Units/Basic.lean:346` | `(hb : b ≠ 0) : a / b = c ↔ a = c * b`; 9 owner files |
| `mul_lt_mul_of_pos_left` | `Mathlib/Algebra/Order/GroupWithZero/Defs.lean:234` | 13 owner files |
| `mul_le_mul_of_nonneg_right` | `Mathlib/Algebra/Order/GroupWithZero/Defs.lean:230` | 17 owner files |
| `Nat.cast_nonneg` / `Nat.cast_ne_zero` | `Mathlib/Data/Nat/Cast/Order/Ring.lean:30` / `Mathlib/Algebra/CharZero/Defs.lean:74` | |
| `Fin.castSucc_ne_last` | `Mathlib/Data/Fin/SuccPred.lean:202` | |
| `Fin.val_injective` | `Mathlib/Data/Fin/Basic.lean:66` | 9 owner files |
| `Set.mem_union_left` / `mem_union_right` | `Mathlib/Data/Set/Basic.lean:604` / `:607` | |
| `Set.mem_singleton` / `Set.mem_range` | `Mathlib/Data/Set/Insert.lean:180` / `Mathlib/Data/Set/Operations.lean:175` | |
| `pow_succ` | `Mathlib/Algebra/Group/Defs.lean:696` | `a ^ (n + 1) = a ^ n * a` |

Core names (NOT in the Mathlib tree; attested by CI-compiled owner files): `abs_add_le`
(`GSTNativeActualProbeExit.lean:14`), `abs_neg` (3 files), `abs_nonneg` (14), `abs_of_nonneg` (14),
`Finset.sum_congr` (266), `Finset.mul_sum` (95), `Nat.cast_pow` (`GSTGraphV2CanonicalTerminalExtinctionProbe.lean:144`),
`Nat.cast_one`/`Nat.cast_zero`, `pow_mul` (38), `pow_zero` (58), `one_pow` (24), `zero_pow` (5),
`Pi.zero_apply` (20), `Fin.lastCases` (`GSTHodgeWaveCurvatureCyclicAugmentation.lean:93`; Mathlib
`Data/Fin/SuccPred.lean:195,199,207`), `Fin.val_last` (3), `Fin.isLt`, `if_pos rfl` (86) / `if_neg` (189),
`sub_eq_add_neg` (23), `sub_eq_zero`, `sub_self`, `neg_eq_zero`, `zero_div`, `zero_sub`, `neg_neg`,
`mul_eq_zero`, `mul_le_mul_of_nonneg_left` (32), `add_mul`, `mul_comm`, `zero_lt_one`, `lt_of_lt_of_le`,
`funext`, `congrFun`, `absurd`, `Or.inl/inr`, `Ne.symm`, `le_trans`.
Tactics: `ring`, `linarith`, `omega`, `norm_num`, `simp`/`simp only`, `rw`, `split_ifs`, `push_neg`,
`by_contra`, `by_cases`, `rcases`/`rintro`/`obtain`, `refine`, `exact_mod_cast`, `funext`.
NOT used (absent from the pin or wrong form): `Nat.one_lt_two_pow` (unpinned; replaced by
`one_lt_pow₀`), `abs_sub_le` (pinned form is the 3-argument one), `Fin.zero_ne_last`, `Fin.val_ne_iff`,
`Prod.mk.inj_iff` (`(base, v) ≠ (0,0)` is written `¬ (base = 0 ∧ v = 0)`).

## 4. Integrator obligations (compile risks, in order of likelihood)

1. `pushRead_two_sub_one` ends with `simp` normalising `((2 : ℕ) : ℚ) ^ d` to `(2 : ℚ) ^ d` via the core
   cast lemma; if `simp` over-simplifies, replace by `push_cast` or state the lemma with `((2 : ℕ) : ℚ) ^ d`.
2. `single_pattern_killed`: `obtain ⟨n, rfl⟩ : ∃ n, N = n + 1` substitutes the section variable `N`, then
   `refine Fin.lastCases (fun h₀ => ?_) (fun i h₀ => ?_) i₀` after `revert h₀` (motive inferred).
3. `pushRead_ne_zero_superincreasing_last`: `simp only [hcast, Fin.val_last]` must beta-reduce
   `(fun i => M ^ (↑i + 1)) j` before `hcast`; final step is one `linarith` over six `have`s.
4. `pushRead_ne_zero_of_dominant`: `simpa only [abs_neg, sub_eq_add_neg] using abs_add_le base (-(…))`.
5. `pushRead_ne_zero_of_step`: `rw [hsum, Function.update_self, mul_comm ((M : ℕ) : ℚ) ^ d |v i₀|]`.
6. `one_le_pow₀`, `one_lt_pow₀`, `pow_le_pow_right₀` exist in the pin but no owner file uses them yet.

## 5. What is paid / assumed / open

* PAID (Mathlib): the names of §3. PAID (DOT, paper): the difference law `Q(J(m)) − Q(I) = −∑ m_i^d q([W_i])`.
* GLM-PROPOSED: every Lean statement of §1 (unchecked). GLM-INFERENCE: the bridge below.
* OPEN (geometry, NOT in the file): (i) the bridge `q (cl Z_{J(m)}) = pushRead (q (cl Z_I)) (fun i => q (cl [W_i])) (p - c) m`
  — W16 §2.1 (F), W14 §3 — needs `cl ∘ π_* = π_* ∘ cl` (W07 §5) and the symbolic law `κ_W = m_W^{p−c}` (W06 §2);
  (ii) `d = p - c ≥ 1` from `c < p`; (iii) realisable independent exponents `bankIdeal W m` (W14 §4.2), so that the
  `N+1` ideals `J(m)`, `m ∈ {one} ∪ {two i}`, exist — the schedule costs `N+1` pushes, not one; (iv) minimality of
  `N+1` (rank of the rows `(1, (m^d)_0, …, (m^d)_{N−1})`) is checked numerically but NOT in Lean (needs `Matrix.rank`);
  (v) the acquisition `∃ i, v i ≠ 0 ∨ base ≠ 0` (`ForcedJumpAcquisition`, W11 §1): the schedule only DECIDES it.
* ASSUMED: nothing beyond Mathlib.

## 6. Counter-model / failed identity

* The item's general claim "weights `m i = M ^ i` (or `M ^ (i+1)`) make the read nonzero whenever
  `M^d |v i₀| > |base| + ∑_j |v j|`" is FALSE for `i₀` below the last index: `N = 2, d = 1, v = (1, −1/2)`,
  `base = 0, i₀ = 0, M = 2` satisfies `2 · 1 > 3/2` and reads `0 − (1·2 + (−1/2)·4) = 0` (CHECK). Later weights
  are larger, so only the last index can dominate. Correct general statement: `pushRead_ne_zero_of_step`
  (a single-coordinate step, ANY `i₀`); the superincreasing pattern is proved at `Fin.last` only.
  No reordering of the bank is needed for the step; for the superincreasing pattern the integrator must
  permute the bank so that the visible atom is last (W14 §5 "no reordering" refers to `max {i : v i ≠ 0}`).
* A single fixed pattern never suffices (`single_pattern_killed`): its failure set is a hyperplane through
  `0` of `ℚ^{N+1}`, so a one-push procedure with q-independent weights does not exist for `N ≥ 2` (W16 CM1).
  The all-zero pattern is covered by the second branch (`v ≡ 1`), not by the two-index construction.
