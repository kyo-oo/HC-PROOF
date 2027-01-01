# W36 (E.36) — The probe / landing lemma, abstract Lean (GLM worker 36, 2027-01-01)

Item E.36 "Formalize the probe or landing lemma". Branch `glm53/universal-gst-word`; Mathlib pinned at
`/tmp/mathlib-src/mathlib4-4.33.0-rc2`. Files written (only these two): `GLMProposed/GLMUCW36.lean` (301 lines,
`import Mathlib`, namespace `GLMUC36`, 23 theorems each with `#print axioms`) and this note. No lake/lean was run:
every Lean statement here is GLM-PROPOSED (UNCHECKED). Namespaces of the parallel session (`GLMS37W17`, `GLMS37W20`,
`GLMS37W25`, note code `GLMUA17`/`GLMUA20`) are untouched; all names below are new. Checks: `python3 -I
/tmp/w36_check/check_w36.py` (checks, not proofs). Labels: OWNER / GLM-PROPOSED / GLM-INFERENCE / OPEN.

## 1. Target statements (exact Lean types; `variable {E} [AddCommGroup E] [Module ℚ E]`)
Scene: `B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ` (curried; cup product + integration), `pairLeft B x := LinearMap.flip B x`
(`GLMUCW36.lean:35`), so `pairLeft B x y = B y x` (`:37`, `rfl`). A detector is `pairLeft B β`.

(1) TYPE SELECTION — W25 Lemma 5, abstract (`:49`):
`theorem type_selection {H K : Submodule ℚ E} (hHK : ∀ x ∈ H, ∀ y ∈ K, B x y = 0) {β βH βK : E} (hβ : β = βH + βK)
(hH : βH ∈ H) (hK : βK ∈ K) {x : E} (hx : x ∈ H) : B x β = B x βH`
`detector_type_selection` (`:56`): `pairLeft B β x = pairLeft B βH x` on `H`; `detector_of_mem_K_kills_H` (`:62`):
`β ∈ K → pairLeft B β x = 0` for `x ∈ H`; `hodgeComponent_unique` (`:69`): `Disjoint H K` makes `βH` unique.

(2) CONDUCTOR READ — W25 §5.4 (`:92`-`:141`): `conductorLetter B δ c := (pairLeft B δ).smulRight c : Module.End ℚ E`,
`conductorLetter B δ c x = B x δ • c` (`:94`). Product formula (`:99`):
`pairLeft B β (conductorLetter B δ c x) = B x δ * B c βH` (under the hypotheses of (1) and `hc : c ∈ H`).
Dichotomy (`:108`): `(∃ δ ∈ A', B x δ ≠ 0) ↔ ¬ ∀ δ ∈ A', B x δ = 0`; `Set.EqOn` form (`:121`):
`↔ ¬ Set.EqOn (fun δ => B x δ) 0 A'`. Landing (`:128`): `B c βH ≠ 0 → B x δ ≠ 0 → pairLeft B β (conductorLetter B δ c x) ≠ 0`.
`seeing_conductor_not_detector_class` (`:137`): `B x βH = 0 → B x δ ≠ 0 → ∀ a : ℚ, δ ≠ a • βH` (W25 §5.3).

(3) DEFINITE PAIRING — W17 §c `primitive_definite` (`:153`-`:210`):
`theorem definite_self_pairing_ne_zero (P : Submodule ℚ E) (σ : ℚ) (hdef : ∀ x ∈ P, x ≠ 0 → 0 < σ * B x x)
{x : E} (hx : x ∈ P) (hne : x ≠ 0) : B x x ≠ 0`; `definite_functional_reads` (`:162`):
`pairLeft B x x ≠ 0 ∧ pairLeft B x ≠ 0`; `sign_ne_zero` (`:175`): `(σ = 1 ∨ σ = -1) → σ ≠ 0`.
FAILURE: `exB x y = x₀ y₀ − x₁ y₁` (`:180`), `exB_signature` (`:190`: `1`, `-1`, `0` on the standard basis),
`exv_ne_zero` (`:195`: `![1,1] ≠ 0`), `exB_self` (`:201`: `exB ![1,1] ![1,1] = 0`), `exB_indefinite` (`:206`: no `σ`
makes `σ • exB` positive definite on `Fin 2 → ℚ`).

(4) RADICAL — W20 §6 (`:223`-`:273`), `variable {C} [AddCommGroup C] [Module ℚ C]`:
`def GRadical (T : C →ₗ[ℚ] E) (G : Set (E →ₗ[ℚ] ℚ)) : Submodule ℚ E := LinearMap.range T ⊓ (Submodule.span ℚ G).dualCoannihilator`
`mem_GRadical_iff_span` (`:227`): `u ∈ GRadical T G ↔ u ∈ LinearMap.range T ∧ ∀ g ∈ Submodule.span ℚ G, g u = 0`
(the task's statement); `mem_GRadical_iff` (`:232`): `↔ u ∈ range T ∧ ∀ g ∈ G, g u = 0` (family form);
`radical_dichotomy` (`:247`): `u ∈ range T → (∃ g ∈ G, g u ≠ 0) ∨ u ∈ GRadical T G`;
`radical_eq_bot_iff` (`:259`): `GRadical T G = ⊥ ↔ ∀ u ∈ range T, u ≠ 0 → ∃ g ∈ G, g u ≠ 0`.

## 2. Proofs (pure ℚ-linear algebra; every step is a `rw` with the names of §3)
* (1) `rw [hβ, LinearMap.map_add, hHK x hx βK hK, add_zero]`: `B x (βH + βK) = B x βH + B x βK` and `B x βK = 0`
  by orthogonality. `hodgeComponent_unique`: `βH − βH' = βK' − βK` (`abel`, `rw [h]`) lies in `H ⊓ K = ⊥`
  (`disjoint_iff`), so `βH = βH'` (`sub_eq_zero`).
* (2) `rw [conductorLetter_apply, LinearMap.map_smul, smul_eq_mul, pairLeft_apply, type_selection]`:
  `pairLeft B β (B x δ • c) = B x δ • pairLeft B β c = B x δ * B c βH`. Landing: `mul_ne_zero`. Dichotomy: `by_contra`
  twice (classical). `Set.EqOn` form: `Iff.rfl` (`Set.EqOn f 0 s` unfolds to `∀ x ∈ s, f x = 0`).
* (3) `hdef` at `x` gives `0 < σ * B x x`; `B x x = 0` makes it `0 < 0` (`lt_irrefl`). The functional statement is the
  same equality read through `pairLeft`; nonzero-ness of the functional via `rw [h0, LinearMap.zero_apply]`.
* (4) `rw [GRadical, Submodule.mem_inf, Submodule.mem_dualCoannihilator]` is the span form; the family form is
  `Submodule.span_induction` (cases `mem`, `zero`, `add`, `smul`). Dichotomy: `by_cases` on `∃ g ∈ G, g u ≠ 0`.
  `radical_eq_bot_iff`: `Submodule.eq_bot_iff`, `Submodule.mem_bot`.

## 3. Mathlib names (all confirmed in the pinned source; file:line)
| name | site | use |
|---|---|---|
| `Module.Dual` (abbrev `M →ₗ[R] R`) | `Mathlib/LinearAlgebra/Dual/Defs.lean:62` | makes `Submodule.span ℚ G` eligible below |
| `Submodule.dualCoannihilator` | `Mathlib/LinearAlgebra/Dual/Defs.lean:355` — `Φ.dualAnnihilator.comap (Module.Dual.eval R M)`, argument `Φ : Submodule R (Module.Dual R M)` | `GRadical` |
| `Submodule.mem_dualCoannihilator` (simp) | `Mathlib/LinearAlgebra/Dual/Defs.lean:359` — `x ∈ Φ.dualCoannihilator ↔ ∀ φ ∈ Φ, φ x = 0` | `mem_GRadical_iff_span` |
| `Submodule.dualCoannihilator_bot` (simp) | `Mathlib/LinearAlgebra/Dual/Defs.lean:399` — `(⊥ : Submodule R (Dual R M)).dualCoannihilator = ⊤` | reading of §6 (`G = {0}`) |
| `Submodule.span_induction` | `Mathlib/LinearAlgebra/Span/Defs.lean:139` | family form |
| `Submodule.subset_span` | `Mathlib/LinearAlgebra/Span/Defs.lean:77` | family form |
| `Submodule.mem_inf`, `Submodule.mem_bot`, `Submodule.eq_bot_iff` | `Mathlib/Algebra/Module/Submodule/Lattice.lean:215`, `:74`, `:86` | (4) |
| `Submodule.sub_mem` (`p` explicit) | `Mathlib/Algebra/Module/Submodule/Defs.lean:342` | uniqueness |
| `LinearMap.range` | `Mathlib/Algebra/Module/Submodule/Range.lean:57` | `GRadical` |
| `LinearMap.flip`, `LinearMap.flip_apply` | `Mathlib/LinearAlgebra/BilinearMap.lean:113`, `:122` (`rfl`) | `pairLeft` |
| `LinearMap.mk₂'`, `LinearMap.mk₂'_apply` | `Mathlib/LinearAlgebra/BilinearMap.lean:86`, `:95` | `exB` |
| `LinearMap.map_add`, `LinearMap.map_smul` (protected), `LinearMap.zero_apply` (simp) | `Mathlib/Algebra/Module/LinearMap/Defs.lean:322`, `:336`, `:793` | (1), (2), (3) |
| `LinearMap.add_apply`, `LinearMap.smul_apply` (simp) | `Mathlib/Algebra/Module/LinearMap/Defs.lean:835`, `:751` | span induction |
| `LinearMap.smulRight`, `LinearMap.smulRight_apply` | `Mathlib/Algebra/Module/LinearMap/End.lean:316`, `:325` | `conductorLetter` |
| `Module.End` (abbrev) | `Mathlib/Algebra/Module/LinearMap/End.lean:32` | `conductorLetter` |
| `Matrix.cons_val_zero`, `Matrix.cons_val_one` (simp) | `Mathlib/Data/Fin/VecNotation.lean:126`, `:269` (`vecCons`, `:59`) | `![…]` numerals |
| `Pi.add_apply`, `Pi.smul_apply`, `Pi.zero_apply` | `Mathlib/Algebra/Notation/Pi/Defs.lean:70` (`to_additive` of `mul_apply`), `:136` (`to_additive` of `pow_apply`), `:49` (`to_additive` of `one_apply`) | `exB`, `exv_ne_zero` |
| `Set.EqOn` | `Mathlib/Data/Set/Operations.lean:290` | `conductor_dichotomy_eqOn` |
| `disjoint_iff` | `Mathlib/Order/Disjoint.lean:162` | uniqueness |
| `sub_eq_zero` (`to_additive` of `div_eq_one`) | `Mathlib/Algebra/Group/Basic.lean:742` (alias `:747`) | uniqueness |
| `lt_irrefl` | `Mathlib/Order/Defs/PartialOrder.lean:89` | (3) |
| `one_ne_zero` (simp) | `Mathlib/Algebra/NeZero.lean:32` | `exv_ne_zero` |
| `mul_ne_zero` | `Mathlib/Algebra/GroupWithZero/Basic.lean:84` | landing |
| `smul_eq_mul` | `Mathlib/Algebra/Group/Action/Defs.lean:74` | (2) |
| tactics `abel`, `ring`, `norm_num`, `by_contra`, `by_cases` | `Mathlib/Tactic/Abel.lean:22`; `Mathlib/Tactic/Ring`, `Mathlib/Tactic/NormNum` | proofs |
Core (`add_zero`, `mul_zero`, `smul_zero`, `absurd`, `congrFun`, `Iff.rfl`): Lean 4 core, not in the Mathlib tree.
Corrections for the integrator: (i) the vector lemmas are `Matrix.cons_val_zero/one`, NOT `Vector.*` as W17 §5 wrote;
(ii) `Submodule.dualCoannihilator` lives in `Dual/Defs.lean`, not `Dual/Lemmas.lean`; (iii) `exists_dual_map_eq_bot_of_ne`
(W25 §8) is ABSENT from the pinned source — the separator is `Submodule.exists_dual_map_eq_bot_of_notMem`
(`Mathlib/LinearAlgebra/Dual/Lemmas.lean:319`, needs `Projective R (M ⧸ p)`); not used here; (iv) `LinearMap.ext_iff`
was avoided (its declaration is not greppable in the pinned tree).

## 4. Proof obligations discharged / hypotheses that are NOT needed
* (1) needs only `hHK` and the splitting `β = βH + βK`; `E = H ⊕ K` is not used (only `Disjoint H K`, for uniqueness).
* (2) `x` is arbitrary (the product formula uses type selection on the OUTPUT class `c` only); the task's `A ⊆ H`
  for `x` is W18's condition (P) and is not a hypothesis of the formula.
* (3) `hsign : σ = 1 ∨ σ = -1` is not needed for `B x x ≠ 0`; it only gives `σ ≠ 0` (`sign_ne_zero`).
* (4) `u ≠ 0` is not needed in `radical_dichotomy` (the radical branch covers `u = 0`); `radical_eq_bot_iff` is the
  form that uses it. `R` of the task is `LinearMap.range T`, not named separately.

## 5. What is paid / assumed / open
* PAID here (GLM-PROPOSED, unchecked): the 23 theorems of §1 — abstract linear algebra, no geometry.
* ASSUMED (GLM-INFERENCE, authenticates only): W25 Lemma 5 (Hodge decomposition and vanishing of `∫_X` off
  `H^{n,n}`) supplies `hβ`, `hH`, `hK` for `β ∈ H^{2m}(X,ℚ)`, `βH = β^{m,m}`; W17 §4 supplies `hdef` (Hodge–Riemann
  sign rule `σ_p = (-1)^p`); W25 §5.4 supplies that the owner's letter is `g.smulRight (cl c)` with `g = pairLeft B δ`
  (OWNER `transferPair`, `GSTSWordFusion.lean:557-565`).
* NOT proved (OPEN, geometric): (a) LICENCE — nothing here says `conductorLetter B δ c` is `licensed H p` (W25 (E),
  W18 (O1)); (b) PRIMITIVITY — `P` is a free submodule; which classes `cl b` lie in `P` (the Lefschetz decomposition,
  W17 §3.2 items 1-6, ABSENT in owner Lean) is open; (c) the HODGE–RIEMANN SIGN — `hdef` is a hypothesis; (d) the
  existence of a seeing conductor `δ` with `B x δ ≠ 0` (W18 (P)) and of `c` with `B c βH ≠ 0` (OWNER gives
  `q α.val ≠ 0`, `GSTSWordFusion.lean:650`, i.e. `B α β ≠ 0`, which equals `B α βH` only when `α ∈ H`).
* SCALARS: W25 CM6 — `β_H` is real, not always rational. The lemmas are over a ℚ-vector space; instantiate
  `E := H^{2•}(X,ℝ)` regarded over ℚ (it contains `β` and `β_H`), or re-state over ℝ (every proof is field-agnostic).

## 6. Counter-models / failures
* Indefinite form (item 3): `exB` of signature `(1,1)` has the nonzero isotropic vector `![1,1]` (`exB_self`);
  for no `σ` is `σ • exB` positive definite (`exB_indefinite`). So `hdef` is essential: without it the probe
  "pair against `x`" can kill `x`. (Geometric reading: the non-primitive class `F₁` of W17 §4.)
* Not a counter-model but a sharp edge: the landing needs BOTH `B x δ ≠ 0` and `B c βH ≠ 0`; if `βH = 0` (detector
  with no Hodge component) every conductor letter reads `0` (`conductor_read` gives `B x δ * 0`).
* W20 Model 1 (`E = ℚ²`, licence `span {swap}`) is the radical case `GRadical = range T`: there `DetectorSide L = {0}`
  (OWNER `licensed_zero`), `span ℚ {0} = ⊥`, `⊥.dualCoannihilator = ⊤` (`dualCoannihilator_bot`), so `GRadical T {0} =
  LinearMap.range T` and the dichotomy's first branch never fires (check 8: `G` of size 0).

## 7. Candidate Lean statement for the integrator (GLM-PROPOSED, unchecked)
Repo-typed corollary of OWNER `word_or_native_trap` + W25 (E), to be proven once a cup product `B` and the class of
the output cycle exist at the chart (W17 §3.2 items 1, 7):
```lean
-- with `B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ`, `H := U` as `Submodule ℚ E`, trap data `(α, q, b)` of WF:487-488:
-- if `q = GLMUC36.pairLeft B β`, `β = βH + βK`, `βH ∈ H`, `hHK : ∀ x ∈ H, ∀ y ∈ K, B x y = 0`,
-- and `δ` (codim `m` class) and `c` (codim `p` cycle) satisfy `B (H.cycleClass p b) δ ≠ 0`,
-- `B (H.cycleClass p c) βH ≠ 0` and `licensed H p (GLMUC36.conductorLetter B δ (H.cycleClass p c))`,
-- then `q (GLMUC36.conductorLetter B δ (H.cycleClass p c) (H.cycleClass p b)) ≠ 0`  -- refutes the trap clause
```
via `conductor_read_ne_zero`. What the integrator still has to supply: the licence of the letter (OPEN, (a) above)
and the two nonvanishings (OPEN, (d) above).
