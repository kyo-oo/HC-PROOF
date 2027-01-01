# W3 — Complementary probe on primitive native inputs (D-fold / S-field letter shape, nondegeneracy audit)

## Assignment
W3 (session 038): (1) how the owner's D-fold / S-field words act on point classes — is `W (cl x) = r (cl x) • cl c` a real shape?
(2) construct a complementary read `r` with `r (cl B) ≠ 0` whose tensor `r ⊗ cl c` is realized, on primitive bank inputs; audit every
nondegeneracy assumption; (3) state the exact surviving input.

## Answer in one sentence (Label)
**REDUCED** (to a named letter-supply input) and **OBSTRUCTED** for Astra's `B`: the shape exists (`x ↦ r x • cl c` is the owner's
D-fold letter and `transferPair`), and a realized `r ⊗ cl c` seeing a nonzero `B` exists for every `B` as soon as the four "matrix
units" `single_i ⊗ single_j` of the bank classes are licensed — but for Astra's own `B = Σ_i F(single_i (cl c)) z_i` the identity
`r (cl B) = F (readout (r ⊗ cl c))` holds for EVERY linear `r`, so Astra's silence makes the requested probe logically impossible there.

## Exact statements relied on (file:line, quoted)
- `GSTQuadricRulingLetterSupply.lean:139-140` — D-fold letter: `noncomputable def quadricFoldOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X := LinearMap.smulRight f β`; `:144` `quadricFoldOperatorOf α β f g v = f v • β` (rfl). Data entering: one scalar functional `f`, one fixed output vector `β`, nothing else. (`:215` the twin `LinearMap.smulRight f α`.)
- `GSTLineOneFoldSupplyFinal.lean:250` — `(b.coord i).smulRight (b i)`: the line D-fold is the diagonal unit `x ↦ coord_i (x) • b i`.
- `GSTSWordFusion.lean:48` — `def letter (i : ℕ) : Module.End ℚ H := (f i).smulRight (v i)`; the S-field fusion alphabet is rank-one letters.
- `GSTSWordFusion.lean:557-564` — `transferPair H p g c` has `cohomologyOperator := g.smulRight (H.cycleClass p c)` and `cycleOperator := (g.comp (H.cycleClass p)).smulRight c` with `cycleClass_natural` — exactly `x ↦ r (cl x) • cl c`, with naturality on cycles.
- `GSTSOriginalWord.lean:19-21` — `licensed H p A := (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧ ∀ y ∈ U, A y ∈ U`.
- `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76` — a letter is a `FiniteClosedCorrespondence` + a `T` with `realizes_on_points : geometry.RealizesAmbientOnPoints T`; `:168-183` `graphRealized G f` from a morphism via `pushforward_naturality`.
- `GSTClassicalHodgeFiniteClosedCorrespondence.lean:77-78` — `leftFiber_finite : ∀ x, {z | (intoProduct ≫ fst V) z = x}.Finite` (correspondences are finite-to-one on the left; products `F × F'` are NOT letters).
- `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237` — `RealizesAmbientOnPoints K T : ∀ x, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`.
- `GSTSWordFusion.lean:572-580` `point_adjust`: agreement of `W` with `D` on all points ⇒ `∃ W', (realizedWordPair W').cohomologyOperator = D`. `:612` range(cl) = atomic span. So "realized on actual points" = "licensed exactly".
- `GSTSWordFusion.lean:480-488` `word_or_native_trap`: either Krylov-cyclic, or `∃ α q b, q α ≠ 0 ∧ … ∀ g y, licensed H p (g.smulRight y) → q (g.smulRight y (cl b)) = 0`.
- `GSTSUniversalRead.lean:28-31` (`Bank.physical`, `determines`), `:55-62` (`readout`, `responses`), `:90-97` (`uniform`: `F (readout D) = 1`, `F (readout W) = 0` ∀ W), `:113-123` (`Blocked`).
- `GSTSNativeFlux.lean:113-116` `ReducedPair`: `z = 0 ∨ ∃ x, z = pt x ∨ ∃ y ≠ x, z = pt x + pt y`; `GSTNativeActualPulseRange.lean:24` `pulseSet`.
- `GLMProposed/GLMS37W35.lean:96` `shiftWord : Module.End ℚ F := 1 + shift α e` (sum of `k` letters `(e i).smulRight (α (i+1))`).
- Notation: `single_i (cl c)` is read as the response vector `fun j => if j = i then cl c else 0` (= `readout (single_i ⊗ cl c)` where `single_i` is dual to `cl z i`); Astra's `B` file is not in this snapshot (interpretation flagged).

## Result

### 1. How the owner's words act (PROVED-PAPER, from the quotes)
The owner's D-fold and S-field letters are **single rank-one letters** `v ↦ f v • β` (`quadricFoldOperatorOf`, `letter`, `(b.coord i).smulRight (b i)`).
So `W (cl x) = r (cl x) • cl c` IS the owner's shape, with `r` = the letter's scalar functional and `cl c` = the letter's output vector, provided the output
vector is the class of an ACTUAL cycle (`β = H.cycleClass p c`) — the `transferPair` packaging. A word is a ℚ-combination of such letters
(`realizedWordPair` is additive + scaling); `shiftWord` is the sum of `k` letters `(e i) ⊗ α (i+1)`, i.e. `x ↦ Σ_i e_i (x) • α_{i+1}` — not itself of the
shape `r ⊗ cl c`, but each summand is. Data entering a realized letter: a functional `f`, an output class, and the geometry license
(`FiniteClosedCorrespondence` + `RealizesAmbientOnPoints`). Whether `r ⊗ cl c` is realized on the original `X` is exactly `licensed H p (r.smulRight (cl c))`.

### 2. The silence identity (PROVED-PAPER; algebra in `GLMS38W3.silence_identity`)
Let `w i := cl (z i)`, `s i := single_i (cl c)`, `β i := F (s i)`, `cl B = Σ i, β i • w i`. For EVERY linear `r` on `E`:
`F (readout (r ⊗ cl c)) = F (fun i => r (w i) • cl c) = F (Σ i, r (w i) • s i) = Σ i, r (w i) • F (s i) = r (cl B)`.
No independence of the classes `cl z i` is used. Consequences:
- (OBSTRUCTED, witness = Astra's `Blocked`) If `r ⊗ cl c` is realized on points then `readout (r ⊗ cl c) ∈ responses`, so `F` is silent on it and
  `r (cl B) = 0`. Hence for Astra's `(B, c)` there is **no** complementary read; the brief's deliverable, read as "for all actual `B c`", fails there.
- `r (cl B) ≠ 0` is never the problem (`cl B ≠ 0` gives such `r` by a separating functional); the problem is exclusively the license of `r ⊗ cl c`.

### 3. The positive probe on primitive inputs (REDUCED to input **LI** below)
Fix `c` with `cl c ≠ 0`, `cl c ∈ U`, and a `Bank z`.
**Nondegeneracy (ND1)** the classes `w 1..w n` are ℚ-independent, so dual functionals `single_i` exist (extend by 0 off the span).
**Letter supply (LI)** for every `i`, `single_i ⊗ cl c` is licensed (`∃ W_i, (realizedWordPair W_i).cohomologyOperator = (single_i).smulRight (cl c)`).
Claim: under (ND1)+(LI), for EVERY linear `r` the word `W_r := Σ i, r (w i) • W_i` satisfies `W_r (cl x) = r (cl x) • cl c` for every actual point `x`.
Proof: `Bank.determines` with `P := span {w i}` gives `range cl ≤ P`; `r − Σ i, r (w i) single_i` vanishes on `P`, hence on all `cl x`; additivity of
`realizedWordPair`. Then for any `B` with `cl B ≠ 0` pick `r` with `r (cl B) ≠ 0` (dual to `cl B`): the deliverable holds for `(B, c)`.
Combined with §2: (ND1)+(LI) for the output `c` forces Astra's `cl B = 0`, so **(ND1)+(LI) and `Blocked` are mutually exclusive** — the deliverable
(for all `B`, fixed `c`) is equivalent to the non-vacuousness of the letter supply at `c`, which is the open content of `chart`'s third branch.
Weak form always true (PROVED-PAPER, `GLMS38W3.sees_bank`): if SOME licensed `r ⊗ cl c` has `r (cl y) ≠ 0` for an actual `y`, then
`∃ i, r (cl (z i) ≠ 0` — the seen cycle can be taken to be a primitive bank pulse (`pulseSet ∧ ReducedPair`: 0, one prime cycle, or two distinct prime cycles).
Generic supply (PROVED-PAPER, `GLMS38W3.matrix_units_rank_one`): if `S ≤ End E` is a submodule containing all matrix units of a basis, then every
`r.smulRight y ∈ S`; taking `S :=` span of licensed words (closed under `+`, ℚ-scaling by `licensed_join`), "all `single_i ⊗ single_j` licensed" ⇒ (LI) for every `c`.

### 4. Nondegeneracy audit
| assumption | implied by `Bank.determines`? | by primitivity (`ReducedPair`)? | verdict |
|---|---|---|---|
| (ND1) `cl z i` independent | NO: `determines` only gives `range cl ≤ span {w i}`; a bank may repeat classes (`build` likely yields independent classes via strict growth of `past`, unverified) | NO: two distinct prime cycles can share a class (two fibres of one ruling), and at `p = dim X` all single points have the same class | must be SUPPLIED (or taken from `build`) |
| `cl B ≠ 0` | — | — | Astra's theorem, not redone |
| (LI) `single_i ⊗ cl c` licensed | NO | NO | must be SUPPLIED — the exact missing input |
| "F does not kill a component" `β ≠ 0` | implied by `cl B ≠ 0` (else `cl B = 0`) | — | automatic |

### 5. Concrete example: `X = P¹×P¹`, `p = 1` (PROVED-PAPER on the cycle side; owner-API match OPEN)
Codimension-1 points are prime divisors; `E = H² = ℚ h ⊕ ℚ v`, `h = [{t}×P¹]`, `v = [P¹×{s}]`, `U = E` (all `(1,1)`), atomic span = `E`.
- Literal bank `{pt₁}×P¹, {pt₂}×P¹`: `cl z 1 = cl z 2 = h` — (ND1) FAILS, and `determines` FAILS (`P = ℚh`). Not a bank.
- Corrected bank `z 1 = {pt₁}×P¹` (class `h`), `z 2 = P¹×{s}` (class `v`): (ND1) holds, `determines` holds, `single_1 = h*`, `single_2 = v*`.
- Rank-one letters from graphs (finite left fibres; action = pushforward of prime divisors, contracted ⇒ 0):
  `(x,y) ↦ (x,c)`: `D ↦ (h·cl D) • v` = `h* ⊗ v`; `(x,y) ↦ (c,y)`: `v* ⊗ h`; diagonal `δ(x,y)=(x,x)`: `h* ⊗ (h+v)`; `(y,y)`: `v* ⊗ (h+v)`.
  Differences (weights ±1 allowed) give `h* ⊗ h` and `v* ⊗ v`. So all four matrix units `h*⊗h, h*⊗v, v*⊗h, v*⊗v` are realized words, hence (LI)
  holds for EVERY `c` and every rank-one operator on `E` is licensed (`matrix_units_rank_one`).
- Arithmetic with `c := H − V` (`cl c = h − v`): `s 1 = (h−v, 0)`, `s 2 = (0, h−v)`. Taking `r = h*` (licensed: `h* ⊗ (h−v) = E_hh − E_vh`) gives
  `0 = F (readout) = F (s 1)`; `r = v*` gives `F (s 2) = 0`. So `cl B = F(s 1) h + F(s 2) v = 0`, contradicting Astra's `cl B ≠ 0`:
  **`Blocked` is vacuous on `P¹×P¹` at `p = 1`**, and the deliverable holds for every `B`: with `cl B = β₁ h + β₂ v ≠ 0` take
  `r = β₁ h* + β₂ v*` (`r (cl B) = β₁² + β₂² ≠ 0`), `W = r ⊗ cl c` (≤ 4 matrix-unit words).
- Caveats: (a) `nativePointImage` must implement "contracted ⇒ 0, generic degree as multiplicity" — unverified in the owner's API;
  (b) the four graphs must be `FiniteClosedCorrespondence V` for the owner's `V.X = P¹×P¹` (`GSTQuadricWorld`); (c) products `F×F'` are NOT letters (left fibres infinite).

## Lean file (if any)
`GLMProposed/GLMS38W3.lean` — LEAN-UNCHECKED, Mathlib only, 3 theorems with `#print axioms`: `sees_bank` (weak probe), `silence_identity` (§2),
`matrix_units_rank_one` (§3 generic supply). Compile-risk points: `Finset.sum_eq_single_of_mem` argument order; `Pi.smul_apply` inside `simp only`;
`map_smul`/`smul_eq_mul` form for a `LinearMap` into `ℚ`; `Finset.sum_smul` direction in `matrix_units_rank_one`; `Basis.coord_apply` name.

## What remains (exact statement, every quantifier)
- Missing input (LI): `∀ V H p, ∀ (z : Fin n → codimensionCycles V.X p) (Bank H p z), ∀ c : codimensionCycles V.X p, H.cycleClass p c ≠ 0 → H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p) → LinearIndependent ℚ (fun i => H.cycleClass p (z i)) → ∀ i, ∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = (single i).smulRight (H.cycleClass p c)` — open on the original `X`; by §2 it is FALSE whenever Astra's `Blocked` branch is inhabited.
- Open: is the third alternative of `GSTSUniversalRead.chart` ever inhabited? (No on `P¹×P¹`, `p = 1`, modulo the caveats.)
- Unverified: `build`'s bank has independent classes; `nativePointImage` convention on contracted prime divisors.
