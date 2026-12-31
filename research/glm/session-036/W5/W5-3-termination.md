# W5-3 — Finite termination of the native orbit growth (GLM, Wave 5, worker 3)

Target: `GSTHypothesis data := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)` for `canonicalGenuineFamilyOf inp`
(GSTHodgeProofSpine.lean:15-16). The law (GSTHodgeSingleHypothesisOrbitCore.lean:29-34) is
`∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`, and
`IsKrylovCyclic := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:123-125).

Question: where does the S-construction's orbit growth STOP — a genuine finite termination (dimension
bound reached with a cyclic word) or an infinite deferral (the same packet re-read, the obstruction
subtracted but never killed)?

**Verdict (GLM).** The growth stops finitely, always before the budget is reached. The stop is a rank
statement: `finrank ℚ (past x n) = n + 1`, and the final word is cyclic on `U` iff `n + 1 = finrank ℚ U`.
Below the bound the stop produces a blind read `q` (`Blocked`); subtracting old packets leaves `q`
unchanged, and the only device that could extinguish `q` is the hypothesis `FinalPush`, which is never
discharged. At the ℚ³ witness world the stop is at `n = 1` (rank 2 of 3) and `Blocked` is a genuine
obstruction, not a re-read artifact.

## 1. Exact statements

`past` — GSTSPulseWord.lean:12-13:
```lean
def past (x : ℕ → H) (i : ℕ) : Submodule ℚ H :=
  Submodule.span ℚ {y | ∃ j ≤ i, x j = y}
```
`respects` — GSTSPulseWord.lean:15-16 (there is no singular `respect`; `fresh` is not a named
declaration either — grep over `GSTS*.lean`, `GSTQuantaFlux*.lean`, `GSTPermanentDivision.lean`):
```lean
def respects (x : ℕ → H) (m : ℕ) (A : H →ₗ[ℚ] H) : Prop :=
  ∀ i < m, ∃ q : ℚ, A (x i) - q • x (i+1) ∈ past x i
```
`fresh` is the hypothesis name of `past_bound`/`last_read` and the conjunct at GSTSOriginalWord.lean:72.

`one_word` — GSTSPulseWord.lean:70-74:
```lean
theorem one_word (x : ℕ → H) (m : ℕ) (R : (H →ₗ[ℚ] H) → Prop)
    (empty : R 0)
    (join : ∀ A B, R A → R B → ∀ q : ℚ, R (A + q • B)) :
    (∃ i < m, ∀ A, R A → respects x m A → A (x i) ∈ past x i) ∨
    ∃ A, R A ∧ respects x m A ∧ ∀ i < m, A (x i) ∉ past x i
```
`grow` (the abstract growth lemma; `grow_original` calls it at GSTSOriginalWord.lean:76-77) — GSTSPulseWord.lean:132-137:
```lean
theorem grow (a : H) (R : (H →ₗ[ℚ] H) → Prop) (empty : R 0)
    (join : ∀ A B, R A → R B → ∀ q : ℚ, R (A + q • B)) (budget : ℕ) :
    ∃ (n : ℕ) (x : ℕ → H) (A : H →ₗ[ℚ] H),
      n ≤ budget ∧ x 0 = a ∧ R A ∧ respects x n A ∧
      (∀ i < n, A (x i) ∉ past x i) ∧
      (n = budget ∨ ∀ B, R B → respects x n B → B (x n) ∈ past x n)
```
Each step (GSTSPulseWord.lean:144-186) tests `stop : ∀ B, R B → respects x n B → B (x n) ∈ past x n`
(:145); if it fails it takes a request `B` with `B (x n) ∉ past x n` (:148), mixes `T = A + k • B`
with `k` from `mix_requests`/`keep_request` (:22-54, `∃ b, ∀ k, b ≤ k → v + k • w ∉ P`), sets
`y (n+1) = T (x n)` (:163) and continues with the word `T`.

`grow_original` — GSTSOriginalWord.lean:65-75 (the geometric instantiation; `R := licensed H p`, :19-22):
```lean
    n ≤ budget ∧ x 0 = H.cycleClass p a ∧ C.seedCycle = a ∧
    respects x n (realizedWordPair C.word).cohomologyOperator ∧
    (∀ i < n, x (i+1) ∉ past x i) ∧
    (∀ i ≤ n, x i ∈ Submodule.span ℚ (Set.range (fun j => (C.hodgeOrbit j).1))) ∧
    (∀ i ≤ n, ∃ Z, H.cycleClass p Z = x i) ∧
    (n = budget ∨ ∀ B, licensed H p B → respects x n B → B (x n) ∈ past x n)
```
`past_bound` — GSTQuantaFluxClosure.lean:17-20:
```lean
theorem past_bound {M : Type*} [AddCommGroup M] [Module ℚ M]
    (U : Submodule ℚ M) [FiniteDimensional ℚ U] (x : ℕ → M) (n : ℕ)
    (hin : past x n ≤ U) (fresh : ∀ i < n, x (i+1) ∉ past x i) :
    n ≤ Module.finrank ℚ U
```
`last_read` — GSTQuantaFluxClosure.lean:38-41:
```lean
theorem last_read {M : Type*} [AddCommGroup M] [Module ℚ M]
    (x : ℕ → M) (n : ℕ) (live : x 0 ≠ 0)
    (fresh : ∀ i < n, x (i+1) ∉ past x i) :
    ∃ d : M →ₗ[ℚ] ℚ, (∀ i < n, d (x i) = 0) ∧ d (x n) ≠ 0
```
`late` — GSTQuantaFluxOrbit.lean:22-24: `theorem late (l : Score) (b : ℕ) : ∃ n ≥ b, score n = l`.
`first_or_blind` — GSTQuantaFluxOrbit.lean:171-176:
```lean
theorem first_or_blind (x : ClassicalHodgeFiber V H p) (b : ℕ) :
    (∃ n ≥ b, MatchAt C x n ∧ ∀ j ≥ b, j < n → ¬ MatchAt C x j) ∨
    (∃ q : ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ,
      q x ≠ 0 ∧ (∀ i, q (C.hodgeOrbit i) = 0) ∧
      (∀ n, q (mix C.hodgeOrbit (score n)) = 0) ∧
      ∀ n, ¬ MatchAt C x n)
```

**The budget argument.** `n ≤ budget` is GSTSPulseWord.lean:135 / GSTSOriginalWord.lean:70. The
disjunct `n = budget ∨ ∀ B, R B → respects x n B → B (x n) ∈ past x n` is GSTSPulseWord.lean:137 /
GSTSOriginalWord.lean:75. The owner runs `grow_original H p a ha (Module.finrank ℚ U + 1)`
(GSTQuantaFluxClosure.lean:90), then
```lean
  have bound := past_bound U x n (pastP.trans pin) fresh                      -- :119
  have stopped := stopRun.resolve_left (Nat.ne_of_lt (Nat.lt_succ_of_le bound)) -- :120
```
so with `budget = finrank ℚ U + 1` the run ALWAYS stops through the second disjunct: every licensed
word that respects the order returns `x n` into `past x n`. The first disjunct is unreachable.

## 2. The arithmetic of termination (witness world, exact)

World (GLMSingleWord.lean:155-203): `Wit = Fin 3 → ℚ`, `X w = ![0, w 0, 0]`, `Y w = ![0, 0, w 0]`,
`X² = Y² = XY = YX = 0`; every word is `word c a b = c • 1 + (a • X + b • Y)` (:225) and is licensed;
`cl = id`, so every vector is a native pulse and `U = ℚ³`, `finrank ℚ U = 3`, `budget = 4`.
Seed `a = Pi.single 0 1 = e₀`, `x 0 = e₀ ≠ 0`.

Hand computation.
- Step 0: `past x 0 = span {e₀}`. The stop test fails: `X e₀ = e₁ ∉ span {e₀}`. A request is any
  `B = word c a b` with `(a, b) ≠ (0,0)`; `A = 0`, so `keep_request` yields `k ≥ 1` (the unique bad
  constant is `j = 0`). `T = k • B = word (kc) (ka) (kb)` and `x 1 = kc e₀ + ka e₁ + kb e₂`.
- Step 1: `past x 1 = span {e₀, x 1}`, rank 2. A word `B' = word c' a' b'` respects `x 1` iff
  `a' = q·ka ∧ b' = q·kb` for some `q`, i.e. `(a', b') ∈ ℚ (a, b)`; then
  `B' (x 1) = c' x 1 + a' kc e₁ + b' kc e₂ = (c' + qkc) x 1 − q k²c² e₀ ∈ span {e₀, x 1}`.
  STOPPED at `n = 1`.
- `n = 1 ≤ 4` but `n ≠ budget`; rank `past x 1 = 2 < 3 = finrank ℚ U`: the dimension bound is NOT reached.
  The Krylov span of `T` from `e₀` is `span {e₀, x 1}` (rank 2) — not cyclic, so `word_or_blocked`
  (GSTQuantaFluxClosure.lean:83-137) takes the `Blocked` branch (:93).
- Readings of the stopped state: `α = e₂` (any vector of `U ∖ past x 1`), `q` = its annihilator
  normalized at `α` (`q = (0,0,1)` when `x 1 = k e₁`), `d` = annihilator of `past x 0 = span {e₀}`
  with `d (x 1) = 1` (`d = (0,1,0)`), `z` the native cycle with `cl z = x 1`. `Quiet` words are exactly
  `c • 1` (the only pulse silent to both readings is `e₀`), and `q (A (x 1)) = 0` for all of them.

Model: `/tmp/w53/s_model.py` (`python3 -I`, `fractions.Fraction`, Gaussian elimination; transcribes
`past`, `respects`, the stop test, `keep_request`'s constant `b`, and the step `x (n+1) = (A + k•B)(x n)`).
Results at `budget = 4`:
- 9 runs (3 request choices × 3 mixing constants `b, b+1, b+2`): stop `n = 1` in all, status `stopped`
  (never `budget`), `rank past = 2`, `krylov = past`, `cyclic = false`, quiet words `{−1, 0, 1} • 1`,
  quiet hits `0`, so `Blocked` holds and `FinalPush` fails.
- Budget sweep 0..8: stop `n = 0,1,1,1,1,1,1,1,1` — the stop is fixed by the world, not by the budget.
- `q (α − p) = q α = 1` for both basis packets `p` of `past x 1`.
- Contrast, nilpotent Jordan letter `J : e₀ ↦ e₁ ↦ e₂ ↦ 0`: 2 fresh pulses, stop `n = 2`, rank 3,
  `cyclic = true`; budget sweep 0..8: `0,1,2,2,2,2,2,2,2`. Same disjunct, rank at the bound.

**Decision.** `Blocked` at the witness world is a genuine obstruction:
`GLMSingleWord.witness_not_cyclic` (:246) — no word has a cyclic orbit;
`GLMSingleWord.pow_mem_of_sub_sq` (:119) — every Krylov span has rank ≤ 2;
`GLMSingleWord.witness_no_push` (:296-307) — `proj₀ (word c a b x) = 0` for every word, so no licensed
word moves the pivot into sight of `q`. The "re-read" (every quiet word sends `x 1` back into
`span {e₀, x 1}`, `d` reads `x 1`, `q` is blind to it) is the content of the obstruction, not an artifact.
There is no infinite deferral in `grow` (`n ≤ budget` by construction). The orbit tape does re-read
packets forever (`all_addresses`, GSTQuantaFluxOrbit.lean:144-146), but `match_mem` (:162-167) turns
any match into membership in the orbit span, so `first_or_blind` converts "never matched" into a blind
read; nothing is deferred without being detected, and nothing is extinguished either.

## 3. Extinction: every subtraction site

`licensed` (GSTSOriginalWord.lean:19-22) is a property of the operator alone (a realized word whose
cohomology operator is `A`, preserving `rationalHodgeSubspace`). No subtraction site below changes it,
so none changes the set of licensed words that can hit (`q (A (cl z)) ≠ 0`). `GLMSingleWord.blind_subtraction`:
```lean
theorem blind_subtraction (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F) (α : F) (Z : C)
    (hblind : ∀ W : C, q (cl W) = 0) : q (α - cl Z) = q α := by
  rw [map_sub, hblind, sub_zero]
```
(GLMSingleWord.lean:410-412; no other file uses it.) Caveat: its hypothesis is blindness on the WHOLE
native image. The `q` of `word_or_blocked` (GSTQuantaFluxClosure.lean:118) is blind only on `P`, the
Krylov span, so the lemma covers orbit packets `p = x i` but not arbitrary native packets; a `q` blind on
all native classes cannot be the `q` of a `Blocked` state. For orbit packets the invariance is the
fourth conjunct of `GLMW5_3.stopped_state` (section 5).

| site | what is removed | effect on licensed hits | claim otherwise? |
|---|---|---|---|
| GSTSPulseWord.lean:16 `respects` | `q • x (i+1)` from `A (x i)`; remainder must be old | none: order filter on the words quantified in the stop | no |
| GSTSPulseWord.lean:34,36 `keep_request` | `(v + j•w)` from `(v + k•w)` to get `w ∈ P` | none: membership algebra | no |
| GSTSPulseWord.lean:127 `advance` | `A (x i) − q • x (i+1)` from `A (x i)` (`sub_sub_cancel`) | none: puts pulses into the Krylov span | no |
| GSTSOriginalWord.lean:84 | `sub_add_cancel`: `respects` + `x (i+1) ∈ past` ⇒ `A (x i) ∈ past`, against liveness | none: derives freshness | no |
| GSTPermanentDivision.lean:32,37,44 | `defect := id − C ∘ L`, `pulse d = single d 1 − L (C (single d 1))`, `extend` | none: "Its read therefore vanishes on T" (:16-17) — silences pinned reads | no |
| GSTSPhysicalRepair.lean:39,44,62,63 | `R := id − U ∘ B`, `debit := U − V ∘ F ∘ U`, `repair := id − debit ∘ B` | none: `boundary_read` (:104) `F (debit (B a)) = F a − F (V (F a))` is a packet identity | no ("Feed the class removed … back", :60-61) |
| GSTSReverseFold.lean:38,185 | `r := (q i (C v))⁻¹ • (q i) ∘ defect`, `R := id − U ∘ B` | none: replay / boundary clearing | no |
| GSTSRootReturn.lean:46-47 | `prefer L U := L + U ∘ (id − B ∘ L)` | none: "U pays only the part of the boundary left after the silent run" | no |
| GSTSLocalRepair.lean:42,61-82 | `P := id − G ∘ L ∘ B`; `through i − avoid i`, `a − d` | none: differences are `F`-silent, `B`-visible boundary payments | no |
| GSTQuantaFluxClosure.lean:194 `transfer_hit` | `d (cl z) • w − d (cl w) • z` | none: needs `hit : q (A (cl w)) ≠ 0` as HYPOTHESIS; moves a hit to `z` | no ("Subtract the pivot … so that the remainder is silent to both readings", :183-185) |
| GSTQuantaFluxResidualOrder.lean:46 | `FG seed − GF seed` | none: `live : ell (… − …) ≠ 0` is a HYPOTHESIS | no ("A supplied nonzero residual read is essential; it is not constructed", :9) |
| GLMSingleWord.lean:410 | `cl Z` from `α` | none: `q (α − cl Z) = q α` | states exactly this |

No `List.erase`, `.diff`, `.filter`, `.drop`, `.tail` occurs in `GSTS*.lean`, `GSTQuantaFlux*.lean`,
`GSTPermanentDivision.lean` (grep). Every site is of one of three kinds: it silences (makes a remainder
quiet / makes reads vanish on the pinned set), it is reversible at packet level (replay, debit), or it
propagates a SUPPLIED nonzero read of a difference to one of its terms. No file claims that removing an
old packet produces a fresh pulse or a hit.

## 4. "Extinction" in the program

`git grep -n -i "extinction\|extinct" -- research '*.lean'`: 338 lines in research, 118 in Lean.
Definitions of the word:
- Defect extinction — GSTClassicalHodgeGeneralSpaceDefectExtinction.lean:27-30, :94-98:
  `GeneralSpaceHodgeDefect G x := HodgeLocus G x ∧ ¬ NativeLocus G x`;
  `defectExtinction_iff_exactHodge : (∀ y, ¬ GeneralSpaceHodgeDefect G y) ↔ EveryHodgeClassIsRationalAlgebraic H`.
- Ghost extinction — GSTClassicalHodgeLocalSeedBareLefschetzExtinction.lean:104-110:
  `minimalGhost_false_of_localSeed_bareLefschetz (G) (M : MinimalPrimitiveGhost G) (S : MinimalGhostLocalSeed G M)
  (hL : HasNativePointLifts (p := M.weight) (cl := H.cycleClass M.weight) (ambientTwoStepLefschetz S.sourceIndex M.sheet)) : False`.
- Separator extinction — GSTClassicalHodgeGSTDefectExtinction.lean:85-90:
  `isEmpty_basisSeparator_of_sourceProgram (G) (S) (j) (R : GSTSourceTargetProgram G S j) : IsEmpty (BasisAtomicSeparator V H p j)`.
- Dual extinction — GSTClassicalHodgeDualArsenalExtinction.lean:70-77: `hodgeFunctional_vanishes_of_orbit`.

Owner/research passages:
- research/derivations/GST_hodge_spectral_rational_cycle_reduction_2026-10-22.tex:313-315: "A genuine
  reversible compatible GST recoordination produces an ISOMORPHISM of defects, not their extinction."
  :317-324: "Sufficient and correctly typed causal extinction law … If such a realized fold has INJECTIVE
  defect map T̄ and the target defect vanishes for a GEOMETRICALLY INDEPENDENT reason, then D_{X,p}=0 …
  The spectral condition ker G_Y=H^{q,q}(Y) does NOT establish target defect vanishing".
- research/proof-assembly/gst-auto-runs/2026-12-31-1123-ist.md:57: "So density, high degree, positive
  clearance and finite fixed chain lists do not force extinction. … dense pure cut union automorphism
  graphs all class h₁+h₂ kills q(h₁)=1,q(h₂)=−1 though q(h₁−h₂)=2; it omits maximal algebraic bank.
  A proof must use more than dense support/high degree."
- research/records/2026-11-09-audit51-seed-orbit-break-hunt.md:27-28: "the headline claim 'the break
  branch hunted to extinction at the committed census' must not be stated as a certified hunt."
- research/maps/lean_map_batch_6.md:222: "the extinction theorem is genuinely proved — from its premises";
  :286: "constructing/killing the minimal ghost is the open problem handled elsewhere".

So "extinction" means: no nonzero detector vanishes on all algebraic (native/atomic) classes while
seeing a Hodge class — equivalently the defect quotient vanishes. In the S-construction the detector is
the blind read of the stopped state, and the Lean proposition expressing its extinction is the target
itself: `∃ C, C.IsKrylovCyclic` at every weight (then no `α ∉ P` exists, GSTQuantaFluxClosure.lean:108-117),
or, locally, `¬ Blocked H p` / the negation of the `first_or_blind` blind disjunct. Is it proved?
`close_family` (GSTQuantaFluxClosure.lean:168-171) proves `GSTHypothesis data` from three hypotheses:
```lean
theorem close_family (data : HodgeDataFamily)
    (fin : ∀ V p, FiniteDimensional ℚ (ClassicalHodgeFiber V (data V) p))
    (start : ∀ V p, Start (data V) p)
    (push : ∀ V p, FinalPush (data V) p) : GSTHypothesis data
```
`FinalPush` (:141-145, `∃ A, licensed H p A ∧ Quiet H p q d A ∧ q (A (H.cycleClass p z)) ≠ 0`) is a `def`
used only inside this file, never discharged; `close_family` has no caller; `witness_no_push` shows it
fails at the witness world. Every extinction theorem above is proved from premises (a local seed with
native point lifts, a source program, an orbit in the atomic span); none is proved for the canonical family.

## 5. GLM-PROPOSED Lean — `glm/lean/GLMW5-3.lean` (299 lines, UNCHECKED, Mathlib only, no sorry)

Abstract transcription (`past`, `Fresh`, `Respects`, `Live`, `Stopped`). Main statements:
```lean
theorem finrank_past_eq (x : ℕ → F) (h0 : x 0 ≠ 0) {n : ℕ} (hf : Fresh x n)
    {U : Submodule ℚ F} [FiniteDimensional ℚ U] (hU : past x n ≤ U) :
    Module.finrank ℚ (past x n) = n + 1
theorem budget_never_reached (x : ℕ → F) (n : ℕ) (h0 : x 0 ≠ 0) (hf : Fresh x n)
    {U : Submodule ℚ F} [FiniteDimensional ℚ U] (hU : past x n ≤ U) :
    n ≠ Module.finrank ℚ U + 1
theorem krylov_eq_past (x : ℕ → F) (n : ℕ) (T : F →ₗ[ℚ] F)
    (r : Respects x n T) (l : Live x n T) (stop : T (x n) ∈ past x n) :
    Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] (x 0))) = past x n
theorem cyclic_iff_finrank … (hU : past x n ≤ U) :
    Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] (x 0))) = U ↔ Module.finrank ℚ U = n + 1
theorem stopped_state … (stop : Stopped x n) … {α : F} (hαU : α ∈ U) (hα : α ∉ past x n) :
    ∃ q : F →ₗ[ℚ] ℚ,
      (∀ j, q (T^[j] (x 0)) = 0) ∧ (∀ B : F →ₗ[ℚ] F, Respects x n B → q (B (x n)) = 0) ∧
      q α ≠ 0 ∧ (∀ p ∈ past x n, q (α - p) = q α) ∧ n + 1 < Module.finrank ℚ U
theorem orbit_fresh_le_finrank (T : F →ₗ[ℚ] F) (z : F) (hz : z ≠ 0) (n : ℕ)
    (hf : Fresh (fun j : ℕ => T^[j] z) n) [FiniteDimensional ℚ (Submodule.span ℚ (Set.range …))] :
    n + 1 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : ℕ => T^[j] z)))
```
plus `past_mono`, `past_zero`, `past_lt_past`, `past_succ`, `reserve_scale`, `stopped_of_eq_top`.
Read: in a finite-dimensional `U`, a word respecting a fresh order stops being fresh after at most
`finrank ℚ U − 1` steps; at the stop every respecting word lands in the span, and the word is cyclic
exactly at the rank bound. Termination is a rank statement; the blind read `q` of the sub-bound stop is
unchanged by subtracting old packets and is not extinguished by anything in the file.

## Gaps (exact)

1. `GLMW5-3.lean` was not compiled (no toolchain run); every Mathlib name was checked against the pinned
   source text only (`Submodule.exists_le_ker_of_notMem`, `finrank_span_singleton`, `Submodule.eq_of_le_of_finrank_eq`,
   `Submodule.finrank_lt_finrank_of_lt`, `Submodule.finrank_add_le_finrank_add_finrank`, `FiniteDimensional.span_singleton`).
2. `FinalPush H p` (GSTQuantaFluxClosure.lean:141-145) is the open hypothesis; nothing in the repo proves it,
   and `witness_no_push` shows it is not a consequence of the Hodge statement.
3. `Stopped`/`Respects` in GLMW5-3 quantify over ALL linear maps; the owner's `licensed`/`Quiet` filters are
   geometric and are not reproduced in the abstract file.
