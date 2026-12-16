# Strike 139 — G2: THE PATH-JOINEDNESS DISCHARGE + THE MATHLIB-VINTAGE LAWS

**Date**: 2026-12-03 (the locked-in final round, session 5 — post-sandbox-wipe-2)
**Branch tips**: `44c39f2` (state recovery: ML3-2 repair 4 GREEN, run 47219957-ish) → `565e6b7` (strike 139: the G2 file) → `1324570` (repair 1: the Mathlib-vintage laws)

## THE STATE RECOVERY (sandbox wipe #2)

The sandbox was WIPED again mid-session (only `/home/z/my-project` survived).
Recovered by re-clone (`git clone --branch research/gpt6-gst-hypothesis-part1-chow-square-20261110`).
Everything kernel-stamped was on GitHub; the only loss was the local G2 draft
(re-written in full from the complete in-head design).

## ML3-2 GREEN (banked receipt, tip `44c39f2`)

`GSTQuadricMiddlePairPart2.lean` — `quadricMiddlePair_of_middleHomology` +
`quadricMiddlePair_gate` — GREEN at run for `44c39f2` (completed success
2026-12-03T21:32Z).  The α β hαβ gates of the final assembly are DOWN (from
the `QuadricMiddleHomology m` named gate).  THE EQ-TRANS LAW (repair 4): the
single-image relation composes by `Eq.trans` (defeq-tolerant — the reverse
`rw` fails on identical displays with distinct `map_smul`-instance paths).

## STRIKE 139 — `GSTQuadricPathJoined.lean` (G2 DISCHARGED, in CI battle)

**`quadricSpacePathJoined (m : ℕ) [NeZero m] : ∀ x y : QuadricSpace m, Path x y`**
— the G2 gate `QuadricSpacePathJoined m` of the final assembly, discharged:

* **THE POLARIZED IDENTITY** `quadPolarized`: for `u` head-supported, `w`
  tail-supported: `aeval (t • u + w) (quadricForm m) = t * quadPair m u w`.
  Pure heads and pure tails ALWAYS isotropic (`quadIsTail`); a mixed vector's
  isotropy IS the pairing (`quadPairing_of_isotropic`).
* **THE TAIL-ORTHOGONAL VECTOR** `quadTailOrthogonal` (UNCONDITIONAL in `u`):
  `eLast` when the zeroth head coordinate vanishes; the two-term cancellation
  vector `quadOrthVec` (`u(h₁)` at lastC, `-u(h₀)` at bridgeC) otherwise.
* **THE HUB** `[eLast]` (the last indicator).  `coneToHub` (every cone point
  reaches the hub): pure head → the orthogonal chain `[u] → [u+v] → [v]`;
  mixed → the isotropy segment `[u+w] → [w]`; pure tail → direct.  `tailLand`
  (zero-coordinate case A + full-support bridge case B).  `quadricSpacePathJoined`
  glues `[x] → hub → [y]`.

## THE MATHLIB-VINTAGE LAWS (the round's discovery — GOLD for every future file)

The pinned Mathlib (`51e6992`, Lean `v4.33.0-rc2`, the 2025 module-system era):

1. **THE UNIT-INTERVAL-LOWERCASE LAW**: the unit interval is
   `unitInterval : Set ℝ := Set.Icc 0 1` (LOWERCASE) and `I` is the SCOPED
   notation `scoped[unitInterval] notation "I" => unitInterval`.  The correct
   open: **`open unitInterval`**.  `open scoped UnitInterval` (uppercase) is
   UNKNOWN NAMESPACE; `I` without the open is auto-implicit PHANTOM.
2. **THE PATH-FIELDS LAW**: `structure Path (x y : X) extends C(I, X) where
   source' : toFun 0 = x; target' : toFun 1 = y` — the where-construction
   fields are **`toFun`, `continuous_toFun`, `source'`, `target'`** (NOT
   toContinuousMap/source/target — `p.source`/`p.target` are accessor
   THEOREMS, not fields).
3. **THE SUBTYPE-CONTINUITY LAW**: `Continuous.subtype_mk (h : Continuous f)
   (hp : ∀ a, p (f a)) : Continuous fun a => (⟨f a, hp a⟩ : Subtype p)` —
   `continuous_subtype_mk` DOES NOT EXIST in this vintage.
4. **THE SUM-SIGNATURES LAW**: `Finset.sum_eq_single (a)` takes the membership
   IMPLICITLY (second explicit arg is the ∀-hyp); `Finset.sum_eq_add_of_mem`'s
   rest-binder is a CONJUNCTION: `∀ b ∈ s, b ≠ a₁ ∧ b ≠ a₂ → f b = 0`.
5. **THE PATH-DATA LAW**: Path-valued constructions are `noncomputable def`
   (Path is DATA); `obtain ⟨a, rfl⟩` from `Quotient.exists_rep` requires the
   data-elimination (fails inside Prop-valued theorems with
   "Exists.casesOn can only eliminate into Prop").
6. **THE COE-ENDING LAWS**: `rw [← hsum, hz, hw0]`-chains end with a
   residual `0 + 0 = 0` — append `add_zero`; function-sum applications need
   `Pi.add_apply` BEFORE rewriting through the summands.
7. **THE HREAD-DIRECTION LAW**: `zero_ne_one hread` needs `hread.symm` when
   hread reads `1 = 0`; `hk hread.symm` when the contradiction read is
   reversed.  Check the direction on EVERY zero_ne_one/contradiction feed.
8. `continuous_quot_mk` WORKS for the coinduced cone-quotient topology
   (verified: the first| branch hit on push 1).
9. `Complex.ofReal_eq_zero.mp` + `exact_mod_cast` — the first|-banked pair for
   the ofReal-zero reads; `Complex.continuous_ofReal.comp` + `fun_prop` —
   the first|-banked pair for the ofReal-continuity.
10. `Fin.ext ?_` + explicit val-rw (`quadPartner_val`, `lastC_val`,
    `hco := rfl`, `Nat.sub_zero`, `omega`) BEATS `simp [lemma-names]` for the
    Fin-val-equalities (simp left double-coes unreduced on push 1).

## THE FARM (the locked-in round's parallel front)

* **FRONT-W agent (SUCCEEDED)**: Route C draft `GSTQuadricRulingWordRouteC.lean`
  (837 lines, DRAFT-NOT-COMPILED) + `research/records/FRONT-W-route-report.md`.
  The middle cycle class redesigned through ONE functional (`φ Z • α + φ (σ_* Z) • β`)
  so hconj becomes an identity; the word is the spine-free one-letter
  `[(1, σ-graph letter with quadricSwapOperator)]`.  ONE named DRAFT-GAP:
  `QuadricRulingPointSwap` (the involution exchanges the two ruling generic
  points — the ideal-exchange battle, the finite-line twin mapped).
* **FRONT-G0 / FRONT-G5Z agents (3 attempts each — ALL context-deadline
  failures)**: the sub-agent pool is degraded this round; the fronts return
  to the orchestrator.

---

# STRIKE 139 FINAL — **G2 IS GREEN** (run for `da19bb8`, 2026-12-04, lane GREEN)

**`GSTQuadricPathJoined.quadricSpacePathJoined (m : ℕ) [NeZero m] :
∀ x y : QuadricSpace m, Path x y`** — KERNEL-STAMPED:
`'GSTQuadricPathJoined.quadricSpacePathJoined' depends on axioms:
[propext, Classical.choice, Quot.sound]` (the standard three; zero errors,
zero sorryAx; the m=3 receipt `quadricSpacePathJoined 3` displays clean).
Same stamp for the polarized identity, quadIsTail, quadPairing_of_isotropic,
quadELast_pair, quadOrthVec_pair, quadTailOrthogonal, tailLand_zero,
tailLand, coneToHub.

The G2 gate (`QuadricSpacePathJoined m`, definitionally this statement) of
`quadric_world_hodge_closure_of_gates` is DISCHARGED at every `m ≥ 1`.

## THE REPAIR-WAR LAWS (the 5-push CI battle, 54 → 14 → 12 → 5 → 3 → 0 errors)

11. **THE CHOOSE-DATA LAW**: `obtain` on an `∃`-term at a Type-valued goal is
    FORBIDDEN (`Exists.casesOn` eliminates into Prop only), and `Exists.elim`'s
    motive cannot be inferred from a `?_` in data position — THE `choose`
    TACTIC (Classical) is the legal data extractor (works at Type goals).
12. **`Quotient.inductionOn` is Prop-only in core** — quotient reps at data
    goals: `choose a ha using Quotient.exists_rep x` + `rw [← ha]`.
13. **THE RCASES-SHADOWING LAW** (the round's sneakiest): nested `rcases ...
    with ht | ht` reuses `ht` — the inner binding SHADOWS the outer; the
    symptom was a mysterious expected-`↑1` in a `↑0`-site.
14. **omega cannot digest ℝ-valued hypotheses** — the final unit-interval
    contradictions are DIRECT applications (`exact ht0 hcoe`,
    `exact ht1 (sub_eq_zero.mp hcoe).symm`).
15. **THE POLARIZED w-INSTANTIATION LAW**: the scaled second factor needs its
    own tail-support `have` + the named `(w := Complex.ofReal (t : ℝ) • v)`
    instantiation of the polarized identity.
16. The reversed-read audit: every `rw [hzero'] at hread` reverses hread —
    close with `.symm`.
