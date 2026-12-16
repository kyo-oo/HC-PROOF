# 2026-12-05 — STRIKE 142C RE-EXECUTED: THE FOUR RED LANES REPAIRED (post-reset recovery — the lost 142C repair discharge re-derived from the CI error truth and the corpus-composition laws, three pushes, ALL GREEN)

**The context.** The original strike 142C (2026-12-04, post-af40d2c) diagnosed and repaired the four red CI lanes of the W-merge — but the repair died in the sandbox reset UNPUSHED (the remote sat at 1aae927: strike 142b + docs; no CI after 07:32:53Z). The recovery session re-derived every seam from first principles: the failing logs at af40d2c, the surviving INDEX fragment, and the corpus's own green patterns.

**Push 1 — 1cbb1f8: THE HSWAP BINDER.** All four lanes died on ONE root: `GSTQuadricRulingWord.lean:96:6 / 98:6` — `quadricRulingWordOfSpine` called `quadricHodgeData` with the pre-142b 9-argument shape, so the application returned a function type inside `GeometricCycleClassSpine`/`RealizedCorrespondenceWord` (Application type mismatch; the import cascade killed RouteC, FinalAssembly, ClayClosure). THE FIX: the def gains `(hswap : QuadricRulingSeedSwap m Z_A Z_B)` threaded through both `quadricHodgeData` applications — the spine and the word at the same merged C-data. ZERO external callers (self-contained def). **RulingWord lane GREEN: run 47498482671.**

**Push 2 — c6204f7: THE THREE ROUTEC SEAMS** (the lanes' own bodies visible past the import for the first time; all three lanes died on the same file, `GSTQuadricRulingWordRouteC.lean`):
1. *474:8 unknown identifier* `rationalHodgeSubspace_span_eq` — lives in `namespace GSTPositiveDimensionalLiveCoreKit` (`GSTPositiveDimensionalLiveCoreKit.lean:383`); the file was imported but never opened. FIX: fully qualified (`GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_span_eq`) — the exact pattern of the CI-green `GSTQuadricHodgeData.lean:1011`.
2. *525:6 keyed-matching trap* — `rw [quadricMiddleCycleClassC_apply …]` against a DEFEQ-identical goal shape (the lemma is `:= rfl`; the pattern and the target are the same up to elaboration invisibles). FIX: the DEFEQ `show` — the LinearMap's own `toFun` IS the reading formula, so both sides spelled in the unfolded reading form (`φ (σ_* Z_x) • α + φ (σ_* σ_* Z_x) • β = T (φ Z_x • α + φ (σ_* Z_x) • β)`), then `rw [quadricRulingPush_pointCycle_sq]` + the original `quadricSwapOperator_swap` exact.
3. *732:6 motive not type correct* — THE ILL-TYPED PAIR: `hop ▸ quadricRulingSwapWordC_hodge … γ` inside the anonymous pair `⟨u.2 • α + u.1 • β, …⟩` (the proof's type at `op ↑γ ∈ rationalHodgeSubspace`, the slot at `∈ ClassicalHodgeFiber`; the ▸-motive abstraction fails on the dependent second slot); then the tail `rw [hop, hpair, hatlas]` died rewriting the component inside the goal's own dependent pair. FIX: the resolved-pair law — `hpair` restated at the GOAL's pair spelling (atomic), proven by `Subtype.ext` + the value-equation `show` + `exact hop.trans (rulingSwapLetter_coord … u).symm`; the tail rewritten `rw [hpair, hatlas]` (the pair WHOLE) + `LinearEquiv.symm_apply_apply`.
**RouteC lane GREEN: run 47500035762.**

**Push 3 — 002c6b7: THE TWO HCONJ CLOSERS** (FinalAssembly's own body visible for the first time — 142C's named seams):
1. *The missing open* — `GSTQuadricRulingAction` never opened in `GSTQuadricFinalAssembly.lean`: `quadricSwapOperator` (366 — autoImplicit-poisoned into a bogus binder, "Function expected"), `quadricSwapOperator_mem_span` (438), `quadricSwapOperator_swap` (546) all live there; the poisoned statement cascaded unsolved-goals at 411/544. FIX: `open GSTQuadricRulingAction` — the exact open-set of the CI-green RouteC (`open GSTQuadricRulingInvolution GSTQuadricRulingAction` + `open GSTQuadricHodgeData` proven ambiguity-free together).
2. *The two hconj closers* — `quadricRulingSwapWord_hconj`'s `hpair` carried the ill-typed pair (value `u.2 • α + u.1 • β`, proof at `op ↑γ` — no transport) and the tail `rw [hop, hpair, hatlas]` died on the same dependent-pair motive. FIX: the resolved-pair law transplanted from the RouteC repair — `hpair` at the goal's pair spelling (atomic, `Subtype.ext` + `hop.trans (rulingSwapLetter_coord … u).symm`), tail `rw [hpair, hatlas]` + `LinearEquiv.symm_apply_apply`.
**FinalAssembly lane GREEN: run 47501041914. ClayClosure lane GREEN: runs 47501041922 + 47501041197.**

**The final state at 002c6b7:** all four lanes of the af40d2c front are GREEN —
| Lane | Run | SHA | Verdict |
|---|---|---|---|
| GST Quadric Ruling Word | 47498482671 | 1cbb1f8 | success |
| GST Quadric Ruling Word Route C | 47500035762 | c6204f7 | success |
| GST Quadric Final Assembly | 47501041914 | 002c6b7 | success |
| GST Clay Closure Of GST | 47501041922 | 002c6b7 | success |

Zero errors, zero sorryAx (the lanes' own grep gates certify). The W-merge (142b) + the repair discharge (142C, re-executed) are now BOTH CI-certified: the quadric front's ruling-word gate chain — the word, the word's operator, the word's Hodge stability, the word's middle-atlas conjugation, the W-triple at the assembled data, the Clay receipt — stands green end to end.

**The laws re-earned (the ledger grows):**
- The reset's deepest scar: a repair that lives only locally is a RUMOR — the 142C discharge died unpushed and had to be re-derived from error logs. The remote is the truth; push before the round ends.
- The `[h` display-eating artifact re-confirmed (ledger 113): bash-rendering eats `[h` sequences (e.g. `rw [himg]` displays as `rw img]`) — python repr and the Edit pipeline show the true bytes. Diagnose from repr or the Edit view, never from the bash tail.
- The resolved-pair law (strike 128's "pair-metavariable disease" extended): a dependent pair is NEVER rewritten by component and NEVER transported by ▸ inside the anonymous constructor — state the pair equality at the goal's own pair spelling (atomic) and close by `Subtype.ext` + a trans-chain of value equations.
- The DEFEQ-show law for keyed-matching traps: when a `rfl`-lemma's rewrite fails on a visually-identical pattern, the `show` at the unfolded spelling closes definitionally (LinearMap toFun delta+beta).

**The next front (unchanged from 142C's mapping):** the tower Z-family design bug (the corrected high linear family §3), the order law (coheight = ht(ideal)), and the keystone coefficient route — the truncation-tower front.
