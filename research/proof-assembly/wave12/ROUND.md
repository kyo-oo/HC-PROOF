# WAVE 12 — LANE 12-a: THE LIVE-CHART COLLAPSE (C-2 WITHOUT WORLDS)

**Date:** 2026-12-10 (single round, 3 CI runs: 1 red + 1 red + 1 GREEN)
**Head at green:** `e9e8e3b` — run **48649154342**, all 13 steps green,
`Build completed successfully (9064 jobs)`, `GSTLiveChartCollapse` built in 5.5 s.
**Axiom receipts (from the green log):** all four theorems
`[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero new axioms,
zero placeholder tokens, zero kernel-bridging tactics.
**Registration:** new spine root `GSTLiveChartCollapse` (lakefile.toml,
`GSTHodgeProofSpineLib` roots 31 → 32); module inventory regenerated in the
lane commit (1116 → 1117; the wave-9 scar law obeyed).

## What this lane proved

The C-2 gate of the universal closure asks, at every non-monogenic live
chart, for the FULL cardinal capacity configuration `LiveCapacityChart`
(world type + negligible-world structure + per-world family + return law +
ternary recurrent-label capacity `3^n < |recurrentLabels|` + the strict
successor-fold operator supply). This lane proves the collapse of that
configuration to its exact geometric content:

1. **`liveCapacityChart_iff`** — `LiveCapacityChart V H p ⟺ ∃ n b,
   (successorFold n b b.coord ∈ span of the Hodge-compatible realized
   letters' operators) ∧ ChartHodgeStatement V H p`.
   * Necessity face (the boundary content is PROVEN, not interpreted): the
     green capacity engine `originalX_cyclic_of_cardinal_capacity` turns a
     live capacity chart into a Krylov-cyclic certificate, and the
     certificate orbit trap
     (`RealizedCorrespondenceKrylovCertificate.algebraicHodgeSubspace_eq_top`)
     forces `AlgebraicHodgeSubspace = ⊤`, i.e. the chart-level Hodge
     statement.
   * Sufficiency face (the no-free-lunch construction): ONE world
     (`Unit`), the coarsest legitimate negligible-world structure
     (`emptyWorlds`: only `∅` is negligible — both closure laws proven),
     the constant world family at the algebraic Hodge subspace `A`. The
     return law is vacuous there (a nonempty supporting world set already
     puts the class in `A`), and the recurrent-label population IS
     `D₃(A)` (the native ternary residue space of `A`), so the capacity
     inequality is the certified ternary capacity law — it holds exactly
     when `A = ⊤`. The count is closed by the corpus card idiom
     (`Nat.card_le_card_of_injective` from `D₃(A)` into the labels) with
     `A = ⊤`, the definitional residue/radix-3 bridge
     (`nativeResidueSpace_eq_radix`), and the green
     `nativeRadix_card_of_top` (`|D₃(⊤)| = 3^(n+1) > 3^n`).
   * Consequence: the world/label/capacity apparatus of C-2 adds NO
     strength beyond chart-HC + the operator supply. The gate's mystery
     is discharged permanently.

2. **`exists_cyclic_of_algebraic_l1_tolerance`** — the ℓ¹ tolerance engine:
   one genuine algebraic packet within ℓ¹-distance 1 of each fiber basis
   vector, plus the same successor-fold supply, produces a Krylov-cyclic
   certificate. The worlds, the label population and the capacity count are
   deleted entirely. This is Direction F landed at the level of cyclicity:
   `finiteHilbertTolerance_l1` forces `A = ⊤`, the atomic range theorem
   converts `b 0` into an actual native seed cycle
   (`mem_AlgebraicHodgeSubspace_iff` +
   `smoothProjective_cycleClass_range_eq_atomic_span`), and the green
   `strictNativeFrame` compiles the certificate from the supplied fold.
   Demand strictly weaker than both the capacity route (no labels) and the
   BBHS assembler (successorFold-span is much weaker than full End-span).

3. **`canonical_live_chart_discharge_iff`** — the named gate C-2 restated in
   its weakest checkable form: every live chart of the canonical family is
   monogenic OR carries (ℓ¹-tolerance algebraic packets near each basis
   vector of a finite fiber basis AND the successor-fold supply). Together
   with (1) this completes the boundary program at the capacity route: the
   entire classical/HC-grade debt of the live-chart frontier is exactly
   **chart-level rational HC (in tolerance form) + the realized operator
   supply**.

## Repair scars (2 rounds, banked)

* Round 1 (run 48646492716, red): (i) the autoImplicit poison of un-opened
  namespaces — `nativeRadixSpace` + `nativeRadix_card_of_top` live in
  `GSTCardinalMixedRadixCapacity` and the atomic range theorem in
  `GSTClassicalHodgeAtomicSpan`; both now referenced FULLY QUALIFIED (no new
  `open`, zero ambiguity risk). (ii) `intro` binds instance-implicit binders
  in order: `intro I _ E hE` for `{I} [Countable I] (E) (h)`. (iii)
  `congrArg` elaborates against the EXPECTED type: the projection lambda
  must carry the CODOMAIN annotation of the injected function (the
  `radix_recurrent_card_le` idiom transposed). (iv) `Or.inr (iff).mpr x`
  parses as `((Or.inr iff).mpr) x` — parenthesize the `.mpr` application.
  PLUS a NEW tool scar: the local edit pipeline ATE `[h`-prefixed rw/simp
  bracket sequences (`rw [hEi]` became `rw Ei]`) while applying partial
  repairs, including lines OUTSIDE the edit span; the module was rewritten
  whole from clean bytes (the Write tool is safe; Edit/MultiEdit are not,
  on this machine). Byte-verifiability protocol: python-repr scans +
  runtime-constructed bracket strings (chr(91) + the suffix) so no pipeline
  layer can lie — display is not the bytes, the ledger law, re-proven.
* Round 2 (run 48648311027, red): the capacity tail's `Eq.trans` on a `≤`
  argument (`htop.symm.trans hle` — Eq.trans wants Eq on both sides).
  Fix: pure calc chain (`3^n < 3^(n+1) = |D₃(A)| ≤ |labels|`), no trans-lemma
  names at all.
* Round 3 (run 48649154342, GREEN): all four receipts clean on the first
  elaboration of the final bytes.

## Named next strikes

1. **The successor-fold supply front (C-2(iii)/S-2 shared face).** The
   collapse isolates it: at a live chart, the remaining unclaimed content is
   `successorFold n b b.coord ∈ span(hodgeOperators of Hodge-compatible
   realized letters)` + chart-HC. The intended letters are the
   `canonicalGraphLetter` graph correspondences (GREEN adapter from G0-D);
   their Hodge compatibility (G0-B dependent) and their successorFold-span
   are the operator-supply content. First target: the ambient projective
   worlds (weight 1 ≤ p ≤ n), where the monogenic rows make chart-HC
   classical and the graph-letter supply is one endomorphism rich.
2. **Higher-weight class maps at the ambient world (wave-11 named strike,
   unchanged).** The honest fundamental classes of the linear subspaces
   ℙ^(n−p) ⊂ ℙⁿ; monogenic rows at 1 ≤ p ≤ n; dead-chart vanishing at
   p > n — closes the FULL orbit law at every ambient projective world
   (the heavy classical core: H^{2p} of the ambient analytification).
3. **The tolerance supply.** `exists_cyclic_of_algebraic_l1_tolerance` now
   makes the per-basis-vector ℓ¹-packet demand the weakest checkable form
   of the source birth; connect it to the wave-7 tolerance-transfer
   machinery (`payload_of_center_l1_tolerance`, F1′) at the first genuine
   non-monogenic positive-weight chart (the Weil three-channel fixture of
   `originalX_Weil_cyclic_of_four_recurrent_labels` remains the model).

The objective is unchanged: the unconditional Universal GST Hypothesis on
the canonical genuine family. This lane did not weaken it — it proved that
the gate C-2 hides nothing but chart-HC + the operator supply, and it
equipped the campaign with the tolerance engine to attack exactly those two
faces.
