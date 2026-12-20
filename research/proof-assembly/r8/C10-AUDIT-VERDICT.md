# R8-K12 — THE C10 KEYSTONE FAMILY AUDIT VERDICT (adversarial doubler, WAVE-28)

**Agent:** R8-K12. **Mission:** adversarial re-derivation of the WHOLE C10 keystone
family. **Scanned at run:** `wave27/K/*` (all four artifacts read in full) +
every `R8-K0*/R8-K1*` sibling that existed at final scan — **R8-K04** (DOUBT-RECEIPT.md,
landed 12:11) + **R8-K08** (GSTQuadricMiddleGateRow.lean + .NOTES.md, landed 12:12);
no K01/K02/K03/K05/K06/K07/K09/K10/K11 drop existed. **Repo** `/home/z/my-project/hc-repo`
@ `0e53bfd` READ-ONLY held: zero edits, zero git, zero lake. CI-only law obeyed.

---

## §1 THE VERDICT MATRIX

| Drop | Verdict | The exact repair |
|---|---|---|
| `R8-K04/DOUBT-RECEIPT.md` | **GO** (one doc-line sharpening) | §5-2 says "`MvPolynomial.funext` — NO such theorem at the pin"; the pin DOES carry `MvPolynomial.IsHomogeneous.funext` (MvPolynomial_Homogeneous_pin.lean:495, `[Infinite R]`-gated — unusable for the bare battle). The respell conclusion (`MvPolynomial.ext`, MvPolynomial_Basic_Algebra.lean:537-538) is CORRECT — keep it, cite the hom-gated twin as the reason it can't substitute. |
| `R8-K08/GSTQuadricMiddleGateRow.lean` + `.NOTES.md` | **GO** | None. §1 statement is BYTE-FROZEN vs landed `GSTQuadricMiddleChartHC.lean:458-472` (my own line-diff: silent); §2 G5-demotion = the record's own `GSTQuadricGateRecord.lean:272-275` melt verbatim; §3 δ-bridge verified against `quadricRecordDatum`'s body (`GSTQuadricGateRecord.lean:336-341` — the proof term IS the def's body); §4 = corpus row `quadric_middleChart_hcCellClosed_of_gates` at the record slots. PORT NOTES P1-P4 carry the honest fallbacks. Banned grep: clean (prose + `#print axioms` receipts only). |
| `wave27/K/GSTSegreProbe.lean` (W27-K5) | **REPAIR-NAMED** (5 proof-term sites; skeleton SOUND) | see §2 below — five one-line repairs |
| `wave27/K/GSTQuadricTruncationPrimalityKeystone.lean` (W27-K3R) | **HOLD** | see §3 below — banned token ×3, module truncated mid-§3, §4 absent, no NOTES |
| `wave27/K/K2-SEGRE-PROBE.md` (W27-K2) | **GO** | none — 13 spot-pins all hit exactly; reduction re-derived independently |

---

## §2 REPAIR-NAMED: GSTSegreProbe.lean (the W27-K5 probe)

The two frozen rows match K2-SEGRE-PROBE.md §4 EXACTLY
(`GSTQuadricTruncationZ.QuadricTruncationPrimality 1` — def verified at
`GSTQuadricTruncationZ.lean:195-196`; `(GSTQuadricSeeds.quadSideIdeal 1 (GSTQuadricTruncationZ.quadTruncKept 1 0)).IsPrime`
— def verified at `GSTQuadricSeeds.lean:94`). ZERO quantifier drift, ZERO hidden
strengthening (the P1 residue rides as an EXPLICIT hypothesis per the suffix
protocol), ZERO circularity (all reductions Mathlib + corpus greens; nothing is
proven from the target rows). The §5 two-pair chase re-derived by me: sound.
But five sites are named casualties — CI bleeds on each without these lines:

1. **§2 line 86 — CERTAIN compile error.** `exact hu ⟨c, by rw [mul_comm]; exact hc.symm, hc.symm⟩` —
   THREE anonymous-constructor components for `IsUnit f = ∃ b, f * b = 1` (TWO
   slots), and the middle component mis-orients under BOTH pin-shapes of
   `mem_span_singleton` (the pin's Ideal version is the `y ∣ x` shape,
   RingTheory_Ideal_Span.lean:181: `hc : 1 = f * c`).
   **REPAIR LINE:** `exact hu ⟨c, hc.symm⟩`.
2. **§3 line 104.** `rcases hp.dvd_or_dvd ⟨c, by rw [hc, mul_comm]⟩ with hd | hd` —
   the by-block self-closes at `rw [hc]` (rfl) and the trailing rewrite dies with
   "no goals"; the witness is already in hand.
   **REPAIR LINE:** `rcases hp.dvd_or_dvd ⟨c, hc⟩ with hd | hd`.
3. **§3 line 110.** **REPAIR LINE:** `exact Ideal.mem_span_singleton.mpr ⟨d, hd⟩`
   (drop the `by rw [hd]; exact mul_comm f d` tail).
4. **§3 line 116.** Same respell on the `Or.inr` branch: `⟨d, hd⟩`.
5. **§1 line 66.** `Fin.is_lt j.1` — rc2-dead spelling; the corpus's certified
   idiom is dot-notation `isLt` (GSTC1Finiteness.lean:140 names the law;
   `:250 exact absurd b.isLt (by omega)` is the green twin).
   **REPAIR LINE:** `exact absurd j.1.isLt j.2`.

Redundancy (optional, cost-cutter): §0's hand-rolled `ideal_bot_isPrime`
re-invents a PINNED-GREEN lemma — `Ideal.isPrime_bot`/`bot_prime` at
RingTheory_Ideal_Prime.lean:91-96, same `[Nontrivial] [NoZeroDivisors]`
arguments. §3's final line may read `exact Ideal.isPrime_bot` — the entire §0
block dies honorably. Pin-certified positives kept: `Ideal.Quotient.eq` (green
at GSTAmbientSubspaceSource.lean:142/:154, GSTFiniteLinePointAlgebra.lean:233),
`Ideal.Quotient.eq_zero_iff_mem` (GSTQuadricRing.lean:189), `rw [map_mul]` on
`Ideal.Quotient.mk` (the pin bundles it as a RingHom — RingTheory_Ideal_
KrullsHeightTheorem.lean:88 `Ideal.comap (Ideal.Quotient.mk I)`), the span/range
`rintro _ ⟨j, rfl⟩` idiom (quadTruncIdeal_mono's own proof,
GSTQuadricTruncationZ.lean:168-175).

## §3 HOLD: GSTQuadricTruncationPrimalityKeystone.lean (the W27-K3R keystone)

The audit's only kill. Four counts, all fatal:

1. **BANNED TOKEN ×3.** Lines 457, 458, 459: `sorry_hint_forged_block` — an
   undeclared identifier (cannot compile) carrying the banned substring `sorry`
   (law-2 grep hits it). This is the whole C10 family's single banned-token
   violation. **Repair:** delete all three sites; the `hinner`/`hiden` chain
   they stub must be discharged honestly (the P13/P14 sketch: route `htf`
   through `quadQuotientMap_eq_zero_iff` (GSTQuadricRing.lean:186) +
   `MvPolynomial.aeval_algHom`, or land `MvPolynomial.aeval_eta` from the pin).
2. **MODULE TRUNCATED.** §3 abandons mid-`truncSmallEmbed`; the header's §4 —
   the ASSEMBLY `quadricTruncationPrimality_discharged (m : ℕ) [NeZero m]` with
   `hirr` carried openly + BOTH non-vacuity receipts (K2 §4's
   `quadricTruncationPrimality_one`, `segre_quadric_ring_isPrime`) — is ENTIRELY
   ABSENT from the body. The K07 row cannot consume this artifact.
3. **NO NOTES RECEIPT** (law 7): the directory carries the `.lean` alone — no
   STATEMENT/ROUTE/PINS/RISKS/SEAMS sections anywhere.
4. **`fin_sum_shift` bullet-1 slip.** Line 139-140:
   `simp only [Finset.mem_Ico] at hi ⊢` leaves the goal `i ∈ Finset.range (m+1)`
   unsimped (mem_Ico does not match); line 140 fires
   `simp only [Finset.mem_range] at hi` — a NO-OP on `hi` (already Ico-split) —
   so `omega` meets an uninterpreted membership goal.
   **REPAIR LINE:** `simp only [Finset.mem_range]` (bare — target the goal).

Positives kept on file: the §1 rename-iso architecture (`truncShift`,
`truncForm_eq_rename`) is the correct K2 §0 reduction and its pair-kill cases
(`hkept1/hkept2/hkilled`) are arithmetically right; every P-receipt names an
honest CI fallback; imports are the certified acyclic cone. HOLD stands until
all four counts die.

---

## §4 FROZEN-STATEMENT LEDGER (zero drift found, family-wide)

* P1 `Irreducible (GSTQuadricRing.quadricForm 1)` — one spelling at all four
  sites (probe :147/:162/:169; R8-BRIEF.md:87; TODO row K01 :8), zero binders,
  zero instances beyond the ring's own.
* The frozen gate `QuadricTruncationPrimality m := ∀ p, ∀ (_ : p < m),
  (quadSideIdeal m (quadTruncKept m p)).IsPrime` — verified at
  GSTQuadricTruncationZ.lean:195-196; K08's §1 row byte-identical to the landed
  D06 completion; the hM row's `{hM, G5, QL, QH}` ledger matches
  QuadricGateRecord's four slots (GSTQuadricGateRecord.lean:210-220).
* Truth boundary discipline HELD everywhere: `Irreducible (quadricForm 0)` is
  FALSE (X₀·X₁ — GSTQuadricRing.lean:24-27); the `p = m` row is FALSE
  (`X_m·X_{m+1}`); no drop mints a ∀m P1; the ∀m GATE form stays safe-vacuous.
  Nothing true dodged, nothing false hidden.

## §5 CIRCULARITY: NONE (re-derived, not trusted)

Nothing in the repo proves or assumes P1 or the primality gate; every corpus
consumer takes the row/gate as a NAMED binder (verified: KeptVariable
:296-300 `hprime`; ZFamilyCompletion :169-170 `QP`; the record's slots). The
probe proves its reductions from Mathlib + the EXPLICIT P1 hypothesis only.
K08's tightened row consumes `quadricRulingLattice_of_pointA` +
`quadricLinearLatticeCorrected_rulingA` — both kernel-green, neither primality-
dependent (GSTQuadricGateRecord.lean:261-264/:272-275,
GSTQuadricTruncationZ.lean:312-317 — the melt is the record's own, verbatim).
The no-dodge receipt `quadricTruncationLattice_primality`
(GSTQuadricTruncationZ.lean:223-228) and the record's
`quadricGateRecord_primality` (:228-230) pin lattice ⟹ primality — the family
cannot route around the keystone.

## §6 PIN SPOT-CHECKS (10+ against research/pin/mathlib-51e6992/ — all LIVE)

`mem_bot` RingTheory_Ideal_Lattice.lean:91 ✓ · `Ideal.isPrime_bot`/
`bot_prime` RingTheory_Ideal_Prime.lean:91/96 ✓ · `mem_span_singleton`
RingTheory_Ideal_Span.lean:94/:181 ✓ · `totalDegree_mul` ≤-ONLY
MvPolynomial_Degrees.lean:503-505 ✓ (K04's gap claim confirmed) ·
`MvPolynomial.ext` @[ext] MvPolynomial_Basic_Algebra.lean:537-538 ✓ ·
`coeff_add`/`coeff_monomial`/`coeff_X`/`coeff_mul` :543/:589/:640/:660 ✓ ·
`constantCoeff` family :928/:935/:940/:945 ✓ · `IsUnit.map`
HomogeneousLocalization.lean:574 ✓ · `IsHomogeneous.funext`
MvPolynomial_Homogeneous_pin.lean:495 ✓ (the K04 sharpening) · `Ideal.Quotient.mk`
bundled-as-RingHom RingTheory_Ideal_KrullsHeightTheorem.lean:88 ✓ ·
corpus: `quadricForm_coeff_pair` GSTHyperbolicPrimality.lean:219 ✓ (with the
DRAFT-NOT-COMPILED header :25-26 honestly named), `quadSideIdeal_isPrime`
GSTQuadricSeeds.lean:269 ✓, `quadricMiddlePair_gate`
GSTQuadricMiddlePairPart2.lean:341-348 ✓, `quadricZFamily`/`_ne_zero` :327/:390 ✓,
lakefile roots :2013/:2033-2039/:2179 ✓. K04's remaining cites
(quadTruncPoint :296-300, ZFamilyCompletion :169, `Fin.isLt` idiom
GSTC1Finiteness.lean:250) — all hit EXACTLY.

## §7 THE CASE LATTICE (R8-K04's receipt) — RE-DERIVED, COVERED

I re-executed the N1b-ii chase from the ten coefficient equations myself:
squares bᵢdᵢ = 0 (i=0..3), pairs b₀d₃+b₃d₀ = 1, b₁d₂+b₂d₁ = 1, four crosses —
the b₀d₀ = 0 dichotomy forces exactly two branches; branch 1 (b₀ = 0): d₀ ≠ 0
→ d₃ = 0 → b₁ = b₂ = 0 → pair (1,2) reads 0 = 1; branch 2 (d₀ = 0): b₀ ≠ 0 →
b₃ = 0 → d₁ = d₂ = 0 → 0 = 1. BOTH DIE; no third branch exists; K04's polar-rank
certificate (det = 1/16 ≠ 0) and its Gauss certificate both re-verified sound.
Coverage against the family: the probe's §5 blueprint covers N0 (via
`quadricForm_coeff_pair`), N1b-i (constant cascade — the WLOG must be MINTED,
K04 flagged), N1b-ii (step 4 = both branches, order-for-order); N1a and N1c
ride the degree-additivity EQUALITY that the pin only gives as ≤ — K04's §5-1
(homogeneousComponent exit, MvPolynomial_Homogeneous_pin.lean:518-559) is the
certified mend, and the N1a constant→unit receipt (pin: `IsUnit.map` +
`constantCoeff` units) must be MINTED, not assumed. K01's eventual proof must
show all five receipts; no existing artifact betrays the lattice.

## §8 BANNED-TOKEN SWEEP (every K-drop, code sites)

`R8-K04/DOUBT-RECEIPT.md` clean · `R8-K08/GSTQuadricMiddleGateRow.lean` clean
(`#print axioms` = the A03 receipt pattern, not a use) · `GSTSegreProbe.lean`
clean · `K2-SEGRE-PROBE.md` clean · **`GSTQuadricTruncationPrimalityKeystone.lean`
DIRTY: `sorry_hint_forged_block` ×3 (lines 457-459) — the family's only hit.**

## §9 NEXT ACTIONS

1. K3R's owner: kill the three sorry-hint sites, complete §3, MINT §4
   (`quadricTruncationPrimality_discharged` at `[NeZero m]`, `hirr` carried
   openly, both non-vacuity receipts), forge the NOTES — then re-audit lifts the HOLD.
2. W27-K5's five repair lines (§2) apply before any registration of the probe.
3. K01/K02: mint degree-additivity (or ride homogeneousComponent), mint the N1a
   unit receipt, respell `MvPolynomial.funext` → `MvPolynomial.ext` — the lattice
   is otherwise fully pre-cleared.
4. K07 must NOT consume the truncated K3R; it assembles from the probe's
   reduction receipts + the general battle per K2 §4/§5 Phase C.

— R8-K12, end of audit. The keystone family is sound at the statement level;
one artifact is dirty; every repair is named.
