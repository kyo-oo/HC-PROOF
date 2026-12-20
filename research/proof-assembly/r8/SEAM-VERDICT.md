# R8-H06 — THE hT1 SEAM VERDICT (the DOUBTER's kill certificate)

**Target:** the `ProjectiveLinePrimePair` seam (B21:442-453). **Disposition:** DOUBTER.
**Sources read in full:** `strike-drops/R6-B21/GSTBlockPairLetterFiberRows.lean` (812 lines),
its LANDED repo twin `hc-repo/GSTBlockPairLetterFiberRows.lean`, `GSTFiniteLinePointAlgebra.lean`
(:970-1140, the descent), `GSTLineBlockEmbedding.lean` (:494/:553/:616), `GSTBlockPairCorrespondence.lean`
(:164/:179), `GSTBlockPairLetterOperator.lean` (:307-365), `GSTProjectiveOverC.lean` (:34-50),
`GSTSupplyLedgerCensus.lean` (C-1 row), the pin `research/pin/mathlib-51e6992/`
(`ProjectiveSpectrum_Topology.lean:54-57`, `RingTheory_Ideal_Prime.lean:41-48`,
`GradedAlgebra_Homogeneous_Ideal.lean:69-83`). Repo READ-ONLY; no git, no lake, zero banned tokens.

---

## §1 THE FROZEN STATEMENT — QUOTED VERBATIM, LANDING-IDENTITY CERTIFIED

The seam, B21 `GSTBlockPairLetterFiberRows.lean` docstring :442-448 + def :449-453, VERBATIM:

```lean
/-- **THE SEAM — THE ℙ¹ PRIME-PAIR LAW.**  A prime ideal of `ℂ[X₀, X₁]`
contained in a point-prime is either bottom or the point-prime itself — the
height-one classification of the point-prime lattice of
`Proj (ProjectiveGrading 1)`.  This is the ONE named interface this module
carries in the open; the corpus owns only its closed-point instance
(`no_intermediate_pointAt`, whose elementary descent runs at the principal
ideal `(X₁)`).  Everything downstream of it is landed here. -/
def ProjectiveLinePrimePair (Q : ProjectiveSpectrum (ProjectiveGrading 1)) :
    Prop :=
  ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
    I ≤ Q.asHomogeneousIdeal.toIdeal →
    I = ⊥ ∨ I = Q.asHomogeneousIdeal.toIdeal
```

**LANDING IDENTITY:** `diff` of the R6-B21 drop against the landed repo module returns
IDENTICAL — **zero drift between the held drop and the repo file**. The wave27/N NOTES
(row :41) quotes the same def at :449. The frozen statement is the above, unmodified, at
`namespace GSTBlockPairLetterFiberRows`.

## §2 TRUTH AUDIT — THE STATEMENT IS TRUE, AT EVERY `Q`, UNCONDITIONALLY

The point type (pin `ProjectiveSpectrum_Topology.lean:54-57`): a `Q : ProjectiveSpectrum 𝒜`
IS a homogeneous ideal `Q.asHomogeneousIdeal : HomogeneousIdeal 𝒜` whose `.toIdeal` is prime
and which does NOT contain the irrelevant ideal. Degenerate-point hunt, executed:

1. **Irrelevant ideal `(X₀,X₁)`:** NOT a point — killed by the structure field
   `not_irrelevant_le : ¬irrelevant ≤ asHomogeneousIdeal` (pin :57). The would-be
   counterexample (Q = irrelevant; `I = (X₀)`: prime, `(X₀) ≤ (X₀,X₁)`, neither ⊥ nor the
   point-prime) **cannot instantiate the binder**. DEAD.
2. **`Q` with ideal `⊤`:** dead by `Ideal.IsPrime.ne_top'` (pin `RingTheory_Ideal_Prime.lean:41-45`).
3. **Zero ideal as `I`:** first disjunct `I = ⊥`. DEAD.
4. **`Q` = the generic point (`toIdeal = ⊥`):** `I ≤ ⊥` forces `I = ⊥` — first disjunct.
   The seam is TRIVIALLY TRUE at the generic point. (It IS a point: `⊥` is homogeneous,
   prime — `MvPolynomial (Fin 2) ℂ` is a domain — and does not contain the irrelevant ideal.)
5. **`Q` = a closed point:** the homogeneous primes of `ℂ[X₀,X₁]` over algebraically-closed
   `ℂ` are exactly `(0)`, the linear-form principal primes `(ℓ)` (every homogeneous binary
   form splits into linear forms; primality picks a factor), and `(X₀,X₁)` (excluded by 1).
   So a closed `Q` has `toIdeal = (ℓ)`, and EVERY prime `I ≤ (ℓ)`, `I ≠ ⊥`, satisfies
   `I = (ℓ)`: take `0 ≠ g ∈ I`, strip `ℓ`-powers (primality of `I` pushes `f·h ∈ I → f ∈ I ∨ h ∈ I`
   down the factor count) until the cofactor `u ∈ I ⊆ (ℓ)` would force `ℓ ∣ u` — contradiction;
   hence `ℓ ∈ I` and `I = (ℓ)`. The route is EXACTLY the corpus's own elementary descent
   (`GSTFiniteLinePointAlgebra.lean:1113-1139`: the `totalDegree`-shift receipt + the primality
   push + the degree-bound induction) — no Krull-height machinery, owner-maths compliant.
6. **Non-homogeneous `I`:** the def quantifies over ALL prime ideals — and the descent
   argument NEVER reads homogeneity of `I`. No counterexample hides there.

**VERDICT: TRUE at every `Q : ProjectiveSpectrum (ProjectiveGrading 1)`.** The
"non-bottom point-prime" in the :443 docstring and the H01 TODO row is PROSE describing the
intended geometric case — the def itself carries NO non-bottom hypothesis, and none is
needed: truth at generic-`Q` is trivial. The universal mint
`theorem projectiveLinePrimePair (Q : ProjectiveSpectrum (ProjectiveGrading 1)) :
ProjectiveLinePrimePair Q` is TRUE and is the designated target shape.

## §3 BINDER-EXACTNESS — THE CONSUMER'S INTAKE, SITE BY SITE

The seam's Lean-level consumers live ONLY in B21 itself (repo-wide sweep: every other hit —
GSTSupplyLedgerCensus, M6/M3 ledgers, wave27 NOTES — is PROSE). Four sites, all unconditional:

- **:483** `blockPairSection_coheight_of_primePair` — `(hpair : ProjectiveLinePrimePair (blockPairSection M c c' ξ))`.
- **:642** `blockPairSection_line_of_primePair` — same shape.
- **:705-723** `blockPairLetter_fold_supply_of_primePair` — `(hpair : ∀ (j : Fin (M-1)) (ξ : CodimensionPoint (finiteLineWorld M).X 1), ProjectiveLinePrimePair (blockPairSection M (lineShiftRead M j) (lineShiftWrite M j) ξ))`, fired into W2-B's six-row assembler `GSTBlockPairLetterOperator.blockPairLetter_fold_supply` (:307-330 — K, s, hfiber, hcoheight, hweight, hline; seam rides ONLY the hcoheight/hline legs; hfiber/hweight are seam-free — verified at :326-336/:341-365).
- **:729-744** `blockPairLetter_liveCapacityChart_of_primePair` — the same `hpair` slot.

The load-bearing APPLICATION is **:600**: `rcases hpair _ hprime hWle with hW | hW`, where the
ideal fed to the seam is

```lean
I := Ideal.map (blockProjQuotAt M c').toRingHom w.asHomogeneousIdeal.toIdeal
```

— an ideal of `MvPolynomial (Fin 2) ℂ` (the retraction `blockProjQuotAt M c' : lineQuotient M →ₐ[ℂ] ℂ[X₀,X₁]`,
`GSTFiniteLinePointAlgebra.lean:350`), certified PRIME by `imageIdeal_isPrime`
(`GSTLineBlockEmbedding.lean:494`) and `≤` the section's `.asHomogeneousIdeal.toIdeal` by
:588-599. Consequences, each one a binder law:

1. **The `I`-range must be ALL `Ideal (MvPolynomial (Fin 2) ℂ)` with `IsPrime` only.** The
   :600 ideal carries NO homogeneity certificate and NO Proj-point certificate in B21 — a
   seam restated over `HomogeneousIdeal` or over `ProjectiveSpectrum` points CANNOT fire at
   :600 without minting a NEW homogeneity/membership seam. Homogeneity-restriction = intake death.
2. **The ring is `MvPolynomial (Fin 2) ℂ`, exactly** (= the ambient of `ProjectiveGrading 1 :=
   MvPolynomial.homogeneousSubmodule (Fin 2) ℂ`, `GSTProjectiveOverC.lean:44`). Any respelling
   (`Polynomial ℂ`, `Fin 1`, the line world's `lineQuotient M`) dies.
3. **The point-prime's definition is `Q.asHomogeneousIdeal.toIdeal`** — the full homogeneous
   ideal's underlying ideal (pin `GradedAlgebra_Homogeneous_Ideal.lean:74`), not a core, not a
   saturate. Every downstream comparison (:491-497 `hzideal`, :588-599 `hWle`, :610-616 `hwz`
   through `comap_map_eq_of_le_ker` + `HomogeneousIdeal.ext` + `projectiveSpectrum_ext`) runs
   at this level.
4. **`Q`'s type is `ProjectiveSpectrum (ProjectiveGrading 1)`, defeq to the section's home:**
   `(blockPairCorrespondence M c c').carrier = Proj (ProjectiveGrading 1)` by `rfl`
   (`GSTBlockPairCorrespondence.lean:179-181`), and `Proj`'s point type IS `ProjectiveSpectrum`
   (pin `ProjectiveSpectrum_Scheme.lean` — Proj is built on the relevant homogeneous primes).
   All `Type 0`; no universe parameters; no instance-implicit in the def's signature.
5. **Over/under-strength: the :449-453 shape is EXACTLY minimal.** Under-strong would be a
   weaker conclusion (`J ≤ I` instead of `I = J`): the :610-616 comap-roundtrip rewrite needs
   the EQUALITY `hW : map = section's ideal` inside `comap_map_eq_of_le_ker` — a ≤-shaped
   conclusion breaks the frozen B21 proof. Over-strong would be any added hypothesis
   (`Q.asHomogeneousIdeal.toIdeal ≠ ⊥`, homogeneous `I`, `I` a Proj point): the :707-709 slot
   is demanded at EVERY `ξ` — including OFF-LINE `ξ`, where B21 has NO non-bottom certificate
   (§7's `blockPairSection_imageIdeal_ne_bot` :388-391 requires the ON-LINE `hc`); the
   off-line section's ideal is the closed-point image `(X₁)` (computable via
   `hmapclosed`, GSTFiniteLinePointAlgebra.lean:1044-1046, ≠ ⊥ — but that row is UNMINTED).
   A non-bottom-conditioned seam converts H14's wiring from zero-maths into a two-certificate
   mini-mint. **The unconditional universal form is the ONLY zero-friction intake and it is TRUE.**

**BINDER-EXACTNESS VERDICT: EXACT MATCH.** The def :449-453 and the four consumer sites
cohere binder-for-binder: types, ring, point-prime spelling, quantifier order, disjunction
shape, universe level — zero drift, zero hidden strengthening, zero quantifier drift.

## §4 THE DELTA — `no_intermediate_pointAt` vs THE PRIME-PAIR SHAPE

The corpus law (frozen, `GSTFiniteLinePointAlgebra.lean:979-981`):

```lean
theorem no_intermediate_pointAt (M : ℕ) (i : Fin M) (y : finiteLineScheme M)
    (hgen : lineGenericIdeal M i < y.asHomogeneousIdeal.toIdeal)
    (hstrict : y.asHomogeneousIdeal.toIdeal < lineClosedIdealAt M i) :
    False
```

**It does NOT imply the seam.** The exact delta, four blades:

- **D1 — WORLD.** no_intermediate lives in the LINE WORLD (`finiteLineScheme M = Proj (lineGrading M)`,
  ring `lineQuotient M`); the seam lives in ℙ¹ (`Proj (ProjectiveGrading 1)`, ring
  `MvPolynomial (Fin 2) ℂ`). no_intermediate's proof TRANSPORTS through the surjective block
  retraction (`blockProjQuotAt M i`, `ybar := Ideal.map …`) and runs its descent INSIDE
  ℂ[Y,Z] at the principal ideal `(X₁)` (:1044-1081) — the ENGINE is already ℙ¹-native, but it
  is never EXTRACTED as a ℙ¹-level law.
- **D2 — SUBJECT.** no_intermediate's intermediate is a POINT `y` (homogeneous, prime,
  not-irrelevant — a full `ProjectiveSpectrum` element); the seam's `I` is a BARE prime ideal
  (no homogeneity, no Proj axioms). The :600 feed is exactly a bare ideal.
- **D3 — FORM.** no_intermediate concludes `False` under TWO STRICT chains at ONE pinned
  ladder `(generic_i, y, closed_i)`; the seam concludes a DISJUNCTION under non-strict `≤` at
  EVERY `Q ∈ ℙ¹` (generic `Q` included, where it is trivial).
- **D4 — COVERAGE.** no_intermediate supplies ZERO of the seam's two necessary mints:
  (a) the **ℙ¹ point classification** — every `Q`'s ideal is `⊥` or a linear-form principal
  prime `(ℓ)` (the mod-`(ℓ)` route: `ℂ[X₀,X₁]/(ℓ) ≅ ℂ[t]` with `t` the only relevant
  homogeneous-prime generator, closing `J = (ℓ)`; or the linear-split route over ℂ) — NEW
  content, nowhere in the corpus; (b) the **descent generalization** `(X₁) → (ℓ)` for
  arbitrary linear `ℓ` — via a graded GL₂ coordinate transport (the `lineRotateGraded` /
  `GSTAmbientCoordinateSwap` twin-idioms) or a direct re-run (the :1115-1117 degree-shift
  receipt is `Finsupp.single`-pinned to `X₁`; a general `ℓ = aX₀+bX₁` has no monomial support
  shift — transport is the honest route). What IS reusable verbatim: the descent's three moves
  (divisibility from containment; the primality push; the degree-bound induction), the
  transport lemmas `imageIdeal_isPrime` (`GSTLineBlockEmbedding.lean:494`) and
  `comap_map_eq_of_le_ker` (:553) — both UPSTREAM of B21, zero circularity (import chain
  verified: `GSTLineBlockEmbedding` imports `GSTFiniteLinePointAlgebra`; B21 imports none of
  the seam's dependents).

**DELTA VERDICT:** seam = classification (a) + transport/descent (b) + the ideal-level
disjunctive packaging (c). no_intermediate embeds the (c)-engine at ONE principal ideal in
ONE strict chain; (a) and (b) are the R8 mints.

## §5 H01-H05 DROP INTAKE RULES (the mint checklist — LAW 6/LAW 7 enforcement)

1. Land the conclusion `GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q` (or the
   def restated VERBATIM if H01 in-files it) with `Q` the ONLY binder —
   `theorem … (Q : ProjectiveSpectrum (ProjectiveGrading 1)) : ProjectiveLinePrimePair Q`.
   H14's wiring then feeds `fun j ξ => … _` into :707-709/:732-734 with zero glue.
2. NO `≠ ⊥` side hypothesis on `Q`. NO homogeneity restriction on `I`. NO `I ≠ ⊥`
   strengthening (unneeded — it IS a disjunct). NO point-level restatement.
3. `I : Ideal (MvPolynomial (Fin 2) ℂ)`; `IsPrime`; `≤ Q.asHomogeneousIdeal.toIdeal`;
   conclusion `I = ⊥ ∨ I = Q.asHomogeneousIdeal.toIdeal` — token-exact.
4. Module hygiene: `attribute [local instance] MvPolynomial.gradedAlgebra`
   (`GSTProjectiveOverC.lean:34` idiom) to elaborate `ProjectiveSpectrum (ProjectiveGrading 1)`;
   imports = upstream corpus only (`GSTFiniteLinePointAlgebra`, `GSTLineBlockEmbedding`,
   `GSTProjectiveOverC`, `GSTBlockPairLetterFiberRows` for the def); zero banned tokens.
5. The five routes converge on the SAME frozen def (H01 descent-extension, H02 graded-prime
   classification, H03 principal-prime/UFD — flag: keep classical UFD/height machinery as
   GLUE only, the descent/classification spine is the owner route per LAW 4, H04 alien
   capacity-budget, H05 Proj-homogeneous). ANY route that lands a different shape does not ship.

## §6 FINAL CERTIFICATE

- The B21:442-453 seam statement: **TRUE, FROZEN, LANDING-IDENTICAL (drop == repo)**.
- Binder-exactness def↔consumers: **EXACT** at :483/:642/:705-723/:729-744; the :600 feed pins
  the ideal-level, primality-only, `MvPolynomial (Fin 2) ℂ`, `.toIdeal`-spelled shape.
- `no_intermediate_pointAt` → seam delta: **(a) the ℙ¹ classification + (b) the `(X₁)→(ℓ)`
  descent transport + (c) the bare-ideal disjunctive packaging**; the descent engine itself is
  corpus-owned and reusable.
- The seam is pure commutative algebra at `ℂ[X₀,X₁]` — ZERO correspondence/cohomology
  content — no circularity against the hT1 chain it unlocks.
- Risks for the mint: the GL₂ transport's gradedness (degree-preservation receipts), and the
  mod-`ℓ` quotient's graded primality — both are corpus-idiom manufacturable; the descent
  base case (`degree-0 contradiction`) is already green at :1139ff.

**THE SEAM STANDS. KILL IT AS WRITTEN — verbatim, unconditional, universal.**
