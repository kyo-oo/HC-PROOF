# W25 — Moving conductor on X (task D.25)  (GLM session 037)

## Assignment
What do DOT and the owner mean by "moving conductor"; make an independent source attempt
"construct a moving conductor on X"; audit slice S25. Files: DOT notes
`research/proof-assembly/gst-auto-runs/2026-01-01-*.md`, owner `.lean`, `GLMProposed/GLMS37W25.lean`.

## Answer in one sentence
In this repository "conductor" is never the algebro-geometric moving construction (it is a
Dirichlet-character conductor, the conductor ideal of a normalization, a Chern-character numerator, or a branched pushout diagram), and the
owner's "moving" moves chart windows / topological chains, never cycles; the abstract MOVING LAW
(a detector reads the class, so moving inside a rational equivalence class preserves the reading and
can never turn a blind class into a read one) is formalised Mathlib-only, so a moving conductor on
arbitrary X pays the acceptance target only for classes that are already algebraic and already read.
Label: `REDUCED` (to the acceptance target of F1, i.e. to `ChartHodgeStatement`); abstract law
`ABSTRACT-LEAN-UNCHECKED`; the geometric moving lemma itself `OPEN` (absent from Mathlib and repo).

## Exact statements relied on (file:line, quoted)
- `GSTHodgeSingleHypothesisOrbitCore.lean:29-34` — the target `∀ p, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (BRIEF §2).
- `GSTStratificationGate.lean:115-118` — `ChartHodgeStatement V H p := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
- F1, `research/glm/january-closure/W-A-acceptance-reduction.md` — acceptance target `∀ α ∈ rationalHodgeSubspace, ∀ q : _ →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0` is equivalent to `ChartHodgeStatement V H p`.
- `GSTClassicalGenuineFamily.lean:246-248` — cycle-class "surjectivity onto the rational (p,p) classes is the Hodge conjecture".
- `GSTGeometricRealizationStage2.lean:33-35` — "Current Mathlib does not yet expose the complete classical Hodge/Chow/cycle-class stack needed to write that instantiation natively."
- `GSTOwnerOriginalGeometrySubspace.lean:522-523` — "Independent cardinal windows may move between completely different chart carriers and ports without altering the original-X read."
- `research/proof-assembly/gst-auto-runs/2026-01-01-0323-ist.md:12` — "Positive true moving-seam operation: w=t bar z, 0<t≤1 ... Genuine top chain boundary ∂W=Γ₁−H+V, preserving every closed period by a literal boundary on SAME X."
- `GSTNativeBranchedConductorPushout.lean:1-67` — the only module whose name says "conductor": `relation g e = ((0,e),-g e)`, `assembly g x = (x.1.1, g x.1.2 + x.2)`, `closed_seam_ambient_read_zero ... : q z = 0` (a pushout diagram in ℚ-vector spaces; listed as "research/archive" in `module-inventory.md:1084`).
- `research/proof-assembly/gst-fermat-distribution-source.md:147-150` — "conductor ℓ^j ... conductor sum" (Dirichlet characters); `GSTPairChannelWallsCertificate.lean:262` — "grade-2 conductor numerator".

## What "moving conductor" means here
`grep -i conductor` over DOT/owner notes: 57 hits, in three unrelated senses. (i) Dirichlet-character
conductors (Fermat transfer notes) and the "auxiliary-conductor menu" (`target-contract.md:724`).
(ii) DOT's *conductor ideal of a normalization*: "Nonnormal T needs actual conductor discrepancy: normalization Ṫ, conductor C, Ĉ=ν^-1 C, compact algebraic pushout gives H^{2a}(T)→H^{2a}(Ṫ)⊕H^{2a}(C)→..." (`gst-auto-runs/2026-01-01-0853-ist.md:35`; "conductor discrepancy transfer" `:91`) — a defect locus of a non-normal cover, used for a pushout in cohomology, not a moving construction. (iii) the module `GSTNativeBranchedConductorPushout`
(a homological-algebra pushout in ℚ-vector spaces: an "assembly" map whose kernel is the branched relation; its only
reading statement is the blindness receipt `q z = 0`). `grep -i moving` over `.lean`: the owner's
`read_moving_chart_windows` (`GSTOwnerOriginalGeometrySubspace.lean:526`) moves cardinal *windows*
between chart carriers; DOT's 03:23 "moving-seam" moves a real 2-tissue seam on `P¹×P¹`. None of these
moves an algebraic cycle inside a rational equivalence class (Chow's moving lemma), and no repo module
defines Chow groups or rational equivalence: "Chow" occurs only in names of hypothesis maps
(`chowBetti : K →ₗ[ℚ] H`, `jChow`, `qChow`, `chowGRR` of `GSTUniversalChowRetractToTarget.lean`, whose
header says "The source Hodge representatives need independent geometric proofs").

## Result
**Abstract setting.** ℚ-vector spaces `C` (cycles) and `F` (classes), `cl : C →ₗ[ℚ] F` (class map:
a cycle-class map or the passage to a rational equivalence class), `q : F →ₗ[ℚ] ℚ` (detector). A
*moving family* is `Z : T → C` with constant class `h : ∀ t, cl (Z t) = c`. Only linearity of `cl` is used.

1. `same_class_same_reading : cl z₀ = cl z₁ → q (cl z₀) = q (cl z₁)` — reading factors through the class.
2. (a) `moving_preserves_reading : (∀ t, cl (Z t) = c) → ∀ t, q (cl (Z t)) = q c` — proof `rw [h t]`.
   Hence `moving_read_iff : q (cl (Z t)) ≠ 0 ↔ q c ≠ 0`.
3. (b) `moving_cannot_create_visibility : q c = 0 → (∀ t, cl (Z t) = c) → ∀ t, q (cl (Z t)) = 0`;
   kernel form `moving_stays_in_kernel : c ∈ ker q → ∀ t, cl (Z t) ∈ ker q`.
4. (c) `moving_span_eq [Nonempty T] : Submodule.span ℚ (Set.range (fun t => cl (Z t))) = Submodule.span ℚ {c}`.
   **Caveat found:** the statement as issued is false for an empty parameter type (left side `⊥`, right
   side the line ℚ·c), so `Nonempty T` is a necessary hypothesis; `moving_span_of_empty [IsEmpty T]`
   proves the span is `⊥` in that case. Proof: the range equals `{c}` (each `cl (Z t) = c`; conversely
   `c = cl (Z t₀)` for any `t₀`), then rewrite.
5. `moving_pays_iff_original_paid [Nonempty T] : (∃ t, q (cl (Z t)) ≠ 0) ↔ q c ≠ 0`.
6. (d) `transverse_hit_needs_new_class (Transverse : C → Prop) : (∀ t, cl (Z t) = c) → Transverse (Z t) →
   q (cl (Z t)) ≠ 0 → q c ≠ 0` — proof `rw [← h t]; exact hit`; `Transverse` is an arbitrary support
   predicate (e.g. "meets a fixed subspace properly") and is never used: transversality is a property
   of the support, invisible to the detector. Corollary `transverse_family_stays_blind`.

**Status of D.25 — `REDUCED`.** A moving construction is, by definition, a family `Z` with
`∀ t, cl (Z t) = c`: it rearranges supports inside one rational equivalence class and creates no class.
By (b)/(d) it cannot turn a blind class (`q c = 0`) into a read one; by (a)/(5) a moved cycle is read
iff the original class is read. So a moving conductor pays the acceptance target `∃ Z, q (cl Z) ≠ 0`
for a target `(α, q)` exactly when `α = cl Z₀` for some already-existing cycle `Z₀` with `q α ≠ 0` —
i.e. only for classes that were already algebraic and already read. The moving step is therefore
reduced to the unchanged statement F1 (`≡ ChartHodgeStatement V H p`); it discharges nothing.

**Consequences for the swarm.** (i) Any D.25 "success" that, for arbitrary `X`, pays the acceptance
target for every `(α, q)` with `q α ≠ 0` is the chart Hodge statement by F1 — but (d) shows a moving
step cannot be the source of such a payment; the source must be a non-moving supply of a cycle
`Z₀` with `cl Z₀ = α`. (ii) What is genuinely geometric and unformalised: for a cycle `Z₀` and a
closed subspace `Y ⊂ X`, existence of a family with constant class whose member meets `Y` properly
(Chow's moving lemma), and the fact that rationally equivalent cycles have equal cycle class
(owner's G0-C, `classical-unimplemented`). Mathlib v4.33.0-rc2 has no Chow groups, no rational
equivalence of cycles and no moving lemma; nothing of the geometric content is formalised here or in
the repo beyond the abstract law above.

## Lean file
`GLMProposed/GLMS37W25.lean` (144 lines, `import Mathlib`, no repo imports, no `sorry`/`admit`/
`native_decide`/`axiom`/`opaque`). Theorems: `same_class_same_reading`, `moving_preserves_reading`,
`moving_read_iff`, `moving_cannot_create_visibility`, `moving_stays_in_kernel`, `moving_span_eq`,
`moving_span_of_empty`, `moving_pays_iff_original_paid`, `transverse_hit_needs_new_class`,
`transverse_family_stays_blind`; `#print axioms` for all ten (expected `propext`, `Classical.choice`,
`Quot.sound` at most). Mathlib identifiers all occur in owner `.lean` files (`Set.mem_range`,
`Set.mem_singleton_iff`, `Classical.arbitrary`, `Submodule.span_le`, `Set.range_subset_iff`,
`LinearMap.mem_ker`, `isEmptyElim`, `le_antisymm`, `bot_le`). Label: `ABSTRACT-LEAN-UNCHECKED`.

## Places that supply the wanted cycle under another name
- `GSTNativeBranchedConductorPushout.lean`, `closed_seam_ambient_read_zero` — concludes `q z = 0` (blindness), not a visible cycle.
- `GSTOwnerOriginalGeometrySubspace.lean:526-549` `read_moving_chart_windows` — moves windows; its conclusion `∃ y, cl y = target k d` rests on `PortChart` instances `P k` and `hw`, which already contain the source supply.
- `gst-auto-runs/2026-01-01-0323-ist.md:12` — a topological chain boundary `∂W = Γ₁−H+V` on `P¹×P¹`; not an algebraic codimension-p cycle on arbitrary X.
- `GSTClassicalHodgeRankFreeArsenalIrreducibility.lean:180-186`, `GSTClassicalHodgeCyclicSpectralGeneration.lean:335-352` — need a nonzero algebraic seed as hypothesis.
- `GSTNativeWorldtraceSourceReturn.lean:103-113` — from window witnesses `∀ k, ∃ Z d, cl Z = decode b (...)` concludes `∃ Z, cl Z = alpha`; "This file proves the arithmetic return, not the universal geometric supply of such witnesses" (`:15-16`).
- none found that supplies a q-visible cycle on arbitrary X.

## Slice audit (S25, 1812 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTNativeWorldtraceSourceReturn | 327 | 3-adic window arithmetic: `actual_source_of_native_worldtrace_windows` (:103), `native_trace_detects_of_precision` (:307) | no | `hwindow : ∀ k, ∃ Z d, cl Z = decode b (...)` (supply for every window) and pull/trace maps are hypotheses; "geometric realization is an independent input" |
| GSTClassicalHodgeFullArsenalIrreducibility | 315 | finite pure window `Fin N → ℚ`: arsenal-invariant nonzero rational subspace is ⊤; `full_arsenal_irreducibility_crown` (:278) | indirectly (input to the next two) | `S ≠ ⊥` hypothesis; `set_option maxHeartbeats 20000000`, `maxRecDepth 1000000`; pure linear algebra, no geometry |
| GSTClassicalHodgeSingleSheetCrown | 226 | `BigradedBettiHodgeStatement V H ↔ ∀ p i, IsEmpty (BasisAtomicSeparator V H p i)` (:202) | reformulation only | exact restatement; the nonexistence of a separator is the open part; `maxHeartbeats 10000000` |
| GSTClassicalHodgeCyclicSpectralGeneration | 379 | Lagrange interpolation: cyclic seed + observable with distinct eigenvalues; `weight_hodge_of_cyclic_spectral_generation` (:335) | conditional | needs a `ClassicalHodgeSpectralOperator` with surjective `basisIndex`, `atomic_stable`, and an algebraic cyclic seed — none constructed; `maxHeartbeats 10000000` |
| GSTClassicalHodgeExplicitArsenalGeneration | 319 | matrix units of `Fin N → ℚ` generated by projector/Lefschetz/Poincaré words (:289-306) | no | operator algebra on a fixed finite window; `maxHeartbeats 30000000`; no X-dependent content |
| GSTClassicalHodgeRankFreeArsenalIrreducibility | 246 | rank-free colimit: seed + arsenal stability ⇒ `AlgebraicHodgeSubspace = ⊤`; `bigradedBettiHodge_of_rankFree_arsenal` (:207) | conditional (cleanest sufficient condition in S25) | `hstable` (arsenal invariance of the cycle-class span, unproved) and `hseed` (a nonzero algebraic Hodge class per nontrivial weight — the Hodge supply); `maxHeartbeats 20000000` |

No S25 module mentions `Krylov`, `IsKrylovCyclic` or `RealizedCorrespondence`; none contains `sorry`.

## Repair notes
None assigned.

## What remains
1. `∀ V : SmoothProjectiveComplexScheme, ∀ H : HodgeBigradedBettiData V, ∀ p : ℕ, ∀ α ∈ rationalHodgeSubspace (H.hodgeBigrading p), ∀ q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ, q α ≠ 0 → ∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0` — `OPEN`; by F1 equivalent to `ChartHodgeStatement V H p`; a moving step cannot supply it (theorem (d)).
2. Geometric moving lemma (unformalised): for every `Z₀ : codimensionCycles X p` and closed `Y ⊂ X` there are `T`, `Z : T → codimensionCycles X p`, `t₀ : T` with `∀ t, H.cycleClass p (Z t) = H.cycleClass p Z₀` and `Z t₀` meeting `Y` properly — `OPEN`, no Chow groups in Mathlib v4.33.0-rc2.
3. `GLMS37W25.lean` has never been compiled; CI matrix `verify-glm-proposed-mathlib` must confirm it.
