/-
Copyright 2026. The HC-PROOF campaign. All rights reserved.

# R6-B18 — THE D-FOLD COMPOSITION ESCAPE (Task 4, the depth-indexed generalization)

**Strike R6-B18 of the GST Hodge campaign.**  ROUND-5 Task 4, verbatim order
(research/proof-assembly/ROUND5-DIRECTIVE.md):

> "Investigate whether this mechanism generalizes through the owner's D-FOLD
> RECURSION and GRAPH-NAVIGATION LAWS."

The mechanism: R6-B17's realized composed operator `P₁ ∘ S ∘ P₀ = E₁₀`
(GSTRulingProjectorsRealized.lean, strike-drops) — a depth-3 composed word of
pairing letters.  The question: does the composition mechanism survive the
owner's own D-fold recursion — at EVERY recursion depth, or only at depth 2/3?

**THE ANSWER (this module's kill): the mechanism generalizes to EVERY depth,
with a budget.**  The owner's D-fold recursion
`W_{n+1} = N_n W_n + W_{n-1} + B_n` (`GSTPersistentDFoldCore.Program.response`,
GSTPersistentDFoldCore.lean:184-190) is a WORD RECURSION with a LABEL BUDGET:

* **THE LIVE CUTOFF** (the owner's idiom): at recursion depth `n` the response
  wave reads ONLY the schedule's first `n` letters — every word letter `sₖ`
  and every birth `sⱼ` that carries the wave has `k < n`, `j < n`.
* **THE LABEL BUDGET**: the word applied to the birth at step `j` has length
  `w` with `w.length + j + 1 ≤ n` — older births earn longer words, and the
  TOTAL budget (word length + birth index) is capped by the depth.
* **THE DEPTH LAW** (`response_mem_prefixBoundedWordSpan`): at EVERY depth
  `n`, both memory components of the response lie in the depth-`n`
  prefix-bounded composed-word span — by induction through the owner's own
  recursion law (the same `| zero / | succ n ih` + `constructor` +
  bookkeeping-by-omega induction structure as the kernel-green engine
  GSTRecursiveDFoldSource, whose `recursive_source_existence` threads step
  counts where this law threads word budgets: GSTRecursiveDFoldSource.lean:140-154).
* **THE PAIRING LAW** (`pairProgram_response_mem_prefixBounded`): the
  depth-`d` analogue of the anchor's `pairProgram_response_mem` — at every
  depth `d`, the pairing-carried D-fold program's response wave is a rational
  combination of composed pair-words applied to births, with the same cutoff
  and budget; and the class of the wave is the SAME combination read on the
  Betti side (the graph-navigation shadow
  `pairProgram_responseClass_mem_prefixBounded` — the depth-indexed twin of
  the anchor's `pairWord_natural` square `Route.canonical_square`,
  GSTCardinalConnectedNavigation.lean:71).
* **THE ESCAPE VERDICT** (`fold_escape_verdict`): the anchor's §5 receipt —
  the sandwich `word F [0,1,2] = foldLetter` (GSTCompositionDFoldGeneralization
  §5, the corpus's own `offdiag_sandwich`) — is a DEPTH-3 escape that
  PERSISTS: the fold letter is OUTSIDE the depth-1 letter span
  (`foldLetter_not_mem_diagSwap_span`, GSTQuadricSupplyDischarge.lean:113, the
  Round-4 span obstruction), yet INSIDE the composed-word span at EVERY depth
  `d ≥ 3`; while at an ECS chart the successor fold is in NO composed-word
  span of ANY depth (the anchor's §4 verdict, depth-sliced).  The escape
  lives exactly at the composed depths, and the corpus fold operator is the
  fold letter at rank two (`fold_two_eq`, GSTQuadricSupplyDischarge.lean:89) —
  the R6-B17 mechanism, iterated without decay.
* **THE S1 RETURN AT EVERY DEPTH** (`boundedHodgeWordSpan_le_supplySpan`):
  every depth's bounded Hodge-letter word span crosses back into the
  terminal weapon's single supply span under the named seam
  `PairwiseCompositeRealized` (the anchor's §3 word theorem, depth-sliced) —
  the depth-indexed words never leave the supply chain.

## The R6-B17 iteration (the mechanism this module iterates)

`rulingComposite_is_composedWord`: R6-B17's composed operator
`CycleClassOperatorPair.comp (CycleClassOperatorPair.comp P₁ S) P₀` IS the
anchor's depth-3 `composedWord` of the letter triple `![P₁, S, P₀]` — by
refl.  The D-fold generalization runs this exact composite at every schedule
position and every depth: §0's budget law shows the recursion re-assembles
such words (with controlled length) into the waves, §2 shows the depth-3
sandwich letter is captured at every depth ≥ 3, and §4 shows each captured
word returns to a single realized letter under the S1 seam.

## The anchor seam (carried openly)

The anchor module GSTCompositionDFoldGeneralization rides the incoming push
with a latent elaboration defect in `response_mem_composedWordSpan`: its
statement orders the conjunction WAVE ∧ MEMORY (lean lines 206-207) while
its succ-case uses the components as MEMORY ∧ WAVE (lines 215, 217: closure
on `ih.2`, memory-add on `ih.1`, and `exact ih.2` for the `.1`-goal) — and
its `rw [map_add]` in `composedWordSpan_comp_nativeFold`'s add-case cannot
fire on a raw `LinearMap.comp` application.  One-line repair: swap the
conjunction to `.1 ∈ composedWordSpan P ∧ .2 ∈ composedWordSpan P` (all
downstream `.2`-selections at lines 354, 400 then select the WAVE, as the
proofs intend), and close the closure's add/smul cases through a bundled
linear map.  THIS MODULE NEEDS NEITHER THEOREM: its depth law is
self-derived (§0) with a `preCompEnd` bundled-map closure (the twin of the
anchor's own `postComp` construction) so every `map_add`/`map_smul` fires;
the repair is recorded here for the Front.

## Honesty ledger

* The depth law, the pairing law, the class law, the span inclusions, the
  ECS verdict and the S1 return are UNCONDITIONAL at the letters.
* No total geometric `comp` is constructed or assumed; composite geometry
  enters only through the named seam `PairwiseCompositeRealized` (§4) — the
  corpus's own hypothesis, carried openly, never discharged here.
* The projector/carrier gates behind the realized ruling letters remain
  R6-B17's named inputs; this module iterates the composite at the pairing
  algebra only.
* No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/
import Mathlib
import GSTPersistentDFold
import GSTCompositionDFoldGeneralization

set_option maxHeartbeats 4000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTCorrespondenceComp GSTQuadricSupplyDischarge GSTQuadricCompositionSupply
open GSTFiniteLineShiftSupply GSTPersistentHilbertReturn
open GSTCompositionDFoldGeneralization

namespace GSTCompositionDFoldEscape

universe u v w x

/-! ## §0 The depth-bounded prefix word span (abstract engine) -/

section DepthWord

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

/-- **PRE-COMPOSITION AS A BUNDLED LINEAR MAP** — the twin of the anchor's
`postComp` (GSTCompositionDFoldGeneralization.lean:360-373): left composition
by a fold letter, bundled so every `map_add`/`map_smul`/`map_zero` fires on
the packet-map space. -/
def preCompEnd {I : Type*} (N : Module.End ℚ A) :
    (GSTPersistentDFold.Sigma I →ₗ[ℚ] A) →ₗ[ℚ] (GSTPersistentDFold.Sigma I →ₗ[ℚ] A) where
  toFun x := N.comp x
  map_add' := by
    intro x y
    show N.comp (x + y) = N.comp x + N.comp y
    ext s
    simp
  map_smul' := by
    intro q x
    show N.comp (q • x) = q • N.comp x
    ext s
    simp

theorem preCompEnd_apply {I : Type*} (N : Module.End ℚ A)
    (x : GSTPersistentDFold.Sigma I →ₗ[ℚ] A) : preCompEnd N x = N.comp x := rfl

/-- **THE DEPTH-`n` PREFIX-BOUNDED COMPOSED-WORD SPAN.**  The rational span of
the composed fold words applied to births, where at recursion depth `n`:

* every word letter `schedule k` carries `k < n` (the LIVE CUTOFF: the wave
  never reads beyond its own depth);
* the birth `schedule j` carries `j < n`;
* `w.length + j + 1 ≤ n` (the LABEL BUDGET: word length plus birth index is
  capped by the depth).

This is the depth-indexed refinement of the anchor's `composedWordSpan`
(every depth's span sits inside it, `prefixBoundedWordSpan_le_composedWordSpan`). -/
def prefixBoundedWordSpan (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (n : ℕ) :
    Submodule ℚ (GSTPersistentDFold.Sigma I →ₗ[ℚ] A) :=
  Submodule.span ℚ {x | ∃ (w : List ℕ) (j : ℕ),
    (∀ k ∈ w, k < n) ∧ w.length + j + 1 ≤ n ∧
      x = (foldWord P (w.map schedule)).comp (P.birth (schedule j))}

/-- **DEPTH MONOTONICITY (membership form).**  A wave carried at depth `m`
is carried at every deeper depth: the cutoff and budget only weaken.  The
proof is the corpus's own `span_le.mpr`-application idiom
(pinned: RingTheory_Ideal_Basic.lean:175). -/
theorem prefixBoundedWordSpan_mem_mono (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) {m n : ℕ} (hle : m ≤ n)
    {x : GSTPersistentDFold.Sigma I →ₗ[ℚ] A}
    (hx : x ∈ prefixBoundedWordSpan P schedule m) :
    x ∈ prefixBoundedWordSpan P schedule n := by
  refine Submodule.span_le.mpr ?_ hx
  rintro y ⟨w, j, hw, hlen, rfl⟩
  exact Submodule.subset_span ⟨w, j, fun k hk => by have := hw k hk; omega,
    by have := hlen; omega, rfl⟩

/-- **THE SCHEDULED LETTER PREPENDS (the budget step).**  Left composition by
the depth-`n` scheduled fold letter maps the depth-`n` span into the
depth-`(n+1)` span: the new letter sits at the cutoff `n < n+1` and costs one
unit of budget (`length + 1`).  Bundled through `preCompEnd` so every
`span_induction` case closes by `map_add`/`map_smul`/`map_zero`. -/
theorem prefixBoundedWordSpan_preComp (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (n : ℕ) {x : GSTPersistentDFold.Sigma I →ₗ[ℚ] A}
    (hx : x ∈ prefixBoundedWordSpan P schedule n) :
    preCompEnd (P.nativeFold (schedule n)) x ∈
      prefixBoundedWordSpan P schedule (n + 1) := by
  unfold prefixBoundedWordSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, j, hw, hlen, rfl⟩ := hy
    refine Submodule.subset_span ⟨(n :: w : List ℕ), j, ?_, ?_, rfl⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · have := hw k hk
        omega
    · simp only [List.length_cons]
      omega
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx

/-- **THE DEPTH LAW — THE KILL (abstract, unconditional).**  At EVERY
recursion depth `n`, the owner's D-fold recursion generates the response from
composed words within the depth's own cutoff and budget: the current wave
`.2` and the memory wave `.1` both lie in the depth-`n` prefix-bounded span.
The induction threads the word budget through the owner's own recursion law
`response (n+1) = ((response n).2, N_n ∘ (response n).2 + (response n).1 +
birth (schedule n))` — the twin of the kernel-green engine's bookkeeping
induction (GSTRecursiveDFoldSource.lean:140-154). -/
theorem response_mem_prefixBoundedWordSpan (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (n : ℕ) :
    (P.response schedule n).2 ∈ prefixBoundedWordSpan P schedule n ∧
      (P.response schedule n).1 ∈ prefixBoundedWordSpan P schedule n := by
  induction n with
  | zero => constructor <;> exact Submodule.zero_mem _
  | succ n ih =>
    constructor
    · show (P.nativeFold (schedule n)).comp (P.response schedule n).2 +
          (P.response schedule n).1 + P.birth (schedule n) ∈
          prefixBoundedWordSpan P schedule (n + 1)
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (prefixBoundedWordSpan_preComp P schedule n ih.1)
          (prefixBoundedWordSpan_mem_mono P schedule (by omega) ih.2))
        (Submodule.subset_span ⟨[], n,
          by simp, by simp, rfl⟩)
    · exact prefixBoundedWordSpan_mem_mono P schedule (by omega) ih.1

/-- The depth-indexed law refines the anchor's unbounded composed-word law:
every depth's span sits inside the anchor's `composedWordSpan` (the ⊤-budget
slice). -/
theorem prefixBoundedWordSpan_le_composedWordSpan (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (n : ℕ) :
    prefixBoundedWordSpan P schedule n ≤ composedWordSpan P := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, j, _, _, rfl⟩
  exact Submodule.subset_span ⟨(w.map schedule, schedule j), rfl⟩

end DepthWord

/-! ## §1 The pairing level (the depth-`d` analogue of `pairProgram_response_mem`) -/

section Pairing

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
  {I : Type u} {D : Type v}

/-- **THE DEPTH-`n` PREFIX-BOUNDED PAIR-WORD SPAN (native side).**  Composed
pair-words of the chart's pairing letters applied to the program's births,
under the depth-`n` cutoff and label budget. -/
def prefixPairWordSpan (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    Submodule ℚ (GSTPersistentDFold.Sigma I →ₗ[ℚ] codimensionCycles V.X p) :=
  Submodule.span ℚ {x | ∃ (w : List ℕ) (j : ℕ),
    (∀ k ∈ w, k < n) ∧ w.length + j + 1 ≤ n ∧
      x = ((composedWord pairs (w.map schedule)).cycleOperator).comp
        ((pairProgram H p I D pairs sources).birth (schedule j))}

/-- **THE COMPOSED-WORD LAW AT THE PAIRING LEVEL, DEPTH-INDEXED — the depth-`d`
analogue of the anchor's `pairProgram_response_mem`.**  At every recursion
depth `d` the composed pair-words of the chart's letters generate the
response wave, with the live cutoff and the label budget of the recursion
depth.  Unconditional in the letters. -/
theorem pairProgram_response_mem_prefixBounded (H : HodgeBigradedBettiData V) (p : ℕ)
    (I D : Type*) (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    ((pairProgram H p I D pairs sources).response schedule n).2 ∈
      prefixPairWordSpan H p I D pairs sources schedule n := by
  refine Submodule.span_le.mpr ?_
    ((response_mem_prefixBoundedWordSpan (pairProgram H p I D pairs sources) schedule n).1)
  rintro x ⟨w, j, hw, hlen, rfl⟩
  rw [pairProgram_foldWord]
  exact Submodule.subset_span ⟨w, j, hw, hlen, rfl⟩

/-- The depth-indexed law refines the anchor's unbounded pairing law. -/
theorem prefixPairWordSpan_le_pairWordSpan (H : HodgeBigradedBettiData V) (p : ℕ)
    (I D : Type*) (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    prefixPairWordSpan H p I D pairs sources schedule n ≤
      pairWordSpan H p I D pairs sources := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, j, _, _, rfl⟩
  exact Submodule.subset_span ⟨(w.map schedule, schedule j), rfl⟩

/-- **THE DEPTH-`n` PREFIX-BOUNDED PAIR-WORD CLASS SPAN (Betti side).** -/
def prefixPairWordClassSpan (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    Submodule ℚ (GSTPersistentDFold.Sigma I →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)) :=
  Submodule.span ℚ {x | ∃ (w : List ℕ) (j : ℕ),
    (∀ k ∈ w, k < n) ∧ w.length + j + 1 ≤ n ∧
      x = ((composedWord pairs (w.map schedule)).cohomologyOperator).comp
        ((pairProgram H p I D pairs sources).bettiBirth (schedule j))}

/-- **THE PAIRING LAW, DEPTH-INDEXED — the graph-navigation shadow.**  The
class of the response wave at depth `d` is the SAME rational combination of
the SAME depth-bounded composed pair-words read on the Betti side: each
composed word of pairs IS a pair (`CycleClassOperatorPair.comp` iterated),
so its square commutes with the cycle class — the single-chart shadow of
`Route.canonical_square` (GSTCardinalConnectedNavigation.lean:71), holding
at EVERY depth, with the depth's own cutoff and budget. -/
theorem pairProgram_responseClass_mem_prefixBounded (H : HodgeBigradedBettiData V) (p : ℕ)
    (I D : Type*) (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    (pairProgram H p I D pairs sources).responseClass schedule n ∈
      prefixPairWordClassSpan H p I D pairs sources schedule n := by
  have h := (response_mem_prefixBoundedWordSpan
    (pairProgram H p I D pairs sources) schedule n).1
  unfold prefixBoundedWordSpan at h
  show postComp (H.cycleClass p) ((pairProgram H p I D pairs sources).response schedule n).2 ∈ _
  generalize (pairProgram H p I D pairs sources).response schedule n = u at h ⊢
  generalize u.2 = x at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, j, hw, hlen, rfl⟩ := hy
    rw [pairProgram_foldWord]
    show ((H.cycleClass p).comp (composedWord pairs (w.map schedule)).cycleOperator).comp
        ((pairProgram H p I D pairs sources).birth (schedule j)) ∈ _
    rw [(composedWord pairs (w.map schedule)).cycleClass_natural]
    exact Submodule.subset_span ⟨w, j, hw, hlen, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx

/-- The depth-indexed class law refines the anchor's unbounded class law. -/
theorem prefixPairWordClassSpan_le_pairWordClassSpan (H : HodgeBigradedBettiData V) (p : ℕ)
    (I D : Type*) (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    prefixPairWordClassSpan H p I D pairs sources schedule n ≤
      pairWordClassSpan H p I D pairs sources := by
  apply Submodule.span_le.mpr
  rintro x ⟨w, j, _, _, rfl⟩
  exact Submodule.subset_span ⟨(w.map schedule, schedule j), rfl⟩

end Pairing

/-! ## §2 The escape verdict at the letter level (all depths) -/

section Escape

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE DEPTH-`d` COMPOSED-LETTER WORD SPAN.**  The rational span of the
words of a letter family of length at most `d` — the endomorphism-level
carrier of the depth-indexed escape. -/
def endWordSpan {ι : Type*} (F : ι → Module.End ℚ B) (d : ℕ) :
    Submodule ℚ (Module.End ℚ B) :=
  Submodule.span ℚ {L | ∃ w : List ι, w.length ≤ d ∧ L = word F w}

/-- **THE DEPTH-3 CAPTURE.**  At the sandwich letters
`F 0 = E₁₁, F 1 = S, F 2 = E₀₀` the fold letter `E₁₀` IS the depth-3 composed
word (the anchor's `sandwich_word`, the corpus's `offdiag_sandwich`): the
composed words REACH the fold at depth 3. -/
theorem foldLetter_mem_endWordSpan (b : Module.Basis (Fin 2) ℚ B)
    (F : Fin 3 → Module.End ℚ B) (h0 : F 0 = diagLetter b 1) (h1 : F 1 = swapLetter b)
    (h2 : F 2 = diagLetter b 0) :
    foldLetter b ∈ endWordSpan F 3 :=
  Submodule.subset_span ⟨[0, 1, 2], by decide, (sandwich_word b F h0 h1 h2).symm⟩

/-- **THE CAPTURE PERSISTS AT EVERY DEPTH ≥ 3.**  The depth-3 escape never
decays: the fold letter sits inside the composed-word span at every deeper
depth. -/
theorem foldLetter_mem_endWordSpan_of_le (b : Module.Basis (Fin 2) ℚ B)
    (F : Fin 3 → Module.End ℚ B) (h0 : F 0 = diagLetter b 1) (h1 : F 1 = swapLetter b)
    (h2 : F 2 = diagLetter b 0) {d : ℕ} (hle : 3 ≤ d) :
    foldLetter b ∈ endWordSpan F d := by
  have h3 := foldLetter_mem_endWordSpan b F h0 h1 h2
  refine Submodule.span_le.mpr ?_ h3
  rintro L ⟨w, hwle, rfl⟩
  exact Submodule.subset_span ⟨w, by omega, rfl⟩

/-- **THE ECS DEATH AT EVERY DEPTH.**  At an equal-column-sum letter family
the successor fold lies in NO composed-word span of ANY depth — the
composition route is dead at all depths at an ECS chart (the anchor's §4
verdict, depth-sliced). -/
theorem successorFold_not_mem_endWordSpan_of_isEcs {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n + 1)) ℚ B) {ι : Type*} (F : ι → Module.End ℚ B)
    (hF : ∀ i, IsECS b (F i)) (d : ℕ) :
    successorFold n b b.coord ∉ endWordSpan F d := by
  intro hmem
  have h2 : successorFold n b b.coord ∈ Submodule.span ℚ (Set.range (word F)) := by
    refine Submodule.span_le.mpr ?_ hmem
    rintro L ⟨w, _, rfl⟩
    exact Submodule.subset_span ⟨w, rfl⟩
  exact fold_not_mem_wordSpan_of_isEcs hn b F hF h2

/-- **THE D-FOLD ESCAPE VERDICT.**  The fold letter `E₁₀` — the corpus
successor fold at rank two (`fold_two_eq`) — is OUTSIDE the depth-1 letter
span of the three ruling letters (`foldLetter_not_mem_diagSwap_span`, the
Round-4 span obstruction) and INSIDE the composed-word span at EVERY depth
`d ≥ 3`: the R6-B17 sandwich mechanism escapes the single-letter span
exactly through the composed depths, and the escape persists without decay. -/
theorem fold_escape_verdict (b : Module.Basis (Fin 2) ℚ B) (F : Fin 3 → Module.End ℚ B)
    (h0 : F 0 = diagLetter b 1) (h1 : F 1 = swapLetter b) (h2 : F 2 = diagLetter b 0) :
    foldLetter b ∉ Submodule.span ℚ (Set.range
      (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B)) ∧
      ∀ d : ℕ, 3 ≤ d → foldLetter b ∈ endWordSpan F d :=
  ⟨foldLetter_not_mem_diagSwap_span b,
    fun d hle => foldLetter_mem_endWordSpan_of_le b F h0 h1 h2 hle⟩

/-- **THE TERMINAL-WEAPON SPELLING: the depth-1 death.**  The corpus successor
fold at rank two — the operator the terminal weapon
`GSTHypothesis_of_prime_recurrent_capacity` consumes — is outside the
single-letter span of the three ruling letters. -/
theorem successorFold_not_mem_letterSpan (b : Module.Basis (Fin 2) ℚ B) :
    successorFold 1 b b.coord ∉ Submodule.span ℚ (Set.range
      (![diagLetter b 0, diagLetter b 1, swapLetter b] : Fin 3 → Module.End ℚ B)) := by
  rw [fold_two_eq b]
  exact foldLetter_not_mem_diagSwap_span b

/-- **THE TERMINAL-WEAPON SPELLING: the depth-≥3 capture.**  The corpus
successor fold at rank two is inside the composed-word span at every depth
`d ≥ 3` at the sandwich letters. -/
theorem successorFold_mem_endWordSpan_of_le (b : Module.Basis (Fin 2) ℚ B)
    (F : Fin 3 → Module.End ℚ B) (h0 : F 0 = diagLetter b 1) (h1 : F 1 = swapLetter b)
    (h2 : F 2 = diagLetter b 0) {d : ℕ} (hle : 3 ≤ d) :
    successorFold 1 b b.coord ∈ endWordSpan F d := by
  rw [fold_two_eq b]
  exact foldLetter_mem_endWordSpan_of_le b F h0 h1 h2 hle

end Escape

/-! ## §3 The R6-B17 iteration: the composite IS a depth-3 composed word -/

section Iteration

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- **R6-B17'S COMPOSED OPERATOR IS THE DEPTH-3 COMPOSED WORD.**  The pairing
algebra's `CycleClassOperatorPair.comp (CycleClassOperatorPair.comp P₁ S) P₀`
(the mechanism R6-B17 realized from the ruling gates,
GSTRulingProjectorsRealized.lean §4) IS the anchor's `composedWord` of the
letter triple `![P₁, S, P₀]` at the word `[0, 1, 2]` — by rfl.  The D-fold
generalization iterates THIS composite at every schedule position and every
depth: the budget law of §0 re-assembles such words into the waves, and the
capture verdict of §2 shows the depth-3 sandwich letter is inside the word
span at every depth ≥ 3. -/
theorem rulingComposite_is_composedWord (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (P₁ S P₀ : CycleClassOperatorPair V H p) :
    composedWord (fun i : Fin 3 =>
        (![P₁, S, P₀] : Fin 3 → CycleClassOperatorPair V H p) i) [0, 1, 2] =
      CycleClassOperatorPair.comp (CycleClassOperatorPair.comp P₁ S) P₀ := by
  rfl

end Iteration

/-! ## §4 The S1 return at every depth (the supply chain never leaves) -/

section Supply

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- **THE DEPTH-`d` HODGE-LETTER WORD SPAN.**  The composed-word closure of the
chart's Hodge-compatible realized letters, sliced at word length ≤ `d`. -/
def boundedHodgeWordSpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (d : ℕ) :
    Submodule ℚ (Module.End ℚ (ClassicalHodgeFiber V H p)) :=
  Submodule.span ℚ {L | ∃ W : List (HodgeLetter V H p), W.length ≤ d ∧
    L = hodgeLetterWord V H p W}

/-- Every depth's bounded word span sits inside the anchor's all-depth word
supply span. -/
theorem boundedHodgeWordSpan_le_wordSupplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (d : ℕ) :
    boundedHodgeWordSpan V H p d ≤ WordSupplySpan V H p := by
  apply Submodule.span_le.mpr
  rintro L ⟨W, _, rfl⟩
  exact Submodule.subset_span ⟨W, rfl⟩

/-- **THE S1 RETURN AT EVERY DEPTH.**  Under the corpus's named seam
`PairwiseCompositeRealized` every depth's bounded composed-word span crosses
back into the terminal weapon's SINGLE supply span — every word of every
depth is ONE composite letter (the anchor's §3 word theorem, depth-sliced):
the depth-indexed generation never leaves the supply chain consumed at
TGR:393. -/
theorem boundedHodgeWordSpan_le_supplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (h : PairwiseCompositeRealized V H p)
    (d : ℕ) :
    boundedHodgeWordSpan V H p d ≤ SupplySpan V H p :=
  (boundedHodgeWordSpan_le_wordSupplySpan V H p d).trans
    (wordSupplySpan_le_supplySpan V H p h)

end Supply

end GSTCompositionDFoldEscape

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check @GSTCompositionDFoldEscape.preCompEnd
#check @GSTCompositionDFoldEscape.preCompEnd_apply
#check @GSTCompositionDFoldEscape.prefixBoundedWordSpan
#check @GSTCompositionDFoldEscape.prefixBoundedWordSpan_mem_mono
#check @GSTCompositionDFoldEscape.prefixBoundedWordSpan_preComp
#check @GSTCompositionDFoldEscape.response_mem_prefixBoundedWordSpan
#check @GSTCompositionDFoldEscape.prefixBoundedWordSpan_le_composedWordSpan
#check @GSTCompositionDFoldEscape.prefixPairWordSpan
#check @GSTCompositionDFoldEscape.pairProgram_response_mem_prefixBounded
#check @GSTCompositionDFoldEscape.prefixPairWordSpan_le_pairWordSpan
#check @GSTCompositionDFoldEscape.prefixPairWordClassSpan
#check @GSTCompositionDFoldEscape.pairProgram_responseClass_mem_prefixBounded
#check @GSTCompositionDFoldEscape.prefixPairWordClassSpan_le_pairWordClassSpan
#check @GSTCompositionDFoldEscape.endWordSpan
#check @GSTCompositionDFoldEscape.foldLetter_mem_endWordSpan
#check @GSTCompositionDFoldEscape.foldLetter_mem_endWordSpan_of_le
#check @GSTCompositionDFoldEscape.successorFold_not_mem_endWordSpan_of_isEcs
#check @GSTCompositionDFoldEscape.fold_escape_verdict
#check @GSTCompositionDFoldEscape.successorFold_not_mem_letterSpan
#check @GSTCompositionDFoldEscape.successorFold_mem_endWordSpan_of_le
#check @GSTCompositionDFoldEscape.rulingComposite_is_composedWord
#check @GSTCompositionDFoldEscape.boundedHodgeWordSpan
#check @GSTCompositionDFoldEscape.boundedHodgeWordSpan_le_wordSupplySpan
#check @GSTCompositionDFoldEscape.boundedHodgeWordSpan_le_supplySpan

#print axioms GSTCompositionDFoldEscape.preCompEnd
#print axioms GSTCompositionDFoldEscape.preCompEnd_apply
#print axioms GSTCompositionDFoldEscape.prefixBoundedWordSpan
#print axioms GSTCompositionDFoldEscape.prefixBoundedWordSpan_mem_mono
#print axioms GSTCompositionDFoldEscape.prefixBoundedWordSpan_preComp
#print axioms GSTCompositionDFoldEscape.response_mem_prefixBoundedWordSpan
#print axioms GSTCompositionDFoldEscape.prefixBoundedWordSpan_le_composedWordSpan
#print axioms GSTCompositionDFoldEscape.prefixPairWordSpan
#print axioms GSTCompositionDFoldEscape.pairProgram_response_mem_prefixBounded
#print axioms GSTCompositionDFoldEscape.prefixPairWordSpan_le_pairWordSpan
#print axioms GSTCompositionDFoldEscape.prefixPairWordClassSpan
#print axioms GSTCompositionDFoldEscape.pairProgram_responseClass_mem_prefixBounded
#print axioms GSTCompositionDFoldEscape.prefixPairWordClassSpan_le_pairWordClassSpan
#print axioms GSTCompositionDFoldEscape.endWordSpan
#print axioms GSTCompositionDFoldEscape.foldLetter_mem_endWordSpan
#print axioms GSTCompositionDFoldEscape.foldLetter_mem_endWordSpan_of_le
#print axioms GSTCompositionDFoldEscape.successorFold_not_mem_endWordSpan_of_isEcs
#print axioms GSTCompositionDFoldEscape.fold_escape_verdict
#print axioms GSTCompositionDFoldEscape.successorFold_not_mem_letterSpan
#print axioms GSTCompositionDFoldEscape.successorFold_mem_endWordSpan_of_le
#print axioms GSTCompositionDFoldEscape.rulingComposite_is_composedWord
#print axioms GSTCompositionDFoldEscape.boundedHodgeWordSpan
#print axioms GSTCompositionDFoldEscape.boundedHodgeWordSpan_le_wordSupplySpan
#print axioms GSTCompositionDFoldEscape.boundedHodgeWordSpan_le_supplySpan

end -- noncomputable section

/-! ## STRIKE STATUS (R6-B18)

THE KILL: the composition mechanism generalizes through the owner's D-fold
recursion at EVERY depth, with a budget.  The depth law
(`response_mem_prefixBoundedWordSpan`) proves — by induction through the
owner's own recursion law — that at recursion depth `n` both memory
components of the response wave are rational combinations of composed fold
words applied to births, where every word letter and every birth lies
strictly below the depth's live cutoff and the word length plus birth index
stays under the depth's label budget.  The pairing level
(`pairProgram_response_mem_prefixBounded`) lands the depth-`d` analogue of
the anchor's `pairProgram_response_mem`, and the class law
(`pairProgram_responseClass_mem_prefixBounded`) lands the graph-navigation
shadow: composed words of pairs are pairs at every depth, so the wave's
class is the same combination on the Betti side.  The escape verdict
(`fold_escape_verdict`) iterates R6-B17's sandwich: the fold letter is dead
at the depth-1 letter span, captured at depth 3, and the capture persists at
every depth ≥ 3 — while at ECS charts the successor fold is dead at every
depth.  The S1 return (`boundedHodgeWordSpan_le_supplySpan`) wires every
depth's word span back into the terminal weapon's single supply span under
the named seam.

THE SEAMS (carried openly): the anchor module's own ∧-order defect (one-line
repair recorded above); the S1 seam `PairwiseCompositeRealized` (§4, the
corpus's named geometric input, carried as a hypothesis, never discharged
here); R6-B17's projector/composite gates (untouched — the iteration runs at
the pairing algebra); the sharper birth-filtration refinement (words acting
on a birth use only letters born strictly later — true of the recursion, not
spelled in the span's constraints).  No `sorry`, no new axioms, no
`native_decide`; the CI lane owns the kernel check (repo law). -/
