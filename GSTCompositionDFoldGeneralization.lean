/-
Copyright 2026. The HC-PROOF campaign. All rights reserved.

# W5-I — THE D-FOLD COMPOSITION GENERALIZATION (Task 4, re-armed at the PAIRING level)

**Strike W5-I of the GST Hodge campaign (audit Round 5, Task 4, re-fire).**
The audit W4-I bar (§2.6) for this target is two load-bearing walls:

* **THE REFUTED GEOMETRIC COMP** (GSTCorrespondenceComp.lean header): no TOTAL
  `comp : FiniteClosedCorrespondence → FiniteClosedCorrespondence →
  FiniteClosedCorrespondence` exists (the elliptic-curve translation
  counterexample: the fiber-product carrier maps two-to-one over general points
  of the composite relation — never a closed immersion).  The composite geometry
  enters ONLY as a hypothesis (`RealizedFiniteClosedCorrespondence.comp R T K hK`,
  `PairwiseCompositeRealized`).
* **THE ECS OBSTRUCTION** (GSTFiniteLineShiftSupply.lean §3): equal-column-sum
  operators are a ℚ-SUBALGEBRA of `Module.End`; the fold is not ECS; so the fold
  lies in NO span of compositions of ECS letters.

This module lands the generalization that respects BOTH walls: the D-fold
recursion's waves are COMPOSED WORDS of the chart's PAIRING LETTERS applied to
births — `CycleClassOperatorPair.comp` words (the corpus's own pairing-level
product, GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243), never a
geometric composite — and the return from words to single letters is exactly the
S1 seam (`PairwiseCompositeRealized`), while at ECS charts no word-span of any
depth contains the fold.

## THE LAW (pairing level, unconditional — the geometry is hypothesis-carried by the letters)

Let `(V, H, p)` be a chart, `I` a source index, `D` a fold index, and

* `pairs : D → CycleClassOperatorPair V H p` — a family of PAIRING LETTERS: each
  letter is an exact native/Betti square (`cycleClass_natural`), i.e. the only
  geometry this module consumes is the geometry already packaged inside a letter
  (a realized correspondence, a realized word, or any hypothesis-carried pair);
* `sources : D → I → codimensionCycles V.X p` — arbitrary native source letters.

The pairing-carried D-fold program `pairProgram H p I D pairs sources`
(naturality = the letters' own squares; it IS the corpus's `originalXProgram` at
the letters `realizedWordPair (words d)`, `pairProgram_eq_originalXProgram`, `rfl`)
has, for EVERY schedule and EVERY depth `n`:

1. **THE COMPOSED-WORD LAW** (`pairProgram_response_mem`): the response wave
   `(response schedule n).2` lies in the span of the composed pair-words applied to
   births — `((composedWord pairs w).cycleOperator) ∘ birth d` over all words
   `w : List D` and letters `d : D`.
2. **THE PAIRING LAW** (`pairProgram_responseClass_mem`, `pairWord_natural`): the
   wave's cycle class is the SAME combination with every word read on the Betti
   side — `((composedWord pairs w).cohomologyOperator) ∘ bettiBirth d` — because a
   composed word of pairs IS a pair (`CycleClassOperatorPair.comp`, the single-chart
   shadow of the navigation law `Route.canonical_square`,
   GSTCardinalConnectedNavigation.lean:71).
3. **THE TERMINAL READING** (`pairProgram_responseClass_terminal_mem`, and the
   abstract `response_terminal_mem`): the class of every terminal native cycle
   `(response schedule n).2 s` is a rational combination of the composed
   pair-words' Betti actions on the classes of the source letters `(birth d) s`.

The abstract engine (`response_mem_composedWordSpan`) is stated at ANY
`GSTPersistentDFold.Program`: the D-fold recursion is a word recursion.

## THE S1 SEAM AT ALL DEPTHS (conditional — `PairwiseCompositeRealized`)

`WordSupplySpan V H p` := the span of ALL finite words of the Hodge operators of
Hodge-compatible realized letters (empty word = identity).  Then
`SupplySpan ≤ WordSupplySpan` and `ComposedSupplySpan ≤ WordSupplySpan`
(the pair-span is the depth-2 slice) unconditionally, and under the named S1
input `PairwiseCompositeRealized` every word is ONE composite letter
(the corpus's word theorem `supplySpan_of_compositeWord`), hence
`WordSupplySpan ≤ SupplySpan` (`wordSupplySpan_le_supplySpan`) and the corpus's
`composedSupplySpan_le` is recovered as its depth-2 instance
(`composedSupplySpan_le_of_wordRoute`).  The D-fold words reach single letters
ONLY through this hypothesis.

## THE ECS VERDICT AT ALL DEPTHS (unconditional)

If every letter of a family is ECS at a basis (`IsECS b (F d)` for all `d`), then
every word of the family is ECS (`isEcs_word`), hence the successor fold — not ECS
for `1 ≤ n` (`fold_not_isEcs`) — lies in NO span of words of ANY length
(`fold_not_mem_wordSpan_of_isEcs`, fiber form
`fold_not_mem_wordSupplySpan_of_isEcs`).  The composition route is dead at every
depth, not only at depth 2.

## THE SANDWICH AS A D-FOLD WORD (the depth-3 receipt)

`sandwich_word`: the depth-3 word of the two-vector-basis letters in the schedule
`(E₁₁, S, E₀₀)` — outermost first — IS the fold letter (`offdiag_sandwich`): the
composed words reach the E₁₀-type LETTER as an operator identity; at depth 2 the
schedule `(E₁₁, S)` already suffices (`offdiag_projcomp`), and
`GSTCompositionStrike.offdiagUnit_sandwich` is the 2×2 matrix shadow
(`stdE₀₀ * S * stdE₁₁ = E₀₁`).  None of this realizes the word as a single
correspondence: that step is the S1 hypothesis (`QuadricRulingLetterSupply` at the
quadric).

## Honesty ledger

* No total geometric `comp` is constructed or assumed; composite geometry enters
  only via `PairwiseCompositeRealized` / `RealizedFiniteClosedCorrespondence.comp`.
* No unconditional `ComposedSupplySpan ≤ SupplySpan` (or word-span inclusion) is
  claimed; the inclusion is conditional on the named S1 input.
* The ECS verdict is stated for the composition span of every depth.
* No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/
import Mathlib
import GSTPersistentDFold
import GSTCanonicalGraphLetterSupply
import GSTQuadricCompositionSupply
import GSTFiniteLineShiftSupply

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

namespace GSTCompositionDFoldGeneralization

universe u v w x

/-! ## §0 The composed word of a letter family -/

section Word

variable {M : Type w} [AddCommGroup M] [Module ℚ M] {ι : Type*}

/-- **THE COMPOSED WORD.**  For a letter family `F : ι → Module.End ℚ M`, the word
`word F [d₁, …, dₖ]` is `F d₁ ∘ ⋯ ∘ F dₖ` — the head letter is the OUTERMOST
(the newest fold, the D-fold recursion's `nativeFold (schedule n)` applied last);
the empty word is the identity. -/
def word (F : ι → Module.End ℚ M) : List ι → Module.End ℚ M
  | [] => LinearMap.id
  | d :: w => (F d).comp (word F w)

theorem word_nil (F : ι → Module.End ℚ M) : word F [] = LinearMap.id := rfl

theorem word_cons (F : ι → Module.End ℚ M) (d : ι) (w : List ι) :
    word F (d :: w) = (F d).comp (word F w) := rfl

/-- Left composition by a letter prepends the letter to the word. -/
theorem word_cons_comp (F : ι → Module.End ℚ M) (d : ι) (w : List ι) :
    (F d).comp (word F w) = word F (d :: w) := (word_cons F d w).symm

theorem word_single (F : ι → Module.End ℚ M) (d : ι) : word F [d] = F d := by
  rw [word_cons, word_nil, LinearMap.comp_id]

theorem word_pair (F : ι → Module.End ℚ M) (d₁ d₂ : ι) :
    word F [d₁, d₂] = (F d₁).comp (F d₂) := by
  rw [word_cons, word_single]

/-- The depth-3 word is the depth-2 word composed with the last letter
(association is definitional). -/
theorem word_three (F : ι → Module.End ℚ M) (a b c : ι) :
    word F [a, b, c] = (word F [a, b]).comp (F c) := rfl

end Word

/-! ## §1 The D-fold composed-word span (abstract engine, unconditional) -/

section Program

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

/-- The composed fold word of a D-fold program: the folds of `w`, newest first. -/
def foldWord (P : GSTPersistentDFold.Program I D A B cl) (w : List D) : Module.End ℚ A :=
  word P.nativeFold w

/-- **THE D-FOLD COMPOSED-WORD SPAN.**  The rational span, inside the packet-to-cycle
maps, of the composed fold words applied to the program's births. -/
def composedWordSpan (P : GSTPersistentDFold.Program I D A B cl) :
    Submodule ℚ (GSTPersistentDFold.Sigma I →ₗ[ℚ] A) :=
  Submodule.span ℚ (Set.range (fun wd : List D × D => (foldWord P wd.1).comp (P.birth wd.2)))

/-- Left composition by a fold letter maps generators to generators, hence the
composed-word span into itself. -/
theorem composedWordSpan_comp_nativeFold (P : GSTPersistentDFold.Program I D A B cl) (d : D)
    {x : GSTPersistentDFold.Sigma I →ₗ[ℚ] A} (hx : x ∈ composedWordSpan P) :
    (P.nativeFold d).comp x ∈ composedWordSpan P := by
  have h0 : (P.nativeFold d).comp (0 : GSTPersistentDFold.Sigma I →ₗ[ℚ] A) = 0 := by
    ext s
    simp
  unfold composedWordSpan at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨wd, rfl⟩ := hy
    exact Submodule.subset_span ⟨(d :: wd.1, wd.2), rfl⟩
  | zero => rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [LinearMap.comp_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx => rw [LinearMap.comp_smul]; exact Submodule.smul_mem _ q hx

/-- **THE D-FOLD COMPOSED-WORD LAW (abstract).**  At ANY program, both memory
components of the response at depth `n` are rational combinations of composed
fold words applied to births.  The D-fold recursion `W_{n+1} = N_n W_n + W_{n-1}
+ B_n` is a word recursion: each birth is pushed through the folds applied after
it, and the two-state memory only re-uses words already in the span. -/
theorem response_mem_composedWordSpan (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (n : ℕ) :
    (P.response schedule n).2 ∈ composedWordSpan P ∧
      (P.response schedule n).1 ∈ composedWordSpan P := by
  induction n with
  | zero => constructor <;> exact Submodule.zero_mem _
  | succ n ih =>
    constructor
    · show (P.nativeFold (schedule n)).comp (P.response schedule n).2 +
        (P.response schedule n).1 + P.birth (schedule n) ∈ composedWordSpan P
      exact Submodule.add_mem _
        (Submodule.add_mem _ (composedWordSpan_comp_nativeFold P (schedule n) ih.1) ih.2)
        (Submodule.subset_span ⟨([], schedule n), rfl⟩)
    · exact ih.1

/-- Pointwise reading of a span of packet-maps: evaluation at a packet is linear
and sends generators to generators. -/
theorem mem_span_eval {M : Type*} [AddCommGroup M] [Module ℚ M] {I' ι' : Type*}
    (F : ι' → (GSTPersistentDFold.Sigma I' →ₗ[ℚ] M)) (s : GSTPersistentDFold.Sigma I')
    (g : ι' → M) (hF : ∀ i, F i s = g i) {x : GSTPersistentDFold.Sigma I' →ₗ[ℚ] M}
    (hx : x ∈ Submodule.span ℚ (Set.range F)) :
    x s ∈ Submodule.span ℚ (Set.range g) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [hF i]
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

/-- **THE TERMINAL READING (abstract).**  Every terminal native cycle of the
D-fold run at a packet `s` is a rational combination of composed fold words applied
to the source letters at `s`. -/
theorem response_terminal_mem (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (n : ℕ) (s : GSTPersistentDFold.Sigma I) :
    (P.response schedule n).2 s ∈ Submodule.span ℚ
      (Set.range (fun wd : List D × D => foldWord P wd.1 (P.birth wd.2 s))) :=
  mem_span_eval
    (fun wd : List D × D => (foldWord P wd.1).comp (P.birth wd.2)) s
    (fun wd : List D × D => foldWord P wd.1 (P.birth wd.2 s))
    (fun wd => rfl)
    ((response_mem_composedWordSpan P schedule n).1)

end Program

/-! ## §2 The pairing-carried program and the pairing-level law -/

section Pairing

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
  {I : Type u} {D : Type v}

/-- **THE IDENTITY PAIR** — the empty composed word: the identity on native cycles
and on cohomology, with the trivially commuting square. -/
def pairId (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) :
    CycleClassOperatorPair V H p where
  cycleOperator := LinearMap.id
  cohomologyOperator := LinearMap.id
  cycleClass_natural := rfl

/-- **THE COMPOSED PAIR-WORD.**  A word of pairing letters composed through the
corpus's own pairing-level product `CycleClassOperatorPair.comp`: the head letter
is the outermost.  This is a PAIR, never a geometric composite: no
`FiniteClosedCorrespondence` is constructed. -/
def composedWord (pairs : D → CycleClassOperatorPair V H p) :
    List D → CycleClassOperatorPair V H p
  | [] => pairId V H p
  | d :: w => GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.CycleClassOperatorPair.comp (pairs d) (composedWord pairs w)

theorem composedWord_nil (pairs : D → CycleClassOperatorPair V H p) :
    composedWord pairs [] = pairId V H p := rfl

theorem composedWord_cons (pairs : D → CycleClassOperatorPair V H p) (d : D) (w : List D) :
    composedWord pairs (d :: w) = GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.CycleClassOperatorPair.comp (pairs d) (composedWord pairs w) := rfl

/-- The native action of a composed pair-word is the composed word of the letters'
native actions. -/
theorem composedWord_cycleOperator (pairs : D → CycleClassOperatorPair V H p) (w : List D) :
    (composedWord pairs w).cycleOperator = word (fun d => (pairs d).cycleOperator) w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    show (pairs d).cycleOperator.comp (composedWord pairs w).cycleOperator =
      (pairs d).cycleOperator.comp (word (fun d => (pairs d).cycleOperator) w)
    rw [ih]

/-- The Betti action of a composed pair-word is the composed word of the letters'
Betti actions. -/
theorem composedWord_cohomologyOperator (pairs : D → CycleClassOperatorPair V H p)
    (w : List D) :
    (composedWord pairs w).cohomologyOperator =
      word (fun d => (pairs d).cohomologyOperator) w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    show (pairs d).cohomologyOperator.comp (composedWord pairs w).cohomologyOperator =
      (pairs d).cohomologyOperator.comp (word (fun d => (pairs d).cohomologyOperator) w)
    rw [ih]

/-- **THE PAIRING-CARRIED D-FOLD PROGRAM.**  The folds are pairing letters; the
naturality square of the program is the letter's own square.  The letters carry
whatever geometry is available (realized correspondences, realized words, or a
hypothesis) — this module never composes geometry. -/
def pairProgram (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) :
    GSTPersistentDFold.Program I D (codimensionCycles V.X p)
      (RationalSingularCohomology H.analytification (2 * p)) (H.cycleClass p) where
  nativeFold d := (pairs d).cycleOperator
  bettiFold d := (pairs d).cohomologyOperator
  source := sources
  naturality d z := (pairs d).cycleClass_cycleOperator z

/-- At the realized-word letters the pairing-carried program IS the corpus's
original-X D-fold program. -/
theorem pairProgram_eq_originalXProgram (H : HodgeBigradedBettiData V) (p : ℕ)
    (words : D → RealizedCorrespondenceWord V H p) (sources : D → I → codimensionCycles V.X p) :
    pairProgram H p I D (fun d => realizedWordPair (words d)) sources =
      GSTPersistentDFold.originalXProgram H p words sources := rfl

/-- The program's composed fold words are the composed pair-words' native actions. -/
theorem pairProgram_foldWord (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (w : List D) :
    foldWord (pairProgram H p I D pairs sources) w = (composedWord pairs w).cycleOperator := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    show (pairs d).cycleOperator.comp (foldWord (pairProgram H p I D pairs sources) w) =
      (pairs d).cycleOperator.comp (composedWord pairs w).cycleOperator
    rw [ih]

/-- **THE PAIR-WORD SPAN** (native side): composed pair-words applied to births. -/
def pairWordSpan (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) :
    Submodule ℚ (GSTPersistentDFold.Sigma I →ₗ[ℚ] codimensionCycles V.X p) :=
  Submodule.span ℚ (Set.range (fun wd : List D × D =>
    ((composedWord pairs wd.1).cycleOperator).comp ((pairProgram H p I D pairs sources).birth wd.2)))

/-- **THE COMPOSED-WORD LAW AT THE PAIRING LEVEL.**  Every response wave of the
pairing-carried program is a rational combination of composed pair-words applied
to births.  Unconditional in the letters. -/
theorem pairProgram_response_mem (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    ((pairProgram H p I D pairs sources).response schedule n).2 ∈
      pairWordSpan H p I D pairs sources := by
  refine Submodule.span_le.mpr ?_
    ((response_mem_composedWordSpan (pairProgram H p I D pairs sources) schedule n).1)
  rintro x ⟨wd, rfl⟩
  dsimp only
  rw [pairProgram_foldWord]
  exact Submodule.subset_span ⟨wd, rfl⟩

/-- Post-composition by the cycle class, as a linear map on packet-maps. -/
def postComp {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (cl : A →ₗ[ℚ] B) {I : Type*} :
    (GSTPersistentDFold.Sigma I →ₗ[ℚ] A) →ₗ[ℚ] (GSTPersistentDFold.Sigma I →ₗ[ℚ] B) where
  toFun x := cl.comp x
  map_add' := by
    intro x y
    show cl.comp (x + y) = cl.comp x + cl.comp y
    ext s
    simp
  map_smul' := by
    intro q x
    show cl.comp (q • x) = q • cl.comp x
    ext s
    simp

theorem postComp_apply {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (cl : A →ₗ[ℚ] B) {I : Type*} (x : GSTPersistentDFold.Sigma I →ₗ[ℚ] A) :
    postComp cl x = cl.comp x := rfl

/-- **THE PAIR-WORD SPAN** (Betti side): composed pair-words' Betti actions applied
to the Betti births. -/
def pairWordClassSpan (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) :
    Submodule ℚ (GSTPersistentDFold.Sigma I →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)) :=
  Submodule.span ℚ (Set.range (fun wd : List D × D =>
    ((composedWord pairs wd.1).cohomologyOperator).comp
      ((pairProgram H p I D pairs sources).bettiBirth wd.2)))

/-- **THE PAIRING LAW.**  The class of the response wave is the SAME combination
of the SAME words read on the Betti side — because a composed word of pairs is a
pair whose Betti action is the composed Betti word
(`composedWord_cohomologyOperator`) and whose square commutes (the letters' own
`cycleClass_natural`, iterated by `CycleClassOperatorPair.comp`). -/
theorem pairProgram_responseClass_mem (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ) :
    (pairProgram H p I D pairs sources).responseClass schedule n ∈
      pairWordClassSpan H p I D pairs sources := by
  have h := ((response_mem_composedWordSpan (pairProgram H p I D pairs sources) schedule n).1)
  unfold composedWordSpan at h
  show postComp (H.cycleClass p) ((pairProgram H p I D pairs sources).response schedule n).2 ∈ _
  generalize (pairProgram H p I D pairs sources).response schedule n = u at h ⊢
  generalize u.2 = x at h ⊢
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨wd, rfl⟩ := hy
    dsimp only
    rw [pairProgram_foldWord]
    show ((H.cycleClass p).comp (composedWord pairs wd.1).cycleOperator).comp
        ((pairProgram H p I D pairs sources).birth wd.2) ∈ _
    rw [(composedWord pairs wd.1).cycleClass_natural]
    exact Submodule.subset_span ⟨wd, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx => rw [map_smul]; exact Submodule.smul_mem _ q hx

/-- **THE NAVIGATION LAW AT THE SINGLE CHART** (the shadow of
`Route.canonical_square`, GSTCardinalConnectedNavigation.lean:71, at the
pairing letters): the composed word's native action and Betti action commute with
the cycle class. -/
theorem pairWord_natural (H : HodgeBigradedBettiData V) (p : ℕ) (I D : Type*)
    (pairs : D → CycleClassOperatorPair V H p)
    (_sources : D → I → codimensionCycles V.X p) (w : List D)
    (z : codimensionCycles V.X p) :
    H.cycleClass p ((composedWord pairs w).cycleOperator z) =
      (composedWord pairs w).cohomologyOperator (H.cycleClass p z) :=
  (composedWord pairs w).cycleClass_cycleOperator z

/-- **THE TERMINAL READING AT THE PAIRING LEVEL.**  The class of every terminal
native cycle is a rational combination of the composed pair-words' Betti actions
on the classes of the source letters. -/
theorem pairProgram_responseClass_terminal_mem (H : HodgeBigradedBettiData V) (p : ℕ)
    (I D : Type*) (pairs : D → CycleClassOperatorPair V H p)
    (sources : D → I → codimensionCycles V.X p) (schedule : ℕ → D) (n : ℕ)
    (s : GSTPersistentDFold.Sigma I) :
    (pairProgram H p I D pairs sources).responseClass schedule n s ∈ Submodule.span ℚ
      (Set.range (fun wd : List D × D =>
        (composedWord pairs wd.1).cohomologyOperator
          (H.cycleClass p ((pairProgram H p I D pairs sources).birth wd.2 s)))) :=
  mem_span_eval
    (fun wd : List D × D => ((composedWord pairs wd.1).cohomologyOperator).comp
      ((pairProgram H p I D pairs sources).bettiBirth wd.2)) s
    (fun wd : List D × D => (composedWord pairs wd.1).cohomologyOperator
      (H.cycleClass p ((pairProgram H p I D pairs sources).birth wd.2 s)))
    (fun wd => rfl)
    (pairProgram_responseClass_mem H p I D pairs sources schedule n)

end Pairing

/-! ## §3 The Hodge-fiber word span and the S1 seam at all depths -/

section Fiber

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- A Hodge-compatible realized closed correspondence (a supply letter). -/
abbrev HodgeLetter (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) :=
  {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}

/-- **THE HODGE-LETTER WORD.**  A finite word of supply letters read on the Hodge
fiber through their `hodgeOperator`s (empty word = identity). -/
def hodgeLetterWord (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : List (HodgeLetter V H p) → Module.End ℚ (ClassicalHodgeFiber V H p) :=
  word (fun r : HodgeLetter V H p => r.1.hodgeOperator r.2)

/-- **THE WORD SUPPLY SPAN** — the composition closure at ALL depths: the rational
span of the Hodge operators of all finite words of Hodge-compatible letters.  The
corpus's `ComposedSupplySpan` is its depth-2 slice; `SupplySpan` its depth-1 slice. -/
def WordSupplySpan (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Submodule ℚ (Module.End ℚ (ClassicalHodgeFiber V H p)) :=
  Submodule.span ℚ (Set.range (hodgeLetterWord V H p))

theorem hodgeLetterWord_single (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) (r : HodgeLetter V H p) :
    hodgeLetterWord V H p [r] = r.1.hodgeOperator r.2 := word_single _ r

theorem hodgeLetterWord_pair (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) (r₁ r₂ : HodgeLetter V H p) :
    hodgeLetterWord V H p [r₁, r₂] = (r₁.1.hodgeOperator r₁.2).comp (r₂.1.hodgeOperator r₂.2) :=
  word_pair _ _ _

/-- Depth-1 slice: the single-letter span lies in the word span. -/
theorem supplySpan_le_wordSupplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) : SupplySpan V H p ≤ WordSupplySpan V H p := by
  apply Submodule.span_le.mpr
  rintro L ⟨r, rfl⟩
  exact Submodule.subset_span ⟨[r], hodgeLetterWord_single V H p r⟩

/-- Depth-2 slice: the corpus's pair-composition span lies in the word span. -/
theorem composedSupplySpan_le_wordSupplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) : ComposedSupplySpan V H p ≤ WordSupplySpan V H p := by
  apply Submodule.span_le.mpr
  rintro L ⟨pair, rfl⟩
  exact Submodule.subset_span ⟨[pair.1, pair.2], hodgeLetterWord_pair V H p pair.1 pair.2⟩

/-- The letter word in the corpus's own `map`/`foldr` spelling (the shape consumed
by `supplySpan_of_compositeWord`). -/
theorem hodgeLetterWord_eq_map_foldr (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (W : List (HodgeLetter V H p)) :
    hodgeLetterWord V H p W =
      (W.map (fun r : HodgeLetter V H p => r.1.hodgeOperator r.2)).foldr
        (fun L acc => L.comp acc) LinearMap.id := by
  induction W with
  | nil => rfl
  | cons r W ih =>
    show (r.1.hodgeOperator r.2).comp (hodgeLetterWord V H p W) =
      (r.1.hodgeOperator r.2).comp
        ((W.map (fun r : HodgeLetter V H p => r.1.hodgeOperator r.2)).foldr
          (fun L acc => L.comp acc) LinearMap.id)
    rw [ih]

/-- **THE S1 SEAM AT ALL DEPTHS.**  Under the named input
`PairwiseCompositeRealized` every finite word of Hodge-compatible letters is the
Hodge operator of ONE composite letter (the corpus's word theorem), so the
word span crosses into the terminal weapon's SINGLE supply span.  The
`ComposedSupplySpan → SupplySpan` inclusion is the depth-2 instance. -/
theorem wordSupplySpan_le_supplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (h : PairwiseCompositeRealized V H p) :
    WordSupplySpan V H p ≤ SupplySpan V H p := by
  apply Submodule.span_le.mpr
  rintro L ⟨W, rfl⟩
  rw [hodgeLetterWord_eq_map_foldr]
  obtain ⟨R, hR, hRop⟩ := GSTCanonicalGraphLetterSupply.supplySpan_of_compositeWord h W
  exact SupplySpan_of_letter V H p ⟨R, hR, hRop⟩

/-- The corpus's seam closure, recovered as the depth-2 instance of the all-depth
bridge. -/
theorem composedSupplySpan_le_of_wordRoute (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (h : PairwiseCompositeRealized V H p) :
    ComposedSupplySpan V H p ≤ SupplySpan V H p :=
  (composedSupplySpan_le_wordSupplySpan V H p).trans (wordSupplySpan_le_supplySpan V H p h)

end Fiber

/-! ## §4 The ECS verdict at all depths -/

section ECS

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

theorem isEcs_id {n : ℕ} (b : Module.Basis (Fin n) ℚ B) :
    IsECS b (LinearMap.id : Module.End ℚ B) :=
  ⟨1, fun x => by rw [LinearMap.id_apply, one_mul]⟩

/-- **EVERY WORD OF ECS LETTERS IS ECS.**  The ℚ-subalgebra verdict of
`isEcs_comp` iterates along the whole word; the empty word is the identity (ECS
with constant `1`). -/
theorem isEcs_word {n : ℕ} (b : Module.Basis (Fin n) ℚ B) {ι : Type*}
    (F : ι → Module.End ℚ B) (hF : ∀ i, IsECS b (F i)) (w : List ι) :
    IsECS b (word F w) := by
  induction w with
  | nil => exact isEcs_id b
  | cons d w ih => exact isEcs_comp b (hF d) ih

/-- **THE COMPOSITION-ROUTE VERDICT AT EVERY DEPTH.**  If the letter family is ECS
at `b`, the successor fold (not ECS for `1 ≤ n`) lies in NO span of words of ANY
length of those letters.  `fold_not_mem_composed_span_of_isEcs` is the depth-2
instance. -/
theorem fold_not_mem_wordSpan_of_isEcs {n : ℕ} (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n + 1)) ℚ B) {ι : Type*} (F : ι → Module.End ℚ B)
    (hF : ∀ i, IsECS b (F i)) :
    successorFold n b b.coord ∉ Submodule.span ℚ (Set.range (word F)) :=
  fun hmem => fold_not_isEcs hn b (isEcs_of_mem_span b (word F) (isEcs_word b F hF) hmem)

/-- **THE FIBER FORM.**  If every Hodge-compatible letter of the chart is ECS at a
basis of the Hodge fiber, the successor fold is in NO word span of letters — the
D-fold composed words never reach the fold at an ECS chart, at any depth. -/
theorem fold_not_mem_wordSupplySpan_of_isEcs {n : ℕ} (hn : 1 ≤ n)
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hF : ∀ r : HodgeLetter V H p, IsECS b (r.1.hodgeOperator r.2)) :
    successorFold n b b.coord ∉ WordSupplySpan V H p :=
  fold_not_mem_wordSpan_of_isEcs hn b (fun r : HodgeLetter V H p => r.1.hodgeOperator r.2) hF

end ECS

/-! ## §5 The sandwich as a D-fold word (the depth-3 receipt) -/

section Sandwich

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- **THE SANDWICH IS A D-FOLD WORD.**  The depth-3 word of the two-vector-basis
letters in the schedule `(E₁₁, S, E₀₀)` — outermost first — IS the fold letter
`E₁₀` (`offdiag_sandwich`).  The composed words reach the E₁₀-type LETTER as an
operator identity; at depth 2 the schedule `(E₁₁, S)` already suffices
(`offdiag_projcomp`), and `GSTCompositionStrike.offdiagUnit_sandwich` is the
2×2 matrix shadow (`stdE₀₀ * S * stdE₁₁ = E₀₁`).  Realizing this word as ONE
correspondence is the S1 hypothesis (`QuadricRulingLetterSupply` at the quadric). -/
theorem sandwich_word (b : Module.Basis (Fin 2) ℚ B) (F : Fin 3 → Module.End ℚ B)
    (h0 : F 0 = diagLetter b 1) (h1 : F 1 = swapLetter b) (h2 : F 2 = diagLetter b 0) :
    word F [0, 1, 2] = foldLetter b := by
  rw [word_three, word_pair, h0, h1, h2]
  exact GSTQuadricCompositionSupply.offdiag_sandwich b

/-- The depth-2 word `(E₁₁, S)` is the fold letter (`offdiag_projcomp`). -/
theorem sandwich_word_two (b : Module.Basis (Fin 2) ℚ B) (F : Fin 2 → Module.End ℚ B)
    (h0 : F 0 = diagLetter b 1) (h1 : F 1 = swapLetter b) :
    word F [0, 1] = foldLetter b := by
  rw [word_pair, h0, h1]
  exact GSTQuadricCompositionSupply.offdiag_projcomp b

end Sandwich

end GSTCompositionDFoldGeneralization

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check @GSTCompositionDFoldGeneralization.word
#check @GSTCompositionDFoldGeneralization.word_nil
#check @GSTCompositionDFoldGeneralization.word_cons
#check @GSTCompositionDFoldGeneralization.word_cons_comp
#check @GSTCompositionDFoldGeneralization.word_single
#check @GSTCompositionDFoldGeneralization.word_pair
#check @GSTCompositionDFoldGeneralization.word_three
#check @GSTCompositionDFoldGeneralization.foldWord
#check @GSTCompositionDFoldGeneralization.composedWordSpan
#check @GSTCompositionDFoldGeneralization.composedWordSpan_comp_nativeFold
#check @GSTCompositionDFoldGeneralization.response_mem_composedWordSpan
#check @GSTCompositionDFoldGeneralization.mem_span_eval
#check @GSTCompositionDFoldGeneralization.response_terminal_mem
#check @GSTCompositionDFoldGeneralization.pairId
#check @GSTCompositionDFoldGeneralization.composedWord
#check @GSTCompositionDFoldGeneralization.composedWord_nil
#check @GSTCompositionDFoldGeneralization.composedWord_cons
#check @GSTCompositionDFoldGeneralization.composedWord_cycleOperator
#check @GSTCompositionDFoldGeneralization.composedWord_cohomologyOperator
#check @GSTCompositionDFoldGeneralization.pairProgram
#check @GSTCompositionDFoldGeneralization.pairProgram_eq_originalXProgram
#check @GSTCompositionDFoldGeneralization.pairProgram_foldWord
#check @GSTCompositionDFoldGeneralization.pairWordSpan
#check @GSTCompositionDFoldGeneralization.pairProgram_response_mem
#check @GSTCompositionDFoldGeneralization.postComp
#check @GSTCompositionDFoldGeneralization.postComp_apply
#check @GSTCompositionDFoldGeneralization.pairWordClassSpan
#check @GSTCompositionDFoldGeneralization.pairProgram_responseClass_mem
#check @GSTCompositionDFoldGeneralization.pairWord_natural
#check @GSTCompositionDFoldGeneralization.pairProgram_responseClass_terminal_mem
#check @GSTCompositionDFoldGeneralization.HodgeLetter
#check @GSTCompositionDFoldGeneralization.hodgeLetterWord
#check @GSTCompositionDFoldGeneralization.WordSupplySpan
#check @GSTCompositionDFoldGeneralization.hodgeLetterWord_single
#check @GSTCompositionDFoldGeneralization.hodgeLetterWord_pair
#check @GSTCompositionDFoldGeneralization.supplySpan_le_wordSupplySpan
#check @GSTCompositionDFoldGeneralization.composedSupplySpan_le_wordSupplySpan
#check @GSTCompositionDFoldGeneralization.hodgeLetterWord_eq_map_foldr
#check @GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan
#check @GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute
#check @GSTCompositionDFoldGeneralization.isEcs_id
#check @GSTCompositionDFoldGeneralization.isEcs_word
#check @GSTCompositionDFoldGeneralization.fold_not_mem_wordSpan_of_isEcs
#check @GSTCompositionDFoldGeneralization.fold_not_mem_wordSupplySpan_of_isEcs
#check @GSTCompositionDFoldGeneralization.sandwich_word
#check @GSTCompositionDFoldGeneralization.sandwich_word_two

#print axioms GSTCompositionDFoldGeneralization.word_cons_comp
#print axioms GSTCompositionDFoldGeneralization.composedWordSpan_comp_nativeFold
#print axioms GSTCompositionDFoldGeneralization.response_mem_composedWordSpan
#print axioms GSTCompositionDFoldGeneralization.mem_span_eval
#print axioms GSTCompositionDFoldGeneralization.response_terminal_mem
#print axioms GSTCompositionDFoldGeneralization.composedWord_cycleOperator
#print axioms GSTCompositionDFoldGeneralization.composedWord_cohomologyOperator
#print axioms GSTCompositionDFoldGeneralization.pairProgram_eq_originalXProgram
#print axioms GSTCompositionDFoldGeneralization.pairProgram_foldWord
#print axioms GSTCompositionDFoldGeneralization.pairProgram_response_mem
#print axioms GSTCompositionDFoldGeneralization.pairProgram_responseClass_mem
#print axioms GSTCompositionDFoldGeneralization.pairWord_natural
#print axioms GSTCompositionDFoldGeneralization.pairProgram_responseClass_terminal_mem
#print axioms GSTCompositionDFoldGeneralization.supplySpan_le_wordSupplySpan
#print axioms GSTCompositionDFoldGeneralization.composedSupplySpan_le_wordSupplySpan
#print axioms GSTCompositionDFoldGeneralization.hodgeLetterWord_eq_map_foldr
#print axioms GSTCompositionDFoldGeneralization.wordSupplySpan_le_supplySpan
#print axioms GSTCompositionDFoldGeneralization.composedSupplySpan_le_of_wordRoute
#print axioms GSTCompositionDFoldGeneralization.isEcs_word
#print axioms GSTCompositionDFoldGeneralization.fold_not_mem_wordSpan_of_isEcs
#print axioms GSTCompositionDFoldGeneralization.fold_not_mem_wordSupplySpan_of_isEcs
#print axioms GSTCompositionDFoldGeneralization.sandwich_word
#print axioms GSTCompositionDFoldGeneralization.word_nil
#print axioms GSTCompositionDFoldGeneralization.word_cons
#print axioms GSTCompositionDFoldGeneralization.word_single
#print axioms GSTCompositionDFoldGeneralization.word_pair
#print axioms GSTCompositionDFoldGeneralization.word_three
#print axioms GSTCompositionDFoldGeneralization.composedWord_nil
#print axioms GSTCompositionDFoldGeneralization.composedWord_cons
#print axioms GSTCompositionDFoldGeneralization.postComp_apply
#print axioms GSTCompositionDFoldGeneralization.hodgeLetterWord_single
#print axioms GSTCompositionDFoldGeneralization.hodgeLetterWord_pair
#print axioms GSTCompositionDFoldGeneralization.isEcs_id
#print axioms GSTCompositionDFoldGeneralization.sandwich_word_two

end -- noncomputable section
