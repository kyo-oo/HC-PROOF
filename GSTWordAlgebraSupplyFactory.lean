import Mathlib
import GSTQuadricRulingWord
import GSTQuadricRulingWordRouteC
import GSTQuadricSupplyDischarge
import GSTQuadricRulingLetterSupply
import GSTQuadricCompositionSupply
import GSTCorrespondenceComp
import GSTCompositionDFoldGeneralization
import GSTCanonicalGraphLetterSupply
import GSTClassicalHodgeDiagonalIdentityCorrespondence

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-B20 — THE COMPOSED-WORD ALGEBRA AS A FOLD-SUPPLY FACTORY

THE TARGET (the factory law): at the quadric world — the Route C datum
(`quadricDatum`, the assembled `quadricHodgeDataC` with the σ-compatible middle
class, `GSTQuadricSupplyDischarge.lean:276`) — EVERY fold-relevant operator is
a RATIONAL COMBINATION OF REALIZED RULING WORDS, and the word-naturality (the
word's own `cycleClass_natural` square, the corpus's `realizedWordPair`)
carries the cycle-class compatibility.

THE CORPUS'S WORD MACHINERY (what this module extends to the supply
statement):

* the realized word — `RealizedCorrespondenceWord V H p`
  (`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:204-208`), a
  finite list of rationally weighted realized closed correspondences, read
  through the exact pair `realizedWordPair` (`:256-262`) whose
  `cycleClass_natural` square IS the cycle-class compatibility
  (`GSTClassicalHodgeCycleOperatorNaturality.lean:50-61`);
* the supply statement — `SupplySpan V H p`
  (`GSTQuadricSupplyDischarge.lean:44-48`), the rational span of the Hodge
  operators of the Hodge-compatible realized LETTERS — the residual's SUPPLY
  conjunct (`GSTAssemblyIntegration.lean:238-242`);
* the ruling rows at the quadric — the realized swap word
  (`quadricRulingSwapWordC`, kernel-green) and the gated ruling letters
  E₁₀/E₁₁/E₀₀ (`GSTQuadricRulingLetterSupply.lean:545-720`).

THE FACTORY DESIGN (the word algebra is the factory):

* §1 THE WORD-LEVEL SUPPLY: the realized-word twin of the supply statement —
  `WordHodgeCompatible` / `wordHodgeOperator` / `RealizedWordSupplySpan`.  Every
  letter is a one-letter word, so `SupplySpan ≤ RealizedWordSupplySpan`: the
  residual's SUPPLY conjunct in its WORD form follows from the corpus's letter
  form — the supply statement EXTENDED.
* §2 THE FACTORY CLOSURE: the word algebra IS the rational-combination
  factory — append is addition (`realizedWordPair_cohomology_append`), weight
  scaling is the scalar law (`scaleWord`), and every rational combination of
  Hodge-compatible realized words is ONE Hodge-compatible realized word
  (`realizedWord_rationalCombination` — the factory's packaging theorem).
* §3 THE QUADRIC ROWS: the ruling words land in the word supply span — the
  swap word and the identity word (the genuine diagonal,
  `diagonalRealized`) UNCONDITIONALLY, so the whole σ-equivariant span
  `a • id + b • swap` is realized-word-carried with NO gate; the E₁₀/E₁₁/E₀₀
  gates' one-letter words (the corpus's own named gates); the E₀₁ row
  `S − E₁₀`; THE SATURATION FACTORY LAW — under the two named gates
  (E₁₀ + E₁₁) EVERY endomorphism of the quadric middle fiber is a rational
  combination of realized ruling words (the matrix-unit decomposition
  `end_eq_sum_chartMatrixUnits`, `GSTCanonicalGraphLetterSupply.lean:202-205`);
  THE FOLD ROW — every `successorFold n b b.coord` at EVERY basis `b` of the
  middle chart.
* §4 THE COMPOSED-WORD COLUMN + WORD-NATURALITY: every realized word's square
  is the cycle-class compatibility (the pair field, stated at the quadric
  datum); the composed-word sandwich (the fold letter is a composed WORD of
  the three realized ruling words' operators — the corpus's `sandwich_word`
  instantiated at the ruling words); the D-fold rows at the quadric datum
  (`pairProgram_response_mem`, `pairProgram_responseClass_mem`,
  `pairWord_natural` — every response wave a rational combination of composed
  ruling pair-words, the class reading carried by word-naturality); the S1-seam
  bridge (composition words into the word span under
  `PairwiseCompositeRealized`).

THE SIBLING ROWS CONSUMED (the drops this factory feeds from, by name):

* **R6-B17** (`strike-drops/R6-B17/GSTRulingProjectorsRealized.lean`) — the
  standard block projectors P₀ = E₀₀ (`quadricDiagLetterC`), P₁ = E₁₁
  (`quadricProjLetterC`) realized from the two gate geometries, the composed
  pair P₁∘S∘P₀ = E₁₀ (`rulingProjectorsComposite_realized`), and the S1-side
  single-letter discharge `rulingCompositeLetter_of_gates` (the E₁₀ gate's
  letter form of `QuadricRulingLetterSupply`).  This module's §3 gates ARE
  those two named gates; the saturation below is the word-level shadow of
  R6-B17's letter-level realization row.
* **R6-B18** (`strike-drops/R6-B18/GSTCompositionDFoldEscape.lean`) — the
  composed operator IS the depth-3 composed word
  (`rulingComposite_is_composedWord`, word ![P₁,S,P₀] = comp (comp P₁ S) P₀),
  the escape verdict (`fold_escape_verdict`: E₁₀ DEAD at the depth-1 letter
  span, CAPTURED at depth 3, persisting at EVERY depth ≥ 3 —
  `successorFold_mem_endWordSpan_of_le`; DEAD at every ECS chart at every
  depth — `successorFold_not_mem_letterSpan`), and the S1 return
  `boundedHodgeWordSpan_le_supplySpan`.  This module's §4 executes the quadric
  instantiation R6-B18's SEAMS.3 mapped (the pairProgram at the ruling words +
  the fiber-level sandwich collapse), and the §3 saturation is the dual
  verdict of B18's ECS death: at an ECS chart NO word span reaches the fold,
  at the quadric middle chart under the two named gates EVERY operator is a
  rational combination of realized ruling words.

Honesty ledger: the gates consumed are the corpus's own named gates
(`QuadricRulingLetterRealized`, `QuadricRulingProjLetterRealized`,
`QuadricRulingDiagLetterRealized`) and NOTHING beyond them.  NO unconditional
claim that the fold letter is a realized single letter (the corpus's own
obstruction verdict `quadric_foldLetter_not_mem_diagSwap_span` stands; the
saturation is stated under the two gates).  NO reverse span claim
(`RealizedWordSupplySpan ≤ SupplySpan` would demand sum-realization of
letters — NOT claimed, NOT assumed).  No `sorry`, no new axioms, no
`native_decide`.  Repo law: no local Lean — the GitHub CI lane owns the
kernel check.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTQuadricRulingWord
open GSTQuadricRulingWordRouteC
open GSTQuadricWorld
open GSTQuadricSupplyDischarge
open GSTQuadricRulingLetterSupply
open GSTQuadricCompositionSupply
open GSTCorrespondenceComp
open GSTCompositionDFoldGeneralization
open GSTCanonicalGraphLetterSupply
open GSTPersistentHilbertReturn

namespace GSTWordAlgebraSupplyFactory

/-! ## §1 The word-level supply (the realized-word twin of `SupplySpan`) -/

/-- **THE WORD'S HODGE COMPATIBILITY** — the realized-word twin of
`RealizedFiniteClosedCorrespondence.HodgeCompatible`
(`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:120-124`): the
word's cohomology operator carries every Hodge fiber element into the
rational Hodge subspace. -/
def WordHodgeCompatible (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (W : RealizedCorrespondenceWord V H p) : Prop :=
  ∀ γ : ClassicalHodgeFiber V H p,
    (realizedWordPair W).cohomologyOperator γ.1 ∈
      rationalHodgeSubspace (H.hodgeBigrading p)

/-- **THE WORD'S HODGE OPERATOR** — the realized-word twin of
`RealizedFiniteClosedCorrespondence.hodgeOperator` (`:128-131`): the word read
on the Hodge fiber through its cohomology operator. -/
noncomputable def wordHodgeOperator (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (W : RealizedCorrespondenceWord V H p) (hW : WordHodgeCompatible V H p W) :
    Module.End ℚ (ClassicalHodgeFiber V H p) where
  toFun γ := ⟨(realizedWordPair W).cohomologyOperator γ.1, hW γ⟩
  map_add' := by
    intro a b
    ext
    simp
  map_smul' := by
    intro q a
    ext
    simp

/-- **THE REALIZED-WORD SUPPLY SPAN** — the factory's product span: the
rational span of the Hodge operators of the Hodge-compatible realized WORDS
(the realized-word twin of `SupplySpan`,
`GSTQuadricSupplyDischarge.lean:44-48`).  A realized word is a finite rational
combination of realized correspondences BY CONSTRUCTION, so this span is
exactly "the rational combinations of realized words". -/
def RealizedWordSupplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) :
    Submodule ℚ (Module.End ℚ (ClassicalHodgeFiber V H p)) :=
  Submodule.span ℚ (Set.range (fun w :
    {W : RealizedCorrespondenceWord V H p // WordHodgeCompatible V H p W} =>
      wordHodgeOperator V H p w.1 w.2))

/-- **A REALIZED WORD SUPPLIES ITS OPERATOR** (the twin of
`SupplySpan_of_letter`, `GSTQuadricSupplyDischarge.lean:64-69`). -/
theorem realizedWordSupplySpan_of_word (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    {L : Module.End ℚ (ClassicalHodgeFiber V H p)}
    (h : ∃ W : RealizedCorrespondenceWord V H p,
      ∃ hW : WordHodgeCompatible V H p W,
        wordHodgeOperator V H p W hW = L) :
    L ∈ RealizedWordSupplySpan V H p := by
  obtain ⟨W, hW, rfl⟩ := h
  exact Submodule.subset_span ⟨⟨W,hW⟩,rfl⟩

/-- **THE ONE-LETTER WORD IS HODGE-COMPATIBLE WHEN ITS LETTER IS** — the §1
packaging bridge (the letter's compatibility transfers through the one-letter
receipt `quadricOneLetterWord_cohomologyOperator`,
`GSTQuadricRulingWord.lean:67-77`). -/
theorem wordHodgeCompatible_oneLetterWord (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible) :
    WordHodgeCompatible V H p (quadricOneLetterWord R) := by
  intro γ
  rw [quadricOneLetterWord_cohomologyOperator]
  exact hR γ

/-- **THE ONE-LETTER WORD'S OPERATOR IS THE LETTER'S** — the §1 packaging
bridge (the operator twin of the compatibility bridge). -/
theorem wordHodgeOperator_oneLetterWord (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible) :
    wordHodgeOperator V H p (quadricOneLetterWord R)
      (wordHodgeCompatible_oneLetterWord V H p R hR) =
      R.hodgeOperator hR := by
  apply LinearMap.ext
  intro γ
  apply Subtype.ext
  show (realizedWordPair (quadricOneLetterWord R)).cohomologyOperator γ.1 =
    R.cohomologyOperator γ.1
  rw [quadricOneLetterWord_cohomologyOperator]

/-- **THE GENUINE DIAGONAL LETTER IS HODGE-COMPATIBLE AT EVERY CHART** — the
identity's compatibility is the fiber membership itself (unconditional; the
diagonal letter `diagonalRealized`,
`GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-67`, is the graph of
the identity with the literal identity operator). -/
theorem diagonalRealized_hodgeCompatible {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} :
    (diagonalRealized (V := V) (H := H) (p := p)).HodgeCompatible := by
  intro γ
  show LinearMap.id γ.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)
  exact γ.2

/-- **THE SUPPLY STATEMENT EXTENDED** — the corpus's letter supply span sits
inside the realized-word supply span: every letter is a one-letter word.  The
residual's SUPPLY conjunct in its WORD form follows from the corpus's letter
form. -/
theorem supplySpan_le_realizedWordSupplySpan (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) :
    SupplySpan V H p ≤ RealizedWordSupplySpan V H p := by
  apply Submodule.span_le.mpr
  rintro L ⟨r, rfl⟩
  exact realizedWordSupplySpan_of_word V H p ⟨quadricOneLetterWord r.1,
    wordHodgeCompatible_oneLetterWord V H p r.1 r.2,
    wordHodgeOperator_oneLetterWord V H p r.1 r.2⟩

/-! ## §2 The factory closure (the word algebra IS the rational-combination
factory) -/

/-- **THE APPEND LAW AT THE OPERATOR** — the word algebra's addition:
concatenating words adds their pairs' cohomology operators (the cons case is
pair-add associativity at the operator level). -/
theorem realizedWordPair_cohomology_append (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (W₁ W₂ : RealizedCorrespondenceWord V H p) :
    (realizedWordPair (W₁ ++ W₂)).cohomologyOperator =
      (realizedWordPair W₁).cohomologyOperator +
        (realizedWordPair W₂).cohomologyOperator := by
  induction W₁ with
  | nil =>
    show (realizedWordPair W₂).cohomologyOperator =
      (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator + _
    simp [CycleClassOperatorPair.zero, realizedWordPair]
  | cons qr W ih =>
    obtain ⟨q, R⟩ := qr
    show (CycleClassOperatorPair.add (CycleClassOperatorPair.smul q R.operatorPair)
        (realizedWordPair (W ++ W₂))).cohomologyOperator =
      (CycleClassOperatorPair.add (CycleClassOperatorPair.smul q R.operatorPair)
        (realizedWordPair W)).cohomologyOperator + _
    simp only [CycleClassOperatorPair.add, CycleClassOperatorPair.smul]
    rw [ih]
    exact (add_assoc _ _ _).symm

/-- **THE APPEND COMPATIBILITY** — the sum of two word-stable operators is
word-stable (the middle Hodge subspace is a submodule). -/
theorem wordHodgeCompatible_append (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (W₁ W₂ : RealizedCorrespondenceWord V H p)
    (h₁ : WordHodgeCompatible V H p W₁) (h₂ : WordHodgeCompatible V H p W₂) :
    WordHodgeCompatible V H p (W₁ ++ W₂) := by
  intro γ
  rw [realizedWordPair_cohomology_append V H p W₁ W₂, LinearMap.add_apply]
  exact Submodule.add_mem _ (h₁ γ) (h₂ γ)

/-- **THE APPEND OPERATOR LAW** — the concatenation word's fiber operator is
the sum of the two words' fiber operators. -/
theorem wordHodgeOperator_append (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat)
    (W₁ W₂ : RealizedCorrespondenceWord V H p)
    (h₁ : WordHodgeCompatible V H p W₁) (h₂ : WordHodgeCompatible V H p W₂) :
    wordHodgeOperator V H p (W₁ ++ W₂)
        (wordHodgeCompatible_append V H p W₁ W₂ h₁ h₂) =
      wordHodgeOperator V H p W₁ h₁ + wordHodgeOperator V H p W₂ h₂ := by
  apply LinearMap.ext
  intro γ
  apply Subtype.ext
  show (realizedWordPair (W₁ ++ W₂)).cohomologyOperator γ.1 =
    (wordHodgeOperator V H p W₁ h₁ + wordHodgeOperator V H p W₂ h₂) γ
  rw [realizedWordPair_cohomology_append V H p W₁ W₂, LinearMap.add_apply]
  rfl

/-- **THE WEIGHT-SCALED WORD** — the word algebra's scalar law: scaling every
letter's weight by `c` scales the word's pair by `c`. -/
def scaleWord (c : ℚ) {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (W : RealizedCorrespondenceWord V H p) : RealizedCorrespondenceWord V H p :=
  W.map (fun qr => (c * qr.1, qr.2))

/-- **THE SCALE LAW AT THE OPERATOR.** -/
theorem realizedWordPair_cohomology_scaleWord (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) (c : ℚ)
    (W : RealizedCorrespondenceWord V H p) :
    (realizedWordPair (scaleWord c W)).cohomologyOperator =
      c • (realizedWordPair W).cohomologyOperator := by
  induction W with
  | nil =>
    show (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator =
      c • (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator
    simp [CycleClassOperatorPair.zero, realizedWordPair]
  | cons qr W ih =>
    obtain ⟨q, R⟩ := qr
    show (CycleClassOperatorPair.add (CycleClassOperatorPair.smul (c * q) R.operatorPair)
        (realizedWordPair (scaleWord c W))).cohomologyOperator =
      c • ((CycleClassOperatorPair.smul q R.operatorPair).cohomologyOperator +
        (realizedWordPair W).cohomologyOperator)
    simp only [CycleClassOperatorPair.add, CycleClassOperatorPair.smul]
    rw [ih, smul_add, smul_smul]

/-- **THE SCALE COMPATIBILITY.** -/
theorem wordHodgeCompatible_scaleWord (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) (c : ℚ)
    (W : RealizedCorrespondenceWord V H p)
    (hW : WordHodgeCompatible V H p W) :
    WordHodgeCompatible V H p (scaleWord c W) := by
  intro γ
  rw [realizedWordPair_cohomology_scaleWord V H p c W, LinearMap.smul_apply]
  exact Submodule.smul_mem _ c (hW γ)

/-- **THE SCALE OPERATOR LAW.** -/
theorem wordHodgeOperator_scaleWord (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) (c : ℚ)
    (W : RealizedCorrespondenceWord V H p)
    (hW : WordHodgeCompatible V H p W) :
    wordHodgeOperator V H p (scaleWord c W)
        (wordHodgeCompatible_scaleWord V H p c W hW) =
      c • wordHodgeOperator V H p W hW := by
  apply LinearMap.ext
  intro γ
  apply Subtype.ext
  show (realizedWordPair (scaleWord c W)).cohomologyOperator γ.1 =
    (c • wordHodgeOperator V H p W hW) γ
  rw [realizedWordPair_cohomology_scaleWord V H p c W, LinearMap.smul_apply]
  rfl

/-- **THE PACKAGING THEOREM — THE FACTORY'S OWN LAW.**  Every rational
combination of two Hodge-compatible realized words is ONE Hodge-compatible
realized word (the scaled-append word).  With §2's append/scale grammar this
iterates to every finite rational combination: the word algebra does not just
CONTAIN the rational combinations, it IS them. -/
theorem realizedWord_rationalCombination (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) (c₁ c₂ : ℚ)
    (W₁ W₂ : RealizedCorrespondenceWord V H p)
    (h₁ : WordHodgeCompatible V H p W₁) (h₂ : WordHodgeCompatible V H p W₂) :
    ∃ W : RealizedCorrespondenceWord V H p,
      ∃ hW : WordHodgeCompatible V H p W,
        wordHodgeOperator V H p W hW =
          c₁ • wordHodgeOperator V H p W₁ h₁ +
            c₂ • wordHodgeOperator V H p W₂ h₂ :=
  ⟨scaleWord c₁ W₁ ++ scaleWord c₂ W₂,
    wordHodgeCompatible_append V H p _ _
      (wordHodgeCompatible_scaleWord V H p c₁ W₁ h₁)
      (wordHodgeCompatible_scaleWord V H p c₂ W₂ h₂),
    by rw [wordHodgeOperator_append V H p _ _ (wordHodgeCompatible_scaleWord V H p c₁ W₁ h₁)
        (wordHodgeCompatible_scaleWord V H p c₂ W₂ h₂),
      wordHodgeOperator_scaleWord V H p c₁ W₁ h₁,
      wordHodgeOperator_scaleWord V H p c₂ W₂ h₂]⟩

/-! ## §3 The quadric rows (the ruling word factory at the Route C datum) -/

section Quadric

variable (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
  (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
  (α β : RationalSingularCohomology A (2 * m))
  (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
  (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p)
  (Z_A Z_B : codimensionCycles (quadricWorld m).X m)
  (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0)
  (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → codimensionCycles (quadricWorld m).X m))
  (hswap : QuadricRulingSeedSwap m Z_A Z_B)

/-- **THE QUADRIC REALIZED-WORD SUPPLY SPAN** — the factory's product span at
the quadric middle chart (the Route C datum). -/
def quadricWordSupplySpan : Submodule ℚ (Module.End ℚ
    (ClassicalHodgeFiber (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) :=
  RealizedWordSupplySpan (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m

/-- **THE SWAP WORD'S FIBER OPERATOR** — the ruling-swap word (the
unconditional realized word of Route C, `quadricRulingSwapWordC`) read on the
fiber is the ruling basis's swap letter (`quadric_swapLetter_eq`,
`GSTQuadricSupplyDischarge.lean:296-306`). -/
theorem quadricSwapWord_fiberOperator :
    wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
      (wordHodgeCompatible_oneLetterWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)) =
    swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  show wordHodgeOperator (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricOneLetterWord
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)) _ = _
  exact (wordHodgeOperator_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
      (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).trans
    (quadric_swapLetter_eq m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)

/-- **THE SWAP LETTER IS IN THE WORD SUPPLY SPAN** — UNCONDITIONAL (the
corpus's own realized swap word supplies it; no gate). -/
theorem quadricSwapLetter_mem :
    swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap :=
  realizedWordSupplySpan_of_word (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
    ⟨quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap,
      wordHodgeCompatible_oneLetterWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap),
      quadricSwapWord_fiberOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap⟩

/-- **THE IDENTITY WORD'S FIBER OPERATOR** — the genuine diagonal's one-letter
word reads as the identity on the fiber (the diagonal letter is the graph of
the identity with the literal identity operator — UNCONDITIONAL at every
chart). -/
theorem quadricIdentityWord_fiberOperator :
    wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricOneLetterWord (diagonalRealized (V := quadricWorld m)
          (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)))
      (wordHodgeCompatible_oneLetterWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (diagonalRealized (V := quadricWorld m)
          (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m))
        (diagonalRealized_hodgeCompatible (V := quadricWorld m)
          (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m))) =
    (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) := by
  rw [wordHodgeOperator_oneLetterWord _ _ _ _ (diagonalRealized_hodgeCompatible (V := quadricWorld m)
    (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m))]
  apply LinearMap.ext
  intro γ
  apply Subtype.ext
  show LinearMap.id γ.1 = γ.1
  rfl

/-- **THE IDENTITY IS IN THE WORD SUPPLY SPAN** — UNCONDITIONAL (the genuine
diagonal; no gate). -/
theorem quadricIdentityWord_mem :
    (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap :=
  realizedWordSupplySpan_of_word (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
    ⟨quadricOneLetterWord (diagonalRealized (V := quadricWorld m)
        (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)),
      wordHodgeCompatible_oneLetterWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (diagonalRealized (V := quadricWorld m)
          (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m))
        (diagonalRealized_hodgeCompatible (V := quadricWorld m)
          (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)),
      quadricIdentityWord_fiberOperator m A κ α β Z Z_A Z_B hZne hZAB hswap⟩

/-- **THE σ-EQUIVARIANT ROW — THE FACTORY'S FIRST PRODUCT, UNCONDITIONAL.**
Every σ-equivariant operator `a • id + b • swap` — exactly the operator class
whose realized letters exist unconditionally (graphs and their unions, the
corpus's verdict `GSTQuadricRulingLetterSupply.lean:42-44`) — is ONE realized
ruling word: the §2 packaging theorem fed the identity word and the swap
word. -/
theorem quadricSigmaEquivariantWord (a b : ℚ) :
    ∃ W : RealizedCorrespondenceWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hW : WordHodgeCompatible (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W,
        wordHodgeOperator (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W hW =
          a • (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
              (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) +
            b • swapLetter
                (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  obtain ⟨W, hW, hWop⟩ := realizedWord_rationalCombination (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m a b
    (quadricOneLetterWord (diagonalRealized (V := quadricWorld m)
        (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)))
    (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (wordHodgeCompatible_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (diagonalRealized (V := quadricWorld m)
        (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m))
      (diagonalRealized_hodgeCompatible (V := quadricWorld m)
        (H := quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) (p := m)))
    (wordHodgeCompatible_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
      (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap))
  exact ⟨W, hW, by
    rw [hWop, quadricIdentityWord_fiberOperator m A κ α β Z Z_A Z_B hZne hZAB hswap,
      quadricSwapWord_fiberOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap]⟩

/-- **THE E₁₀ GATE'S WORD** — the ruling letter of the E₁₀ gate packaged as
its one-letter word: its fiber operator is the fold letter of the quadric
ruling basis.  The gate is the corpus's named missing lemma's remaining
geometric input (`QuadricRulingLetterRealized`,
`GSTQuadricRulingLetterSupply.lean:545-549`). -/
theorem quadricFoldWord
    (hE₁₀ : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    ∃ W : RealizedCorrespondenceWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hW : WordHodgeCompatible (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W,
        wordHodgeOperator (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W hW =
          foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  obtain ⟨K, hK⟩ := hE₁₀
  exact ⟨quadricOneLetterWord
      (quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK),
    wordHodgeCompatible_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)
      (quadricRulingLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK),
    (wordHodgeOperator_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricRulingLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)
      (quadricRulingLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)).trans
    (quadricRulingLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)⟩

/-- **THE FOLD LETTER IS IN THE WORD SUPPLY SPAN** (under the E₁₀ gate). -/
theorem quadricFoldLetter_mem
    (hE₁₀ : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap := by
  obtain ⟨W, hW, hWop⟩ := quadricFoldWord m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₀
  exact realizedWordSupplySpan_of_word (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m ⟨W, hW, hWop⟩

/-- **THE E₁₁ GATE'S WORD** — the ruling projector letter of the h₁ gate as
its one-letter word: its fiber operator is the diagonal letter `E_{1,1}`. -/
theorem quadricProjWord
    (hE₁₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    ∃ W : RealizedCorrespondenceWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hW : WordHodgeCompatible (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W,
        wordHodgeOperator (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W hW =
          diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 := by
  obtain ⟨K, hK⟩ := hE₁₁
  exact ⟨quadricOneLetterWord
      (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK),
    wordHodgeCompatible_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)
      (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK),
    (wordHodgeOperator_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)
      (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)).trans
    (quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)⟩

/-- **THE PROJECTOR LETTER IS IN THE WORD SUPPLY SPAN** (under the h₁ gate). -/
theorem quadricProjLetter_mem
    (hE₁₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap := by
  obtain ⟨W, hW, hWop⟩ := quadricProjWord m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₁
  exact realizedWordSupplySpan_of_word (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m ⟨W, hW, hWop⟩

/-- **THE E₀₀ GATE'S WORD** — the other diagonal letter as its one-letter
word: its fiber operator is `E_{0,0}`. -/
theorem quadricDiagWord
    (hE₀₀ : QuadricRulingDiagLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    ∃ W : RealizedCorrespondenceWord (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m,
      ∃ hW : WordHodgeCompatible (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W,
        wordHodgeOperator (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m W hW =
          diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 := by
  obtain ⟨K, hK⟩ := hE₀₀
  exact ⟨quadricOneLetterWord
      (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK),
    wordHodgeCompatible_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)
      (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK),
    (wordHodgeOperator_oneLetterWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
      (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)
      (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)).trans
    (quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K hK)⟩

/-- **THE OTHER DIAGONAL LETTER IS IN THE WORD SUPPLY SPAN** (under the h₀
gate). -/
theorem quadricDiagLetter_mem
    (hE₀₀ : QuadricRulingDiagLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap := by
  obtain ⟨W, hW, hWop⟩ := quadricDiagWord m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₀₀
  exact realizedWordSupplySpan_of_word (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m ⟨W, hW, hWop⟩

/-- **THE E₀₁ ROW** — the other off-diagonal matrix unit is the swap minus the
fold, a rational combination of the unconditional swap word and the E₁₀
gate's word. -/
theorem quadricUnit01_mem
    (hE₁₀ : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    chartMatrixUnit (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 1 ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap := by
  have hsplit : chartMatrixUnit
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 1 =
      swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) -
        foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
    simp only [chartMatrixUnit, swapLetter, foldLetter, add_sub_cancel_right]
  rw [hsplit]
  exact Submodule.sub_mem _
    (quadricSwapLetter_mem m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (quadricFoldLetter_mem m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₀)

/-- **THE SATURATION FACTORY LAW — THE KILL.**  Under the two named gates
(the E₁₀ ruling letter and the h₁ ruling projector — the corpus's own gates,
nothing beyond them) EVERY endomorphism of the quadric middle Hodge fiber is
a rational combination of realized ruling words: the four chart matrix units
are word-supplied (E₁₀ by its gate; E₀₁ as the swap minus the fold; E₁₁ by
the h₁ gate; E₀₀ as the identity minus E₁₁ — the word-level Künneth row in
reverse, the identity being the unconditional diagonal word), and every
endomorphism is the matrix-unit double sum
(`end_eq_sum_chartMatrixUnits`,
`GSTCanonicalGraphLetterSupply.lean:202-205`).  Every fold-relevant operator
at the quadric middle chart — every successor fold at every basis, every
D-fold fold letter — is thereby a rational combination of realized ruling
words. -/
theorem quadricWordFactory_saturation
    (hE₁₀ : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (hE₁₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    ∀ T : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m),
      T ∈ quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap := by
  intro T
  rw [end_eq_sum_chartMatrixUnits
    (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) T]
  refine Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  fin_cases j <;> fin_cases k
  · -- (0, 0): E₀₀ = id − E₁₁ (the word-level Künneth row in reverse)
    have hid : (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) =
        chartMatrixUnit (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 0 +
        chartMatrixUnit (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 1 := by
      rw [← diagLetter_eq_chartMatrixUnit
          (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0,
        ← diagLetter_eq_chartMatrixUnit
          (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1]
      exact (diagLetter_sum_eq_id
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)).symm
    change chartMatrixUnit (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 0 ∈ _
    rw [show chartMatrixUnit
          (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 0 =
        (LinearMap.id : Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) -
        chartMatrixUnit (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 1 from by
      rw [hid, add_sub_cancel_right]]
    exact Submodule.sub_mem _
      (quadricIdentityWord_mem m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjLetter_mem m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₁)
  · -- (0, 1): the swap-minus-fold row
    exact quadricUnit01_mem m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₀
  · -- (1, 0): the fold letter is the chart matrix unit E_{1,0}
    exact quadricFoldLetter_mem m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₀
  · -- (1, 1): the projector letter is the chart matrix unit E_{1,1}
    exact quadricProjLetter_mem m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₁

/-- **THE FOLD ROW — EVERY RANK, EVERY BASIS.**  Under the two gates, the
successor fold at EVERY basis of the quadric middle fiber — hence every
fold-relevant operator of the D-fold machinery at the middle chart — is a
rational combination of realized ruling words. -/
theorem quadric_successorFold_wordSupply
    (hE₁₀ : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (hE₁₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ (ClassicalHodgeFiber (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)) :
    successorFold n b b.coord ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap :=
  quadricWordFactory_saturation m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₀ hE₁₁
    (successorFold n b b.coord)

/-- **THE NAMED SUPPLY ROW IN WORD FORM** — the residual's SUPPLY conjunct at
the quadric ruling basis (rank two: the fold is the single off-diagonal
letter, `fold_two_eq`), supplied as a rational combination of realized ruling
words under the E₁₀ gate alone. -/
theorem quadric_supply_wordForm
    (hE₁₀ : QuadricRulingLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    successorFold 1 (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap).coord ∈
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap := by
  rw [fold_two_eq]
  exact quadricFoldLetter_mem m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap hE₁₀

/-- **THE LETTER FORM IMPLIES THE WORD FORM** — the corpus's letter-level
supply conjunct implies the word-level one at the quadric middle chart
(`supplySpan_le_realizedWordSupplySpan` at the datum). -/
theorem quadric_supplySpan_le_wordSpan :
    SupplySpan (quadricWorld m) (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m ≤
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap :=
  supplySpan_le_realizedWordSupplySpan (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m

/-! ## §4 The composed-word column + word-naturality (the cycle-class
compatibility carried by the words' own squares) -/

/-- **THE WORD-NATURALITY RECEIPT** — every realized word at the quadric
datum commutes with the middle cycle class: the pair's own square
(`CycleClassOperatorPair.cycleClass_cycleOperator`,
`GSTClassicalHodgeCycleOperatorNaturality.lean:69-76`).  This is the
cycle-class compatibility of the factory's every product. -/
theorem quadricRealizedWord_natural
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (Zc : codimensionCycles (quadricWorld m).X m) :
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        ((realizedWordPair W).cycleOperator Zc) =
      (realizedWordPair W).cohomologyOperator
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m Zc) :=
  (realizedWordPair W).cycleClass_cycleOperator Zc

/-- **THE WORD-RANGE RECEIPT** — every realized word at the quadric datum
stabilizes the middle cycle-class range (`realizedWord_range_stable`,
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:265-271`). -/
theorem quadricRealizedWord_range_stable
    (W : RealizedCorrespondenceWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :
    ∀ x, x ∈ LinearMap.range
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m) →
      (realizedWordPair W).cohomologyOperator x ∈
        LinearMap.range
          ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m) :=
  realizedWord_range_stable W

/-- **THE SANDWICH WORD FAMILY** — the fiber operators of the three realized
ruling words of the composed-word sandwich (the E₁₁-word, the swap-word, the
E₀₀-word), indexed for the corpus's `word` grammar
(`GSTCompositionDFoldGeneralization.word:137-139`, head outermost).  Every
entry is BY CONSTRUCTION the Hodge operator of a realized ruling word. -/
noncomputable def quadricSandwichOps
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    Fin 3 → Module.End ℚ (ClassicalHodgeFiber (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :=
  fun i => if i = 0 then
      wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricOneLetterWord
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
        (wordHodgeCompatible_oneLetterWord (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
          (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
    else if i = 1 then
      wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
        (wordHodgeCompatible_oneLetterWord (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
          (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap))
    else
      wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricOneLetterWord
          (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀))
        (wordHodgeCompatible_oneLetterWord (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)
          (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀))

theorem quadricSandwichOps_zero
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    quadricSandwichOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀ 0 =
      diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 1 := by
  show (if (0 : Fin 3) = 0 then
      wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricOneLetterWord
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
        (wordHodgeCompatible_oneLetterWord (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
          (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
      else if (0 : Fin 3) = 1 then
        wordHodgeOperator (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
          (wordHodgeCompatible_oneLetterWord (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
            (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
            (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap))
      else
        wordHodgeOperator (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricOneLetterWord
            (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀))
          (wordHodgeCompatible_oneLetterWord (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
            (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)
            (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)))
    = _
  rw [if_pos rfl]
  exact (wordHodgeOperator_oneLetterWord (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
    (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
    (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)).trans
    (quadricProjLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)

theorem quadricSandwichOps_one
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    quadricSandwichOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀ 1 =
      swapLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) := by
  show (if (1 : Fin 3) = 0 then
      wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricOneLetterWord
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
        (wordHodgeCompatible_oneLetterWord (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
          (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
      else if (1 : Fin 3) = 1 then
        wordHodgeOperator (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
          (wordHodgeCompatible_oneLetterWord (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
            (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
            (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap))
      else
        wordHodgeOperator (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricOneLetterWord
            (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀))
          (wordHodgeCompatible_oneLetterWord (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
            (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)
            (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)))
    = _
  rw [if_neg (by decide : ¬((1 : Fin 3) = (0 : Fin 3))), if_pos rfl]
  exact quadricSwapWord_fiberOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap

theorem quadricSandwichOps_two
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    quadricSandwichOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀ 2 =
      diagLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) 0 := by
  show (if (2 : Fin 3) = 0 then
      wordHodgeOperator (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
        (quadricOneLetterWord
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
        (wordHodgeCompatible_oneLetterWord (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricProjLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁)
          (quadricProjLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁))
      else if (2 : Fin 3) = 1 then
        wordHodgeOperator (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricRulingSwapWordC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
          (wordHodgeCompatible_oneLetterWord (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
            (quadricRulingSwapLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
            (quadric_swapLetter_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap))
      else
        wordHodgeOperator (quadricWorld m)
          (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
          (quadricOneLetterWord
            (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀))
          (wordHodgeCompatible_oneLetterWord (quadricWorld m)
            (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
            (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)
            (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)))
    = _
  rw [if_neg (by decide : ¬((2 : Fin 3) = (0 : Fin 3))),
    if_neg (by decide : ¬((2 : Fin 3) = (1 : Fin 3)))]
  exact (wordHodgeOperator_oneLetterWord (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m
    (quadricDiagLetterC m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)
    (quadricDiagLetterC_hodgeCompatible m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)).trans
    (quadricDiagLetterC_hodgeOperator m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₀ hK₀)

/-- **THE COMPOSED-WORD SANDWICH ROW — THE FOLD IS A COMPOSED WORD OF REALIZED
RULING WORDS.**  The fold letter of the quadric ruling basis is the corpus's
sandwich word `word F [0, 1, 2] = F 0 ∘ F 1 ∘ F 2`
(`GSTCompositionDFoldGeneralization.sandwich_word`,
`GSTQuadricCompositionSupply.quadric_offdiag_sandwich:231-237`) at the word
family of §4: the E₁₁-word, the swap-word, the E₀₀-word.  The composed-word
algebra REACHES the fold letter through realized words alone; realizing the
composed word as ONE letter remains the corpus's S1 seam
(`PairwiseCompositeRealized`), NEVER assumed here. -/
theorem quadricFoldLetter_composedWord
    (K₁ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₁ : K₁.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricProjOperator m A α β hαβ))
    (K₀ : FiniteClosedCorrespondence (quadricWorld m))
    (hK₀ : K₀.RealizesAmbientOnPoints
      (H := quadricHodgeDataC m A κ α β Z Z_A Z_B hZne hZAB hswap)
      (quadricDiagOperator m A α β hαβ)) :
    word (quadricSandwichOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀)
        [0, 1, 2] =
      foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :=
  sandwich_word (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (quadricSandwichOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀)
    (quadricSandwichOps_zero m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀)
    (quadricSandwichOps_one m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀)
    (quadricSandwichOps_two m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap K₁ hK₁ K₀ hK₀)

/-- **THE GATE FORM OF THE COMPOSED-WORD ROW** — at the two diagonal gates the
composed-word sandwich exists verbatim (the geometry of the gates chosen,
nothing beyond them). -/
theorem quadricFoldLetter_composedWord_of_gates
    (hE₁₁ : QuadricRulingProjLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap)
    (hE₀₀ : QuadricRulingDiagLetterRealized m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :
    word (quadricSandwichOps m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
        (Classical.choose hE₁₁) (Classical.choose_spec hE₁₁)
        (Classical.choose hE₀₀) (Classical.choose_spec hE₀₀)) [0, 1, 2] =
      foldLetter (quadricRulingBasis m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap) :=
  quadricFoldLetter_composedWord m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap
    (Classical.choose hE₁₁) (Classical.choose_spec hE₁₁)
    (Classical.choose hE₀₀) (Classical.choose_spec hE₀₀)

/-- **THE D-FOLD COMPOSED-WORD LAW AT THE QUADRIC** — at the quadric datum,
every response wave of the pairing-carried D-fold program of a realized-word
letter family is a rational combination of composed pair-words applied to
births (`pairProgram_response_mem`,
`GSTCompositionDFoldGeneralization.lean:348-357`, instantiated). -/
theorem quadricPairProgram_response_mem {I D : Type*}
    (words : D → RealizedCorrespondenceWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (sources : D → I → codimensionCycles (quadricWorld m).X m)
    (schedule : ℕ → D) (n : ℕ) :
    ((pairProgram (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m I D
        (fun d => realizedWordPair (words d)) sources).response schedule n).2 ∈
      pairWordSpan (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m I D
        (fun d => realizedWordPair (words d)) sources :=
  pairProgram_response_mem (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m I D
    (fun d => realizedWordPair (words d)) sources schedule n

/-- **THE D-FOLD PAIRING LAW AT THE QUADRIC** — the wave's cycle class is the
SAME rational combination read on the Betti side, because the composed words'
squares commute — the word-naturality carrying the cycle-class compatibility
(`pairProgram_responseClass_mem`, `:395-413`, instantiated). -/
theorem quadricPairProgram_responseClass_mem {I D : Type*}
    (words : D → RealizedCorrespondenceWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (sources : D → I → codimensionCycles (quadricWorld m).X m)
    (schedule : ℕ → D) (n : ℕ) :
    (pairProgram (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m I D
        (fun d => realizedWordPair (words d)) sources).responseClass schedule n ∈
      pairWordClassSpan (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m I D
        (fun d => realizedWordPair (words d)) sources :=
  pairProgram_responseClass_mem (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m I D
    (fun d => realizedWordPair (words d)) sources schedule n

/-- **THE SINGLE-CHART NAVIGATION LAW AT THE QUADRIC** — every composed
pair-word of a realized-word letter family commutes with the middle cycle
class (`pairWord_natural`, `:419-425`, instantiated — the shadow of
`Route.canonical_square` at the quadric's ruling words). -/
theorem quadricPairWord_natural {I D : Type*}
    (words : D → RealizedCorrespondenceWord (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)
    (sources : D → I → codimensionCycles (quadricWorld m).X m)
    (w : List D) (z : codimensionCycles (quadricWorld m).X m) :
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m
        ((composedWord (fun d => realizedWordPair (words d)) w).cycleOperator z) =
      (composedWord (fun d => realizedWordPair (words d)) w).cohomologyOperator
        ((quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap).cycleClass m z) :=
  pairWord_natural (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m I D
    (fun d => realizedWordPair (words d)) sources w z

/-- **THE S1-SEAM BRIDGE AT THE QUADRIC** — under the corpus's named S1 input
(`PairwiseCompositeRealized`, `GSTCorrespondenceComp.lean:284-287`) every
composition word of Hodge letters crosses into the realized-word supply span:
composition words become single letters (`wordSupplySpan_le_supplySpan`),
letters become one-letter words (§1).  The composed-word column thereby lands
in the SAME factory span — the seam carried openly, never assumed away. -/
theorem wordSupplySpan_le_quadricWordSupplySpan
    (h : PairwiseCompositeRealized (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m) :
    WordSupplySpan (quadricWorld m)
        (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m ≤
      quadricWordSupplySpan m A κ α β Z Z_A Z_B hZne hZAB hswap :=
  (wordSupplySpan_le_supplySpan (quadricWorld m)
    (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m h).trans
    (supplySpan_le_realizedWordSupplySpan (quadricWorld m)
      (quadricDatum m A κ α β Z Z_A Z_B hZne hZAB hswap) m)

end Quadric

/-! ## Receipts (the audit law: `#check`/`#print axioms` on every theorem) -/

#check @GSTWordAlgebraSupplyFactory.WordHodgeCompatible
#check @GSTWordAlgebraSupplyFactory.wordHodgeOperator
#check @GSTWordAlgebraSupplyFactory.RealizedWordSupplySpan
#check @GSTWordAlgebraSupplyFactory.realizedWordSupplySpan_of_word
#check @GSTWordAlgebraSupplyFactory.wordHodgeCompatible_oneLetterWord
#check @GSTWordAlgebraSupplyFactory.wordHodgeOperator_oneLetterWord
#check @GSTWordAlgebraSupplyFactory.diagonalRealized_hodgeCompatible
#check @GSTWordAlgebraSupplyFactory.supplySpan_le_realizedWordSupplySpan
#check @GSTWordAlgebraSupplyFactory.realizedWordPair_cohomology_append
#check @GSTWordAlgebraSupplyFactory.wordHodgeCompatible_append
#check @GSTWordAlgebraSupplyFactory.wordHodgeOperator_append
#check @GSTWordAlgebraSupplyFactory.scaleWord
#check @GSTWordAlgebraSupplyFactory.realizedWordPair_cohomology_scaleWord
#check @GSTWordAlgebraSupplyFactory.wordHodgeCompatible_scaleWord
#check @GSTWordAlgebraSupplyFactory.wordHodgeOperator_scaleWord
#check @GSTWordAlgebraSupplyFactory.realizedWord_rationalCombination
#check @GSTWordAlgebraSupplyFactory.quadricWordSupplySpan
#check @GSTWordAlgebraSupplyFactory.quadricSwapWord_fiberOperator
#check @GSTWordAlgebraSupplyFactory.quadricSwapLetter_mem
#check @GSTWordAlgebraSupplyFactory.quadricIdentityWord_fiberOperator
#check @GSTWordAlgebraSupplyFactory.quadricIdentityWord_mem
#check @GSTWordAlgebraSupplyFactory.quadricSigmaEquivariantWord
#check @GSTWordAlgebraSupplyFactory.quadricFoldWord
#check @GSTWordAlgebraSupplyFactory.quadricFoldLetter_mem
#check @GSTWordAlgebraSupplyFactory.quadricProjWord
#check @GSTWordAlgebraSupplyFactory.quadricProjLetter_mem
#check @GSTWordAlgebraSupplyFactory.quadricDiagWord
#check @GSTWordAlgebraSupplyFactory.quadricDiagLetter_mem
#check @GSTWordAlgebraSupplyFactory.quadricUnit01_mem
#check @GSTWordAlgebraSupplyFactory.quadricWordFactory_saturation
#check @GSTWordAlgebraSupplyFactory.quadric_successorFold_wordSupply
#check @GSTWordAlgebraSupplyFactory.quadric_supply_wordForm
#check @GSTWordAlgebraSupplyFactory.quadric_supplySpan_le_wordSpan
#check @GSTWordAlgebraSupplyFactory.quadricRealizedWord_natural
#check @GSTWordAlgebraSupplyFactory.quadricRealizedWord_range_stable
#check @GSTWordAlgebraSupplyFactory.quadricSandwichOps
#check @GSTWordAlgebraSupplyFactory.quadricSandwichOps_zero
#check @GSTWordAlgebraSupplyFactory.quadricSandwichOps_one
#check @GSTWordAlgebraSupplyFactory.quadricSandwichOps_two
#check @GSTWordAlgebraSupplyFactory.quadricFoldLetter_composedWord
#check @GSTWordAlgebraSupplyFactory.quadricFoldLetter_composedWord_of_gates
#check @GSTWordAlgebraSupplyFactory.quadricPairProgram_response_mem
#check @GSTWordAlgebraSupplyFactory.quadricPairProgram_responseClass_mem
#check @GSTWordAlgebraSupplyFactory.quadricPairWord_natural
#check @GSTWordAlgebraSupplyFactory.wordSupplySpan_le_quadricWordSupplySpan

#print axioms GSTWordAlgebraSupplyFactory.diagonalRealized_hodgeCompatible
#print axioms GSTWordAlgebraSupplyFactory.realizedWordSupplySpan_of_word
#print axioms GSTWordAlgebraSupplyFactory.wordHodgeCompatible_oneLetterWord
#print axioms GSTWordAlgebraSupplyFactory.wordHodgeOperator_oneLetterWord
#print axioms GSTWordAlgebraSupplyFactory.supplySpan_le_realizedWordSupplySpan
#print axioms GSTWordAlgebraSupplyFactory.realizedWordPair_cohomology_append
#print axioms GSTWordAlgebraSupplyFactory.wordHodgeCompatible_append
#print axioms GSTWordAlgebraSupplyFactory.wordHodgeOperator_append
#print axioms GSTWordAlgebraSupplyFactory.realizedWordPair_cohomology_scaleWord
#print axioms GSTWordAlgebraSupplyFactory.wordHodgeCompatible_scaleWord
#print axioms GSTWordAlgebraSupplyFactory.wordHodgeOperator_scaleWord
#print axioms GSTWordAlgebraSupplyFactory.realizedWord_rationalCombination
#print axioms GSTWordAlgebraSupplyFactory.quadricSwapWord_fiberOperator
#print axioms GSTWordAlgebraSupplyFactory.quadricSwapLetter_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricIdentityWord_fiberOperator
#print axioms GSTWordAlgebraSupplyFactory.quadricIdentityWord_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricSigmaEquivariantWord
#print axioms GSTWordAlgebraSupplyFactory.quadricFoldWord
#print axioms GSTWordAlgebraSupplyFactory.quadricFoldLetter_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricProjWord
#print axioms GSTWordAlgebraSupplyFactory.quadricProjLetter_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricDiagWord
#print axioms GSTWordAlgebraSupplyFactory.quadricDiagLetter_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricUnit01_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricWordFactory_saturation
#print axioms GSTWordAlgebraSupplyFactory.quadric_successorFold_wordSupply
#print axioms GSTWordAlgebraSupplyFactory.quadric_supply_wordForm
#print axioms GSTWordAlgebraSupplyFactory.quadric_supplySpan_le_wordSpan
#print axioms GSTWordAlgebraSupplyFactory.quadricRealizedWord_natural
#print axioms GSTWordAlgebraSupplyFactory.quadricRealizedWord_range_stable
#print axioms GSTWordAlgebraSupplyFactory.quadricSandwichOps_zero
#print axioms GSTWordAlgebraSupplyFactory.quadricSandwichOps_one
#print axioms GSTWordAlgebraSupplyFactory.quadricSandwichOps_two
#print axioms GSTWordAlgebraSupplyFactory.quadricFoldLetter_composedWord
#print axioms GSTWordAlgebraSupplyFactory.quadricFoldLetter_composedWord_of_gates
#print axioms GSTWordAlgebraSupplyFactory.quadricPairProgram_response_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricPairProgram_responseClass_mem
#print axioms GSTWordAlgebraSupplyFactory.quadricPairWord_natural
#print axioms GSTWordAlgebraSupplyFactory.wordSupplySpan_le_quadricWordSupplySpan

end GSTWordAlgebraSupplyFactory

end -- noncomputable section
