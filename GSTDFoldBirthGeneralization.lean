/-
Copyright 2026. The HC-Proof campaign. All rights reserved.
-/
import Mathlib
import GSTPersistentDFold
import GSTCompositionStrike
import GSTCompositionDFoldGeneralization
import GSTCompositionDFoldEscape
import GSTRecursiveDFoldSource
import GSTBirthIntegralExactness

/-!
# R9-V11 — THE C01 D-FOLD BIRTH GENERALIZATION (ROUND-5 Task 4's investigation clause)

**Strike R9-V11 of the GST Hodge campaign (Wave-29, one-round swarm).**
ROUND-5 Task 4, verbatim clause
(`research/proof-assembly/ROUND5-DIRECTIVE.md:66`):

> "Investigate whether this mechanism generalizes through the owner's D-FOLD
> RECURSION and GRAPH-NAVIGATION LAWS."

The mechanism: the compose-through-rulings escape — `P₁ ∘ S ∘ P₀ = E₁₀`
(`GSTCompositionStrike.offdiagUnit_sandwich`, `:229-232`; realized at the
pairing algebra by `GSTRulingProjectorsRealized`; the composed word of the
ruling letters at `GSTCompositionDFoldEscape.rulingComposite_is_composedWord`,
`:447`).  The COMPOSITION side of the generalization is landed:

* W5-I (`GSTCompositionDFoldGeneralization`): the D-fold recursion's response
  waves live in composed-word spans of the chart's pairing letters;
* R6-B18 (`GSTCompositionDFoldEscape`): the depth-indexed budget law (live
  cutoff + label budget, `response_mem_prefixBoundedWordSpan`, `:219`) and the
  escape verdict at every depth (`fold_escape_verdict`, `:402`).

**THIS MODULE LANDS THE BIRTH SIDE — the missing half of the clause.**  The
C01 lineage (`GSTFundamentalClassAboveWeightZero`, the weight-`p ≥ 1`
fundamental class BORN at the components through the owner's minted birth
schedule; its arbitrary-`V` twin R9-V10 with the depth-one minting seam
`DFoldComponentBirthData`) reads the birth at DEPTH ONE.  The recursive
source engine (`GSTRecursiveDFoldSource.FoldSourceState`) demands the step
law `hstep` — each fold step either MINTS a cycle outside the previously
produced lattice or grows the charge-free sector.  The investigation clause
asks whether the composed-word channel is the MINTING CHANNEL of that
recursion.  THE VERDICT — YES, WITH THE SEAMS NAMED:

## §0 The graph-navigation birth channel

`Edge`: one realized spectral edge — the corpus's
`GSTAllNConnectedCurvatureBirth.native_source_of_realized_spectral_edge`
(`:250-266`) hypothesis bundle, restated as a structure: a two-letter
composed native channel `nativeProjector ∘ nativeMix` with its Betti twin,
the two naturality squares (`hproject`/`hmix` — the `CrossWorldEdge.
class_natural` square, `GSTCardinalConnectedNavigation.lean:47-49`), a
nonzero weight, and the spectral edge law
`bettiProjector (bettiMix e) = weight • f`.  `Route`: the birth route — a
finite chain of edges (the twin of `GSTCardinalConnectedNavigation.Route`,
`refl`/`extend` → `nil`/`cons`).  `edgeMint`: the normalized depth-2
composed-word mint (the corpus's own witness
`weight⁻¹ • nativeProjector (nativeMix source)`).  `exists_mint_of_route`:
**THE ROUTE MINTING LAW** — along every finite route of realized spectral
edges, the terminal target vector is the class of an ACTUAL native cycle
minted from the seed, by induction through the edges (each step the corpus's
own one-edge construction).  `Route.canonical_square` (`:71`) transports
the class of a KNOWN source along the route; this law manufactures the
SOURCE from the terminal class — the source-BIRTH side of the same square.

## §1 The D-fold word channel (the C01 crown at word depth)

`programEdge`: **THE BRIDGE BETWEEN THE TWIN LINEAGES** — a D-fold program's
own two-fold schedule `(d₀, d₁)` IS a realized spectral edge: the naturality
squares come FREE from `Program.naturality`, the weight and the spectral
edge law are the Betti-side readout
`bettiFold d₀ (bettiFold d₁ e) = weight • f`.
`programEdge_wordChannel_class`: the depth-2 composed fold word
`foldWord P [d₀, d₁]` mints the spectral edge's target — the
compose-through-rulings mechanism as a BIRTH, at the program's own letters.
`foldWord_square`: the exact word-channel square — for EVERY word `w`, the
class of the composed fold word's value is the SAME word read on the Betti
folds (`cl ∘ word nativeFold w = word bettiFold w ∘ cl` — the D-fold
program's own `Route.canonical_square`).  `bornWord`: a composed word applied
to a birth — the generator of the depth-indexed spans.  `bornWord_class`:
the EXACT depth-`p` crown — the class of the born word cycle IS the word
channel read on the Betti birth (the C01 crown `componentBirthClass` is the
empty-word slice, `cl (birth d s) = bettiBirth d s`, definitional).
`bornWord_seed_class` / `bornWord_mint_ne_zero`: **THE MULTI-FOLD MINTING
LAW** — R9-V10's depth-one seam `DFoldComponentBirthData.mints`
(`channel x (seed (address x)) ≠ 0`, its NOTES §5 seam 1 / §6 seam) at WORD
depth: if the composed-word channel mints the seed's class nonzero, the born
word cycle's class IS that mint — nonzero.  The minting law at depth `p` is
EXACTLY the composed-word channel's nonvanishing on the seed.

## §2 The word-birth produced lattice (the multi-fold `P n` layers)

`wordBirthLattice`: the ℤ-span of the word-minted cycles — composed fold
words applied to scheduled births, under the R6-B18 label budget
`w.length + j + 1 ≤ n` with the live cutoff carried by the schedule.  This
is the produced lattice the D-fold recursion ACTUALLY generates: the
depth-`n` response waves are combinations of exactly these generators
(R6-B18's `response_mem_prefixBoundedWordSpan`, cited), while the landed
`integralBirthLattice` (R6-B01, `GSTBirthIntegralExactness.lean:123-132`)
spans only the RAW births — the depth-one C01 lattice.  The receipts:
`wordBirthLattice_mono` (produced cycles accumulate),
`birth_mem_wordBirthLattice` (every raw birth is the empty-word mint — the
depth-one lattice sits inside),
`integralBirthLattice_le_wordBirthLattice` (the C01/V10 produced lattice is
EXTENDED, never contradicted, by the multi-fold lattice),
`bornWord_mem_wordBirthLattice` (every budget-respecting word-mint is
marked — the marking is GREEN at this lattice, by construction), and
`foldSourceState_of_wordBirthLattice`: the multi-fold lattice IS the owner's
`FoldSourceState.P` layers (the R6-B01 closure, lifted from raw births to
word mints; the Bockstein charge, the recycled sector and the fold
alternative carried OPENLY, exactly as the corpus declares them,
`GSTRecursiveDFoldSource.lean:22-26`).

## §3 The production-step certification (the escape ⇒ the mint is new)

`cycle_not_mem_of_class_escape` + `isProdStep_of_mint_escape`: if a minted
cycle is marked in `P (n + 1)` and its class escapes the classes of every
cycle of `P n`, the step is a PRODUCTION STEP — the honest
`fold_step_production_of_escape` (`GSTRecursiveDFoldSource.lean:328-343`)
lifted from the successor-fold frame span to the produced lattice.  The
compose-through-rulings escape (the mint's class off the previous classes)
IS the production branch of the owner's fold alternative.
`isProdStep_of_wordMint_escape`: at the word lattice the marking is green
(§2), so THE ESCAPE IS THE ONLY GEOMETRIC INPUT.  `prodCount_eq_of_all_prod`
/ `growCount_zero_of_all_prod`: in a world where every step's mint escapes,
the recursion runs ENTIRELY on the production branch — `prodCount S n = n`,
`growCount S n = 0` — the charge-free sector never fires.

## §4 The verdict

`dfold_production_of_route`: seed + route + marking + escape ⇒ production
step — the generalization assembly.  `dfold_birth_generalization`: the same
at the word lattice, with the step-count receipt.  `dfold_all_depth_production`:
**THE CROWN** — when every depth's word-mint escapes (the compose-through-
rulings channel supplied at every step), the recursive D-fold source is an
ALL-PRODUCTION world: every step mints, the production count is the depth,
the growth count is zero, and the owner's termination bound
(`fold_termination_bound`, `GSTRecursiveDFoldSource.lean:237-246`) holds at
charge height `h = 0` — bounded charge recycling never even engages.

## The honest boundaries (carried openly, never discharged here)

* **THE ESCAPE** (`hesc`): the mint's class off the previous lattice's
  classes — the lattice-side content of the compose-through-rulings escape.
  At the ruling basis the operator-side escape is landed
  (`fold_escape_verdict`: the fold letter dead at the depth-1 letter span,
  captured at every depth ≥ 3); the lattice-side escape at the produced
  layers is the named input here.
* **THE MARKING** (`hmark` at the route, `hS` at the word lattice): the
  lattice marks the mints.  Green at the word lattice for budget-respecting
  word-mints; the route's scalar-normalized mints carry the marking openly
  at abstract lattices.
* **THE GEOMETRIC INPUTS** (`delta`/`hexact`/`K`/`hstep` in the §2 closure):
  the corpus's own open carry, verbatim from `GSTRecursiveDFoldSource`.
* **THE EDGE REALIZATION**: the spectral edge law at a concrete chart —
  the `strictNativeFrame` route (`fold_step_word_realization`,
  `GSTRecursiveDFoldSource.lean:366-376`) and the curvature-edge realization
  (`native_source_of_realized_spectral_edge`; the channel-shift injectivity
  line `GSTAllNConnectedCurvatureBirth.lean:138-148`).  The concrete
  `CrossWorldEdge` instantiation of the route stays the W5-I §6 deferral —
  this module consumes the navigation law at the law-shape level.
* **THE S1 RETURN**: the composed-word channel's return to single realized
  letters rides the corpus's named seam `PairwiseCompositeRealized`
  (`boundedHodgeWordSpan_le_supplySpan`, `GSTCompositionDFoldEscape.lean:485`)
  — untouched, carried as the corpus carries it.  At an ECS chart the
  composition route is dead at every depth
  (`successorFold_not_mem_endWordSpan_of_isEcs`, `:385`) — the minting
  channel makes no claim there.

Every statement is proved unconditionally except the named inputs above,
which are hypotheses of the theorems that consume them — carried openly,
never assumed away.  Zero placeholder tokens, zero kernel bridges, zero new
assumptions.  The CI lane owns the kernel check (repo law).
-/

set_option maxHeartbeats 4000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricTargetSpace
open GSTGeometricTargetSpaceExtension
open GSTPersistentDFold
open GSTPermanentGeometryReserve
open GSTRecursiveDFoldSource
open GSTCompositionDFoldGeneralization

namespace GSTDFoldBirthGeneralization

universe u v w x

/-! ## §0 The graph-navigation birth channel -/

section Channel

variable {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

/-- **ONE REALIZED SPECTRAL EDGE** — the corpus's one-edge source-birth
hypothesis bundle (`GSTAllNConnectedCurvatureBirth.
native_source_of_realized_spectral_edge`, `:250-266`), restated as a
structure: a two-letter composed native channel `nativeProjector ∘
nativeMix` with its Betti twin, the two class-naturality squares (the
`CrossWorldEdge.class_natural` square of the navigation laws,
`GSTCardinalConnectedNavigation.lean:47-49`), a nonzero spectral weight, and
the edge law `bettiProjector (bettiMix e) = weight • f`.  The target
vectors `e f : B` are the edge's channel addresses. -/
structure Edge (e f : B) where
  /-- The native projector letter of the composed channel. -/
  nativeProjector : Module.End ℚ A
  /-- The native mixing letter of the composed channel. -/
  nativeMix : Module.End ℚ A
  /-- The Betti projector letter. -/
  bettiProjector : Module.End ℚ B
  /-- The Betti mixing letter. -/
  bettiMix : Module.End ℚ B
  /-- The projector square commutes with the class read. -/
  hproject : ∀ z : A, cl (nativeProjector z) = bettiProjector (cl z)
  /-- The mixing square commutes with the class read. -/
  hmix : ∀ z : A, cl (nativeMix z) = bettiMix (cl z)
  /-- The spectral weight of the edge. -/
  weight : ℚ
  /-- The weight is nonzero — the edge is live. -/
  hweight : weight ≠ 0
  /-- The spectral edge law: the composed Betti channel mints `weight • f`
  from the address `e`. -/
  hedge : bettiProjector (bettiMix e) = weight • f

/-- **THE BIRTH ROUTE** — a finite chain of realized spectral edges, the
birth-side twin of the navigation `Route`
(`GSTCardinalConnectedNavigation.Route`, `refl`/`extend` at `:57-60`; here
`nil`/`cons`, edge first in application order).  `Route e f` carries the
channel addresses from `e` to `f` through the edges. -/
inductive Route : B → B → Type (max w x) where
  /-- The trivial route at one address. -/
  | nil {e : B} : Route e e
  /-- One edge, then the rest of the route. -/
  | cons {e f g : B} (edge : Edge (cl := cl) e f) (rest : Route f g) : Route e g

/-- **THE NORMALIZED DEPTH-2 COMPOSED-WORD MINT** — the corpus's own witness
`weight⁻¹ • nativeProjector (nativeMix source)`
(`GSTAllNConnectedCurvatureBirth.lean:263`): the two-letter composed native
channel applied to the seed, normalized by the live spectral weight. -/
def edgeMint (edge : Edge (cl := cl) e f) (seed : A) : A :=
  edge.weight⁻¹ • edge.nativeProjector (edge.nativeMix seed)

/-- **THE RAW DEPTH-2 WORD-CHANNEL READOUT.**  The class of the composed
native word `nativeProjector ∘ nativeMix` at the seed is the composed Betti
word at the seed's class — by the edge's own two naturality squares — and
the edge law reads it as `weight • f`.  This is the compose-through
mechanism as a birth readout: the two-letter channel mints the spectral
target, before normalization. -/
theorem edge_wordChannel_class (edge : Edge (cl := cl) e f) (seed : A)
    (hseed : cl seed = e) :
    cl (edge.nativeProjector (edge.nativeMix seed)) = edge.weight • f := by
  rw [edge.hproject, edge.hmix seed, hseed]
  exact edge.hedge

/-- **THE EDGE MINT'S CLASS IS THE TARGET.**  The normalized depth-2
composed-word mint carries exactly the edge's target address: the corpus's
one-edge source-birth law, re-derived at the structure (the same
`map_smul`/`smul_smul`/`inv_mul_cancel₀` closing chain,
`GSTAllNConnectedCurvatureBirth.lean:262-266`). -/
theorem edgeMint_class (edge : Edge (cl := cl) e f) (seed : A) (hseed : cl seed = e) :
    cl (edgeMint edge seed) = f := by
  show cl (edge.weight⁻¹ • edge.nativeProjector (edge.nativeMix seed)) = f
  rw [map_smul, edge_wordChannel_class edge seed hseed, smul_smul,
    inv_mul_cancel₀ edge.hweight, one_smul]

/-- **THE ROUTE MINTING LAW.**  Along every finite route of realized
spectral edges, the terminal address is the class of an ACTUAL native cycle
minted from the seed — induction through the edges, each step the one-edge
mint.  `Route.canonical_square` (`GSTCardinalConnectedNavigation.lean:71`)
transports the class of a KNOWN source along a navigation route; this law
MANUFACTURES the source at the terminal address — the source-birth side of
the same square, at every route depth (each edge a depth-2 composed word,
the whole route a depth-`2·length` composed-word channel, scalar-normalized
edge by edge). -/
theorem exists_mint_of_route : ∀ {e f : B} (r : Route (cl := cl) e f),
    ∀ (seed : A), cl seed = e → ∃ born : A, cl born = f := by
  intro e f r
  induction r with
  | nil => exact fun seed hseed => ⟨seed, hseed⟩
  | cons edge rest ih =>
    intro seed hseed
    exact ih (edgeMint edge seed) (edgeMint_class edge seed hseed)

end Channel

/-! ## §1 The D-fold word channel (the C01 crown at word depth) -/

section Program

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

/-- `foldWord` IS the composed word of the native folds — the definitional
receipt, minted so every later `rw` crosses the `foldWord`/`word` boundary
syntactically. -/
theorem foldWord_eq_word (P : GSTPersistentDFold.Program I D A B cl)
    (w : List D) :
    foldWord P w = word P.nativeFold w :=
  rfl

/-- **THE WORD-CHANNEL SQUARE.**  For EVERY composed fold word, the class of
the word's value is the SAME word read on the Betti folds — the D-fold
program's own `Route.canonical_square`, at every word depth, by induction
through the letters (`word_cons` + `naturality`, the R6-B18 §0 induction
shape). -/
theorem foldWord_square (P : GSTPersistentDFold.Program I D A B cl)
    (w : List D) (z : A) :
    cl ((word P.nativeFold w) z) = (word P.bettiFold w) (cl z) := by
  induction w with
  | nil => simp only [word_nil, LinearMap.id_apply]
  | cons d' w ih =>
    rw [word_cons, word_cons, LinearMap.comp_apply, LinearMap.comp_apply,
      P.naturality d', ih]

/-- **THE BRIDGE BETWEEN THE TWIN LINEAGES.**  A D-fold program's own
two-fold schedule `(d₀, d₁)` IS a realized spectral edge: the native channel
is `nativeFold d₀ ∘ nativeFold d₁` (the depth-2 composed fold word), the
Betti channel is `bettiFold d₀ ∘ bettiFold d₁`, the two naturality squares
come FREE from `Program.naturality` (`GSTPersistentDFoldCore.lean:50`), and
the spectral edge law is the Betti-side readout.  The graph-navigation
edges are the D-fold program's fold pairs; the route is the schedule. -/
def programEdge (P : GSTPersistentDFold.Program I D A B cl) (d₀ d₁ : D)
    (e f : B) (weight : ℚ) (hweight : weight ≠ 0)
    (hedge : (P.bettiFold d₀) ((P.bettiFold d₁) e) = weight • f) :
    Edge (cl := cl) e f where
  nativeProjector := P.nativeFold d₀
  nativeMix := P.nativeFold d₁
  bettiProjector := P.bettiFold d₀
  bettiMix := P.bettiFold d₁
  hproject := fun z => P.naturality d₀ z
  hmix := fun z => P.naturality d₁ z
  weight := weight
  hweight := hweight
  hedge := hedge

/-- **THE PROGRAM EDGE'S WORD CHANNEL MINTS THE SPECTRAL TARGET.**  The
depth-2 composed fold word `foldWord P [d₀, d₁]` — the two-letter channel of
the program's own schedule — mints `weight • f` from the seed: the
compose-through-rulings mechanism as a BIRTH, at the program's letters, with
the class readout through the program's own word square.  The depth-3 ruling
sandwich `P₁ ∘ S ∘ P₀ = E₁₀` is the pairing-level instance
(`rulingComposite_is_composedWord`, `GSTCompositionDFoldEscape.lean:447`;
the matrix shadow `offdiagUnit_sandwich`, `GSTCompositionStrike.lean:229`).
-/
theorem programEdge_wordChannel_class (P : GSTPersistentDFold.Program I D A B cl)
    (d₀ d₁ : D) (e f : B) (weight : ℚ) (hweight : weight ≠ 0)
    (hedge : (P.bettiFold d₀) ((P.bettiFold d₁) e) = weight • f)
    (seed : A) (hseed : cl seed = e) :
    cl ((foldWord P [d₀, d₁]) seed) = weight • f := by
  rw [foldWord_eq_word, foldWord_square P [d₀, d₁] seed, hseed, word_pair,
    LinearMap.comp_apply]
  exact hedge

/-- **THE BIRTH OF A UNIT PACKET IS ITS SOURCE LETTER** — the corpus
engine's `birth_single` re-mint (GSTFundamentalClassAboveWeightZero.lean:
161-168, verbatim twin idiom; the V10 §0 re-mint of the substrate).  The
D-fold birth map is the finite linear combination of the source letters
(`GSTPersistentDFoldCore.lean:61-62`), so the unit packet at `i` births the
`i`-th source letter. -/
theorem birth_single (P : GSTPersistentDFold.Program I D A B cl) (d : D)
    (i : I) :
    P.birth d (Finsupp.single i (1 : ℚ)) = P.source d i := by
  show (Finsupp.linearCombination ℚ (P.source d)) (Finsupp.single i (1 : ℚ)) =
    P.source d i
  rw [Finsupp.linearCombination_single, one_smul]

/-- **THE BETTI BIRTH READS THE BIRTH'S CLASS** — the definitional receipt
(`bettiBirth d = cl ∘ birth d`, `GSTPersistentDFoldCore.lean:64-65`). -/
theorem bettiBirth_apply (P : GSTPersistentDFold.Program I D A B cl) (d : D)
    (s : GSTPersistentDFold.Sigma I) :
    P.bettiBirth d s = cl (P.birth d s) :=
  rfl

/-- **THE BORN WORD CYCLE.**  A composed fold word applied to a scheduled
birth — the generator of the depth-indexed spans (R6-B18's
`prefixBoundedWordSpan`, W5-I's `composedWordSpan`) and of §2's produced
lattice below.  The C01 crown's depth-one birth is the empty word. -/
def bornWord (P : GSTPersistentDFold.Program I D A B cl) (w : List D) (d : D)
    (s : GSTPersistentDFold.Sigma I) : A :=
  (foldWord P w) (P.birth d s)

/-- The empty word's born cycle is the raw birth — the C01 depth-one slice.
-/
theorem bornWord_nil (P : GSTPersistentDFold.Program I D A B cl) (d : D)
    (s : GSTPersistentDFold.Sigma I) :
    bornWord P [] d s = P.birth d s := by
  show (word P.nativeFold []) (P.birth d s) = P.birth d s
  rw [word_nil, LinearMap.id_apply]

/-- **THE EXACT DEPTH-`p` CROWN.**  The class of the born word cycle IS the
composed word channel read on the Betti birth — the word-channel square at
the birth, at EVERY word depth.  The C01 crown
(`componentBirthClass`, the birth's class born at its component) is the
empty-word slice `cl (birth d s) = bettiBirth d s`; the multi-fold crown
reads the SAME birth through the composed-word channel. -/
theorem bornWord_class (P : GSTPersistentDFold.Program I D A B cl) (w : List D)
    (d : D) (s : GSTPersistentDFold.Sigma I) :
    cl (bornWord P w d s) = word P.bettiFold w (P.bettiBirth d s) := by
  show cl ((foldWord P w) (P.birth d s)) = word P.bettiFold w (P.bettiBirth d s)
  rw [foldWord_eq_word, foldWord_square P w (P.birth d s), ← bettiBirth_apply]

/-- The born word cycle of a unit packet is the word applied to the source
letter — `birth_single` pushed through the word. -/
theorem bornWord_single (P : GSTPersistentDFold.Program I D A B cl) (w : List D)
    (d : D) (i : I) :
    bornWord P w d (Finsupp.single i (1 : ℚ)) =
      (foldWord P w) (P.source d i) := by
  show (foldWord P w) (P.birth d (Finsupp.single i (1 : ℚ))) =
    (foldWord P w) (P.source d i)
  rw [birth_single]

/-- **THE SEED FORM OF THE CROWN.**  The class of the unit packet's born word
cycle is the composed-word channel read on the SEED's class — the address
`P.source d i`'s cycle class, the R9-V10 component seed's read. -/
theorem bornWord_seed_class (P : GSTPersistentDFold.Program I D A B cl)
    (w : List D) (d : D) (i : I) :
    cl (bornWord P w d (Finsupp.single i (1 : ℚ))) =
      (word P.bettiFold w) (cl (P.source d i)) := by
  rw [bornWord_single, foldWord_eq_word, foldWord_square P w (P.source d i)]

/-- **THE MULTI-FOLD MINTING LAW.**  R9-V10's depth-one seam
`DFoldComponentBirthData.mints` (`channel x (seed (address x)) ≠ 0`, its
NOTES §5 seam 1, graded as the classical orientation+Gysin residue) at WORD
depth: if the composed-word channel mints the seed's class nonzero, the
born word cycle's class is that mint — nonzero.  The minting law at depth
`p` is EXACTLY the composed-word channel's nonvanishing on the seed. -/
theorem bornWord_mint_ne_zero (P : GSTPersistentDFold.Program I D A B cl)
    (w : List D) (d : D) (i : I)
    (hmint : (word P.bettiFold w) (cl (P.source d i)) ≠ 0) :
    cl (bornWord P w d (Finsupp.single i (1 : ℚ))) ≠ 0 := by
  rw [bornWord_seed_class]
  exact hmint

end Program

/-! ## §2 The word-birth produced lattice (the multi-fold `P n` layers) -/

section Lattice

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

/-- **THE WORD-BIRTH PRODUCED LATTICE.**  The ℤ-span of the word-minted
cycles: composed fold words of the schedule applied to scheduled births of
the permanent packet `s`, under the R6-B18 label budget
`w.length + j + 1 ≤ n` (the live cutoff carried by the schedule — at depth
`n` the recursion reads only letters born strictly below it,
`response_mem_prefixBoundedWordSpan`, `GSTCompositionDFoldEscape.lean:219`).
This is the produced lattice the D-fold recursion ACTUALLY generates — the
multi-fold generalization of the C01/V10 raw-birth lattice
`integralBirthLattice` (R6-B01, `GSTBirthIntegralExactness.lean:123-132`). -/
def wordBirthLattice (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (s : GSTPersistentDFold.Sigma I) (n : ℕ) :
    Submodule ℤ A :=
  Submodule.span ℤ {y : A | ∃ (w : List ℕ) (j : ℕ),
    w.length + j + 1 ≤ n ∧ y = bornWord P (w.map schedule) (schedule j) s}

/-- **PRODUCED CYCLES ACCUMULATE** — the lattice twin of `FoldSourceState.
hPmono` and the R6-B18 span monotonicity: the depth-`n` budget only weakens
at depth `n + 1`. -/
theorem wordBirthLattice_mono (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (s : GSTPersistentDFold.Sigma I) (n : ℕ) :
    wordBirthLattice P schedule s n ≤ wordBirthLattice P schedule s (n + 1) := by
  apply Submodule.span_mono
  rintro y ⟨w, j, hb, rfl⟩
  exact ⟨w, j, by omega, rfl⟩

/-- **EVERY RAW BIRTH IS THE EMPTY-WORD MINT** — the depth-one C01 lattice
sits inside the multi-fold lattice: a birth scheduled before depth `n` is
the word-mint of the empty word, within the depth's budget. -/
theorem birth_mem_wordBirthLattice (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (s : GSTPersistentDFold.Sigma I) (k n : ℕ)
    (hk : k < n) :
    P.birth (schedule k) s ∈ wordBirthLattice P schedule s n := by
  refine Submodule.subset_span ⟨[], k, ?_, ?_⟩
  · simp only [List.length_nil]; omega
  · show P.birth (schedule k) s =
      bornWord P (([] : List ℕ).map schedule) (schedule k) s
    rw [List.map_nil, bornWord_nil]

/-- **EVERY BUDGET-RESPECTING WORD-MINT IS MARKED** — the marking is GREEN at
this lattice, by construction: the word-mint of `(w, j)` within the depth-`n`
budget is a lattice generator.  This discharges the marking half of the
production certification at the word lattice (§3). -/
theorem bornWord_mem_wordBirthLattice (P : GSTPersistentDFold.Program I D A B cl)
    (schedule : ℕ → D) (s : GSTPersistentDFold.Sigma I) (w : List ℕ)
    (j n : ℕ) (hb : w.length + j + 1 ≤ n) :
    bornWord P (w.map schedule) (schedule j) s ∈ wordBirthLattice P schedule s n :=
  Submodule.subset_span ⟨w, j, hb, rfl⟩

/-- **THE C01/V10 PRODUCED LATTICE IS EXTENDED, NEVER CONTRADICTED.**  The
landed integral birth lattice (the R6-B01 closure's `P` layers, the raw
births of the extension's permanent packet) sits inside the multi-fold
word-birth lattice at every depth — the depth-one lattice is the empty-word
slice of the multi-fold lattice.  The generalization extends the produced
lattice the `FoldSourceState` recursion consumes; it subtracts nothing. -/
theorem integralBirthLattice_le_wordBirthLattice
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ) :
    GSTBirthIntegralExactness.integralBirthLattice P V p ell e schedule n ≤
      wordBirthLattice P schedule e.packet n := by
  apply Submodule.span_le.mpr
  rintro y ⟨k, hk, rfl⟩
  exact birth_mem_wordBirthLattice P schedule e.packet k n hk

/-- **THE MULTI-FOLD LATTICE IS THE OWNER'S `FoldSourceState.P` LAYERS.**
The R6-B01 closure (`GSTBirthIntegralExactness.foldSourceState`, `:397-425`),
lifted from raw births to word mints: the read is the program's own class
map, the Bockstein charge `delta`, the integral-exactness input `hexact`,
the recycled sector `K` and the fold alternative `hstep` carried OPENLY as
the geometric inputs the corpus itself declares them to be
(`GSTRecursiveDFoldSource.lean:22-26`). -/
def foldSourceState_of_wordBirthLattice
    (P : GSTPersistentDFold.Program I D A B cl) (schedule : ℕ → D)
    (s : GSTPersistentDFold.Sigma I)
    (T : Type*) [AddCommGroup T] (delta : B →+ T)
    (hzero : ∀ a : A, delta (cl a) = 0)
    (hexact : ∀ b : B, delta b = 0 → ∃ a : A, cl a = b)
    (K : ℕ → Submodule ℤ B)
    (hKmono : ∀ n : ℕ, K n ≤ K (n + 1))
    (hKfree : ∀ n : ℕ, ∀ b ∈ K n, delta b = 0)
    (hstep : ∀ n : ℕ,
      (∃ a : A, a ∈ wordBirthLattice P schedule s (n + 1)
        ∧ a ∉ wordBirthLattice P schedule s n)
      ∨ (∃ b : B, b ∈ K (n + 1) ∧ b ∉ K n)) :
    GSTRecursiveDFoldSource.FoldSourceState A B T where
  red := cl.toAddMonoidHom
  delta := delta
  hzero := hzero
  hexact := hexact
  P := fun n => wordBirthLattice P schedule s n
  K := K
  hPmono := fun n => wordBirthLattice_mono P schedule s n
  hKmono := hKmono
  hKfree := hKfree
  hstep := hstep

/-- **THE P-FIELD RECEIPT**: the closed instance's produced-cycle lattices
are the word-birth lattices, verbatim. -/
theorem foldSourceState_of_wordBirthLattice_P
    (P : GSTPersistentDFold.Program I D A B cl) (schedule : ℕ → D)
    (s : GSTPersistentDFold.Sigma I)
    (T : Type*) [AddCommGroup T] (delta : B →+ T)
    (hzero : ∀ a : A, delta (cl a) = 0)
    (hexact : ∀ b : B, delta b = 0 → ∃ a : A, cl a = b)
    (K : ℕ → Submodule ℤ B)
    (hKmono : ∀ n : ℕ, K n ≤ K (n + 1))
    (hKfree : ∀ n : ℕ, ∀ b ∈ K n, delta b = 0)
    (hstep : ∀ n : ℕ,
      (∃ a : A, a ∈ wordBirthLattice P schedule s (n + 1)
        ∧ a ∉ wordBirthLattice P schedule s n)
      ∨ (∃ b : B, b ∈ K (n + 1) ∧ b ∉ K n))
    (n : ℕ) :
    (foldSourceState_of_wordBirthLattice P schedule s T delta hzero hexact K
      hKmono hKfree hstep).P n
      = wordBirthLattice P schedule s n :=
  rfl

end Lattice

/-! ## §3 The production-step certification (the escape ⇒ the mint is new) -/

section Production

variable {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B} {T : Type*} [AddCommGroup T]

/-- **THE CLASS-ESCAPE BRIDGE.**  A cycle whose class escapes the classes of
every cycle of a lattice is not a member of that lattice — the honest
contrapositive: membership would witness its own class. -/
theorem cycle_not_mem_of_class_escape {L : Submodule ℤ A} (a : A) (c : B)
    (ha : cl a = c) (hesc : ∀ a' ∈ L, cl a' ≠ c) : a ∉ L := by
  intro hL
  exact hesc a hL ha

/-- **THE PRODUCTION CERTIFICATION.**  If a minted cycle is marked in
`P (n + 1)` and its class escapes the classes of every cycle of `P n`, the
fold step is a PRODUCTION STEP of the owner's recursive source datum — the
honest `fold_step_production_of_escape`
(`GSTRecursiveDFoldSource.lean:328-343`) lifted from the successor-fold
frame span to the produced lattice itself.  The compose-through-rulings
escape (the mint's class off the previous classes) IS the production branch
of the fold alternative `hstep`. -/
theorem isProdStep_of_mint_escape
    (S : GSTRecursiveDFoldSource.FoldSourceState A B T) (n : ℕ)
    (born : A) (c : B)
    (hmem : born ∈ S.P (n + 1)) (hborn : cl born = c)
    (hesc : ∀ a' ∈ S.P n, cl a' ≠ c) :
    GSTRecursiveDFoldSource.isProdStep S n := by
  refine ⟨born, hmem, ?_⟩
  exact cycle_not_mem_of_class_escape born c hborn hesc

variable {I : Type u} {D : Type v}

/-- **THE CERTIFICATION AT THE WORD LATTICE.**  At the multi-fold produced
lattice the marking is GREEN (§2, `bornWord_mem_wordBirthLattice`), so the
class escape is THE ONLY GEOMETRIC INPUT: a budget-respecting word-mint
whose class escapes the previous lattice's classes certifies the production
step. -/
theorem isProdStep_of_wordMint_escape
    (P : GSTPersistentDFold.Program I D A B cl) (schedule : ℕ → D)
    (s : GSTPersistentDFold.Sigma I)
    (S : GSTRecursiveDFoldSource.FoldSourceState A B T)
    (hS : ∀ n : ℕ, S.P n = wordBirthLattice P schedule s n)
    (n j : ℕ) (w : List ℕ) (c : B)
    (hb : w.length + j + 1 ≤ n + 1)
    (hborn : cl (bornWord P (w.map schedule) (schedule j) s) = c)
    (hesc : ∀ a' ∈ S.P n, cl a' ≠ c) :
    GSTRecursiveDFoldSource.isProdStep S n := by
  refine isProdStep_of_mint_escape S n _ c ?_ hborn hesc
  rw [hS (n + 1)]
  exact bornWord_mem_wordBirthLattice P schedule s w j (n + 1) hb

/-- **THE ALL-PRODUCTION WORLD: THE COUNT.**  If every fold step's mint
escapes, the production count IS the depth — the recursion mints at every
step, no step is lost to recycling. -/
theorem prodCount_eq_of_all_prod
    (S : GSTRecursiveDFoldSource.FoldSourceState A B T)
    (h : ∀ n : ℕ, GSTRecursiveDFoldSource.isProdStep S n) (n : ℕ) :
    prodCount S n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodCount_succ, if_pos (h n), ih]

/-- **THE ALL-PRODUCTION WORLD: ZERO RECYCLING.**  The growth count is zero
at every depth — the charge-free sector never fires; the owner's
bookkeeping law (`recursive_source_existence`, `:140-154`) forces the
entire recursion onto the production branch. -/
theorem growCount_zero_of_all_prod
    (S : GSTRecursiveDFoldSource.FoldSourceState A B T)
    (h : ∀ n : ℕ, GSTRecursiveDFoldSource.isProdStep S n) (n : ℕ) :
    growCount S n = 0 := by
  have h1 := recursive_source_existence S n
  have h2 := prodCount_eq_of_all_prod S h n
  omega

end Production

/-! ## §4 The verdict -/

section Verdict

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B} {T : Type*} [AddCommGroup T]

/-- **THE ROUTE-WIRED PRODUCTION.**  Seed + birth route + marking + escape ⇒
production step: the graph-navigation channel (§0's route mint) supplies the
minted cycle, the lattice marks it (`hmark` — green at the word lattice for
budget-respecting word-mints, carried openly for the route's
scalar-normalized mints at abstract lattices), and the class escape
certifies the step. -/
theorem dfold_production_of_route
    (S : GSTRecursiveDFoldSource.FoldSourceState A B T) (n : ℕ)
    (seed : A) (e f : B) (hseed : cl seed = e)
    (r : Route (cl := cl) e f)
    (hmark : ∀ born : A, cl born = f → born ∈ S.P (n + 1))
    (hesc : ∀ a' ∈ S.P n, cl a' ≠ f) :
    GSTRecursiveDFoldSource.isProdStep S n := by
  obtain ⟨born, hborn⟩ := exists_mint_of_route r seed hseed
  exact isProdStep_of_mint_escape S n born f (hmark born hborn) hborn hesc

/-- **THE GENERALIZATION RECEIPT.**  At the multi-fold produced lattice, a
budget-respecting word-mint whose class escapes the previous classes is a
production step AND advances the production count — the D-fold birth
generalization's per-step verdict: the composed-word channel mints the
recursion's produced cycle, the escape makes it NEW, and the owner's
bookkeeping registers it. -/
theorem dfold_birth_generalization
    (P : GSTPersistentDFold.Program I D A B cl) (schedule : ℕ → D)
    (s : GSTPersistentDFold.Sigma I)
    (S : GSTRecursiveDFoldSource.FoldSourceState A B T)
    (hS : ∀ n : ℕ, S.P n = wordBirthLattice P schedule s n)
    (n j : ℕ) (w : List ℕ) (c : B)
    (hb : w.length + j + 1 ≤ n + 1)
    (hborn : cl (bornWord P (w.map schedule) (schedule j) s) = c)
    (hesc : ∀ a' ∈ S.P n, cl a' ≠ c) :
    GSTRecursiveDFoldSource.isProdStep S n ∧
      prodCount S (n + 1) = prodCount S n + 1 := by
  have h1 := isProdStep_of_wordMint_escape P schedule s S hS n j w c hb hborn hesc
  exact ⟨h1, by rw [prodCount_succ, if_pos h1]⟩

/-- **THE CROWN — THE ALL-DEPTH VERDICT.**  When every depth's word-mint
escapes — the compose-through-rulings channel supplied at every step of the
schedule, within every depth's own live cutoff and label budget — the
recursive D-fold source is an ALL-PRODUCTION world: every step mints a new
cycle, the production count is the depth, the growth count is zero, and the
charge-free sector never engages.  The owner's termination bound
(`fold_termination_bound`, `:237-246`) then holds at charge height zero:
bounded charge recycling is never even needed.  THE INVESTIGATION CLAUSE'S
VERDICT: the compose-through-rulings escape GENERALIZES through the D-fold
recursion and the graph-navigation laws as the recursion's own minting
engine — at every depth, with the budget; the honest residue is exactly the
escape (the lattice-side class nonvanishing) and the marking, both named
above. -/
theorem dfold_all_depth_production
    (P : GSTPersistentDFold.Program I D A B cl) (schedule : ℕ → D)
    (s : GSTPersistentDFold.Sigma I)
    (S : GSTRecursiveDFoldSource.FoldSourceState A B T)
    (hS : ∀ n : ℕ, S.P n = wordBirthLattice P schedule s n)
    (hprod : ∀ n j : ℕ, ∃ (w : List ℕ) (c : B),
      w.length + j + 1 ≤ n + 1 ∧
        cl (bornWord P (w.map schedule) (schedule j) s) = c ∧
        (∀ a' ∈ S.P n, cl a' ≠ c)) :
    (∀ n : ℕ, GSTRecursiveDFoldSource.isProdStep S n) ∧
      (∀ n : ℕ, prodCount S n = n) ∧
      (∀ n : ℕ, growCount S n = 0) := by
  have hall : ∀ n : ℕ, GSTRecursiveDFoldSource.isProdStep S n := by
    intro n
    obtain ⟨w, c, hb, hborn, hesc⟩ := hprod n n
    exact isProdStep_of_wordMint_escape P schedule s S hS n n w c hb hborn hesc
  exact ⟨hall, fun n => prodCount_eq_of_all_prod S hall n,
    fun n => growCount_zero_of_all_prod S hall n⟩

end Verdict

end GSTDFoldBirthGeneralization

/-! ## Receipts (the audit law: `#check` on every theorem + the kernel-basis
prints, the twin idiom every anchor module carries) -/

#check @GSTDFoldBirthGeneralization.Edge
#check @GSTDFoldBirthGeneralization.Route
#check @GSTDFoldBirthGeneralization.edgeMint
#check @GSTDFoldBirthGeneralization.edge_wordChannel_class
#check @GSTDFoldBirthGeneralization.edgeMint_class
#check @GSTDFoldBirthGeneralization.exists_mint_of_route
#check @GSTDFoldBirthGeneralization.foldWord_eq_word
#check @GSTDFoldBirthGeneralization.programEdge
#check @GSTDFoldBirthGeneralization.programEdge_wordChannel_class
#check @GSTDFoldBirthGeneralization.foldWord_square
#check @GSTDFoldBirthGeneralization.birth_single
#check @GSTDFoldBirthGeneralization.bettiBirth_apply
#check @GSTDFoldBirthGeneralization.bornWord
#check @GSTDFoldBirthGeneralization.bornWord_nil
#check @GSTDFoldBirthGeneralization.bornWord_class
#check @GSTDFoldBirthGeneralization.bornWord_single
#check @GSTDFoldBirthGeneralization.bornWord_seed_class
#check @GSTDFoldBirthGeneralization.bornWord_mint_ne_zero
#check @GSTDFoldBirthGeneralization.wordBirthLattice
#check @GSTDFoldBirthGeneralization.wordBirthLattice_mono
#check @GSTDFoldBirthGeneralization.birth_mem_wordBirthLattice
#check @GSTDFoldBirthGeneralization.bornWord_mem_wordBirthLattice
#check @GSTDFoldBirthGeneralization.integralBirthLattice_le_wordBirthLattice
#check @GSTDFoldBirthGeneralization.foldSourceState_of_wordBirthLattice
#check @GSTDFoldBirthGeneralization.foldSourceState_of_wordBirthLattice_P
#check @GSTDFoldBirthGeneralization.cycle_not_mem_of_class_escape
#check @GSTDFoldBirthGeneralization.isProdStep_of_mint_escape
#check @GSTDFoldBirthGeneralization.isProdStep_of_wordMint_escape
#check @GSTDFoldBirthGeneralization.prodCount_eq_of_all_prod
#check @GSTDFoldBirthGeneralization.growCount_zero_of_all_prod
#check @GSTDFoldBirthGeneralization.dfold_production_of_route
#check @GSTDFoldBirthGeneralization.dfold_birth_generalization
#check @GSTDFoldBirthGeneralization.dfold_all_depth_production

/- The corpus lineage consumed (registered roots; kernel-checked cites). -/
#check @GSTPersistentDFold.Program
#check @GSTPersistentDFold.Program.birth
#check @GSTPersistentDFold.Program.bettiBirth
#check @GSTPersistentDFold.Program.naturality
#check @GSTPersistentDFold.Sigma
#check @GSTCompositionDFoldGeneralization.word
#check @GSTCompositionDFoldGeneralization.word_nil
#check @GSTCompositionDFoldGeneralization.word_cons
#check @GSTCompositionDFoldGeneralization.word_pair
#check @GSTCompositionDFoldGeneralization.foldWord
#check @GSTCompositionDFoldEscape.response_mem_prefixBoundedWordSpan
#check @GSTCompositionDFoldEscape.fold_escape_verdict
#check @GSTCompositionDFoldEscape.rulingComposite_is_composedWord
#check @GSTCompositionDFoldEscape.boundedHodgeWordSpan_le_supplySpan
#check @GSTRecursiveDFoldSource.FoldSourceState
#check @GSTRecursiveDFoldSource.isProdStep
#check @GSTRecursiveDFoldSource.prodCount_succ
#check @GSTRecursiveDFoldSource.recursive_source_existence
#check @GSTRecursiveDFoldSource.every_step_mints_a_cycle
#check @GSTRecursiveDFoldSource.fold_termination_bound
#check @GSTRecursiveDFoldSource.fold_step_production_of_escape
#check @GSTBirthIntegralExactness.integralBirthLattice
#check @GSTCompositionStrike.offdiagUnit_sandwich
#check @GSTCompositionStrike.pairComp_bridge
#check @GSTCardinalConnectedNavigation.Route
#check @GSTCardinalConnectedNavigation.Route.canonical_square

#print axioms GSTDFoldBirthGeneralization.edge_wordChannel_class
#print axioms GSTDFoldBirthGeneralization.edgeMint_class
#print axioms GSTDFoldBirthGeneralization.exists_mint_of_route
#print axioms GSTDFoldBirthGeneralization.foldWord_eq_word
#print axioms GSTDFoldBirthGeneralization.programEdge_wordChannel_class
#print axioms GSTDFoldBirthGeneralization.foldWord_square
#print axioms GSTDFoldBirthGeneralization.birth_single
#print axioms GSTDFoldBirthGeneralization.bettiBirth_apply
#print axioms GSTDFoldBirthGeneralization.bornWord_nil
#print axioms GSTDFoldBirthGeneralization.bornWord_class
#print axioms GSTDFoldBirthGeneralization.bornWord_single
#print axioms GSTDFoldBirthGeneralization.bornWord_seed_class
#print axioms GSTDFoldBirthGeneralization.bornWord_mint_ne_zero
#print axioms GSTDFoldBirthGeneralization.wordBirthLattice_mono
#print axioms GSTDFoldBirthGeneralization.birth_mem_wordBirthLattice
#print axioms GSTDFoldBirthGeneralization.bornWord_mem_wordBirthLattice
#print axioms GSTDFoldBirthGeneralization.integralBirthLattice_le_wordBirthLattice
#print axioms GSTDFoldBirthGeneralization.foldSourceState_of_wordBirthLattice_P
#print axioms GSTDFoldBirthGeneralization.cycle_not_mem_of_class_escape
#print axioms GSTDFoldBirthGeneralization.isProdStep_of_mint_escape
#print axioms GSTDFoldBirthGeneralization.isProdStep_of_wordMint_escape
#print axioms GSTDFoldBirthGeneralization.prodCount_eq_of_all_prod
#print axioms GSTDFoldBirthGeneralization.growCount_zero_of_all_prod
#print axioms GSTDFoldBirthGeneralization.dfold_production_of_route
#print axioms GSTDFoldBirthGeneralization.dfold_birth_generalization
#print axioms GSTDFoldBirthGeneralization.dfold_all_depth_production

end -- noncomputable section

/-! ## STRIKE STATUS (R9-V11)

THE KILL: the compose-through-rulings escape GENERALIZES through the owner's
D-fold recursion and graph-navigation laws as the recursion's own MINTING
ENGINE — the birth side of the Task-4 clause, landed.  §0: the navigation
birth channel (the realized spectral edge, the route, the route minting law
— the source-birth side of `Route.canonical_square`, at every route depth).
§1: the bridge (`programEdge` — a D-fold program's own fold pair IS a
realized spectral edge, the naturality squares free), the exact depth-`p`
word-channel crown (`bornWord_class` — the C01 crown at every word depth)
and the multi-fold minting law (`bornWord_mint_ne_zero` — R9-V10's depth-one
seam `DFoldComponentBirthData.mints` at word depth).  §2: the word-birth
produced lattice — the multi-fold `P n` layers (the lattice the recursion
actually generates, the depth-one C01 lattice `integralBirthLattice`
extended inside it), with the `FoldSourceState` closure.  §3: the production
certification — the class escape certifies the mint is NEW (the honest
`fold_step_production_of_escape`, lifted to the produced lattice), the
marking green at the word lattice.  §4: the verdict — route-wired production,
the per-step receipt, and the crown `dfold_all_depth_production`: under the
all-depth escape the recursive D-fold source is an ALL-PRODUCTION world
(`prodCount = depth`, `growCount = 0`, the charge-free sector never engages,
the termination bound at charge height zero).

THE SEAMS (carried openly, LAW 6): the lattice-side class escape (the
operator-side escape is landed — `fold_escape_verdict`; the lattice-side
nonvanishing is the named input, R9-V10's seam graded one level deeper); the
route marking (`hmark`); the corpus's own geometric inputs
(`delta`/`hexact`/`K`/`hstep`); the concrete `CrossWorldEdge` instantiation
(the W5-I §6 deferral, inherited); the edge realization at a concrete chart
(the `strictNativeFrame` route, the curvature-edge line); the S1 return
(`PairwiseCompositeRealized`, untouched); the ECS death at every depth
(untouched, cited).  No placeholder tokens, no new assumptions, no
kernel-bridging tactics; the CI lane owns the kernel check (repo law). -/
