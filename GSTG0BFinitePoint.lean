import Mathlib
import GSTProjectiveOverC
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTFinitePointWorldCarrier
import GSTFinitePointAnalytification
import GSTFinitePointCohomology
import GSTFinitePointHodgeData
import GSTFinitePointCapacityAssembly
import GSTPositiveDimensionalLiveCoreKit
import GSTCanonicalOrbitLaws
import GSTG0BArbitraryWorld
import GSTG0IdentificationSeam

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# G2-4 — G0-B AT THE FINITE-POINT WORLD: THE A-INDEXED `hodgeBigrading` FIELD,
# FROM THE HONEST DATUM

**Strike G2-4 of the wave-25 M1 swarm** (SWARM-G2, row 4; AUDIT-W2I §3 row 2:
G0-B at the model worlds; AUDIT-W3G §"the carve-out": the finite-point world
is the constructed-Betti territory).  Target: the field
`ClassicalG0InputsAfterGAGA.hodgeBigrading`
(`GSTG0GateDischargeGAGA.lean:366-369`) at the world
`V := finitePointWorld N` — the A-indexed family

```
∀ (A : AnalytificationData (finitePointWorld N)) (p : ℕ),
  HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)
```

— constructed FROM THE HONEST DATUM `finitePointHodgeData N`
(`GSTFinitePointHodgeData.lean:405-417`), with every face that the honest
datum determines PROVED forced, and the rest named.

## The three findings

1. **THE FINITE-POINT G0-B ROW IS FORCED AT THE HONEST CHART, EVERY WEIGHT.**
   The world's honest Hodge content is COMPLETE and COMPUTED: weight `0` is
   the one-slot reading (`H⁰` of a discrete N-point space is entirely of type
   `(0,0)` — the corpus's `zeroBigrading` + `finitePointCohomologyIso`,
   `GSTFinitePointCohomology.lean:477-480`), and every positive weight is
   dead by the computed vanishing `finitePointCohomology_subsingleton`
   (`GSTFinitePointCohomology.lean:607-621`).  Rigidity does the rest: any two
   weight-`0` bigradings of one carrier are EQUAL
   (`hodgeBigrading_weightZero_unique`,
   `GSTG0IdentificationSeam.lean:143-156`), and on a vanishing carrier ANY
   two bigradings coincide (`hodgeBigrading_eq_of_subsingleton`, `:163-187`).
   Hence EVERY candidate A-indexed field — the pure type-discharge
   `pureAfterGAGABField` (`GSTG0BArbitraryWorld.lean:138-141`), the stash
   engine, the field of this module, anything yet unbuilt — reads the SAME
   value at `(finitePointAnalytification N, p)` for EVERY `p`
   (`finitePoint_field_forced_at_honest`).  Contrast, at the neighbor worlds:
   the finite-line weight-`1` row needs FL-PURITY + FL-H2
   (`GSTG0IdentificationSeam.lean:358-378`), ℙⁿ needs
   `AmbientProjectiveCohomologyData` (`GSTG0DebtPn.lean:141-149`), the
   twelve-point row rides the synthesized twelve-cell datum.  The finite-point
   world needs NOTHING: the packaging gate `hbig` at this world is a THEOREM
   with zero gates (`finitePoint_hbig_unconditional`), the first model world
   whose full G0-B identification closes unconditionally at every weight.

2. **THE FIELD ITSELF** (`finitePointG0BField`, THE FROZEN STATEMENT): the
   honest datum's two readings, generalized to EVERY analytification of the
   world.  Weight `0`: the honest `(0,0)` reading
   `finitePointZeroBigrading N A` — the corpus's `zeroBigrading`
   (`GSTFinitePointHodgeData.lean:135-146`) ported from the constructed
   analytification to an arbitrary `A` (legal at every `A`, forced by the
   one-slot rigidity, fiber `⊤` at every `A`).  Positive weights: the
   zero-dimensional reading — the kit's dead-weight engine `stashBigrading`
   (`GSTPositiveDimensionalLiveCoreKit.lean:216-220`), whose `(p,p)`-fiber is
   `⊥` with NO vanishing hypothesis (`rationalHodgeSubspace_stash_eq_bot`,
   `:239-252`); the kit's own doctrine (`:32-38`) certifies this reading as
   honest exactly for weights whose true `(p,p)`-part is zero — at the
   finite-point world that is EVERY positive weight at the honest chart
   (the whole `H^{2p}` is zero there), and wherever the honest vanishing
   holds at ANY `A` the field coincides with EVERY other reading by the
   dead-carrier rigidity (`finitePointG0BField_eq_of_vanishing` — the field
   equals ANY bigrading of a vanishing carrier, no datum consumed).  The
   composite reading is the honest-datum-faithful extension: the world's
   `(p,p)`-claim is confined to degree `0` — at EVERY topology, at EVERY
   analytification (`finitePointG0BField_fiber_pos`: fiber `⊥` at every `A`).

3. **THE W3-A DEGENERATE READING IS NOT DEGENERATE AT THIS WORLD.**  The
   arbitrary-world strike proved the pure type-discharge degenerate at every
   world with a non-algebraic even class
   (`chartHodgeStatement_of_fiberTop_iff`,
   `GSTG0BArbitraryWorld.lean:165-183`): under a fiber-`⊤` bigrading the
   chart Hodge statement inflates to full surjectivity of the cycle-class
   map.  At the finite-point world's honest chart the inflation fires on
   TRUE statements at every weight: weight `0` — the honest surjectivity IS
   the landed capacity row (`finitePoint_chartHodge`,
   `GSTFinitePointCapacityAssembly.lean:796-798`: every weight-`0` class is a
   cycle class); positive weights — the carrier is dead, every statement is
   vacuous-true.  Receipt: `finitePoint_pureDatum_chartHodge` — the pure
   datum's chart statement holds at EVERY weight at the honest chart; and
   `finitePoint_pureField_eq_honestDatum` — the pure field COINCIDES with the
   honest datum at the honest chart at every weight (finding 1).  The pure
   reading's degeneracy lives ONLY at foreign analytifications with live
   positive-degree cohomology — exactly where the field of this module does
   NOT follow it (fiber `⊥`, never `⊤`, above degree `0`).

## The named-open ledger (the strike's residue, with its route)

| Gate | Statement | Grade | Construction route |
|---|---|---|---|
| FP-FOREIGN — the honest content at a foreign analytification with live `H^{2p}` | the field's positive-weight face at a foreign `A` | named residue (a topology fact, not a Hodge fact) | `AnalytificationData` carries NO topology constraint (`pointsEquiv` is a bare type-`Equiv`, `GSTGeometricRealizationStage2F.lean:60-63`); a foreign `A` may put any topology on the N-point set, its `H^{2p}` may be live, and the TRUE decomposition of that space is classical Hodge theory OF THE FOREIGN SPACE — never the world's to claim.  The field of this module declares the zero-dimensional reading there (fiber `⊥`: no `(p,p)`-claim above degree `0`), which is honest-datum-faithful and never inflates a chart statement.  Route to more: the FL-ANALYT-style promotion (`GSTG0IdentificationSeam` ledger row FL-ANALYT, `:78`) — pin the space to the honest discrete model (`A.space = finitePointSpace N`) and transport; at that promotion the dead-carrier rigidity forces the honest reading. |
| FP-C0-AT-A — the honest cycle-class map at a foreign `A` | `zeroCycleClass` rides `finitePointCohomologyIso N` (`GSTFinitePointCohomology.lean:477-480`), fixed at the constructed analytification | named residue (G0-C's own A-indexed face — NOT G0-B's) | a full `HodgeBigradedBettiData` at a foreign `A` needs a class map there; that is the record-assembly lane (G2-3 consumes THIS module's B-field), not the B-strike.  This module assembles NO datum at a foreign `A` and claims none. |

## The exports (for the record assembly and the seam transports)

* `finitePointG0BField N A p` — THE A-INDEXED G0-B FIELD at the world (frozen);
* `finitePointHonestBigradingAlong N hA p` — the Along twin of the line lane
  (`finiteLineHonestBigradingAlong`, `GSTCanonicalOrbitLaws.lean:276-284`),
  with `finitePointG0BField_along`: the field IS the honest datum's bigrading
  along any identification `hA : A = finitePointAnalytification N`, and
  `finitePointG0BField_honestDatum` at the honest chart;
* `finitePoint_hbig_unconditional` — the packaging gate `hbig` at the
  finite-point world closed at every weight, consuming the seam's generic
  rows (`hbig_zero_free_at_any_world`, `hbig_of_vanishing_at_any_world`)
  verbatim — the input G2-3 (the record assembly) and G2-10 (the seam
  transports) consume;
* `finitePointHodgeData_deadFiber_eq_bot` — the honest datum's positive
  fibers are `⊥` EXACTLY (upgrading the landed `deadFiber_subsingleton`,
  `GSTFinitePointHodgeData.lean:426-431`, from subsingleton to bottom).

## The unhinged composition (law 2 compliance)

The core mechanism is the owner's own families in absurd composition: the
finite-point lane's honest datum (`zeroBigrading`/`deadBigrading`/
`finitePointHodgeData` — the general-N port of the twelve-point ancestor)
× the positive-dimensional kit's dead-weight engine (`stashBigrading`, built
for the CURVE world, fired here on the ZERO-dimensional world's A-indexed
frontier) × the G0 seam's rigidity engines (W2-J) × the W3-A pure-field
machinery — with the forcing theorems proving the composition is UNIQUE at
the honest chart.  No classical textbook route is consumed anywhere; the
vanishing is the owner's own singular-cochains computation
(`finitePointCohomology_subsingleton`), the rigidity is the owner's own
one-slot/dead-carrier engines.

## Mathlib pin survey (research/pin/mathlib-51e6992)

ZERO new Mathlib names beyond the green twins' own consumption.  Every lemma
used is attested by a CI-green corpus site with the identical shape:
`iSupIndep_subsingleton` (`GSTFinitePointHodgeData.lean:141`),
`le_iSup` with the `Fin 1` ascription (`:144-146`),
`rationalHodgeSubspace_of_top` (`:348-352`, consumed),
`hodgeBigrading_weightZero_unique`/`hodgeBigrading_eq_of_subsingleton`
(`GSTG0IdentificationSeam.lean:143-187`),
`rationalHodgeSubspace_stash_eq_bot`
(`GSTPositiveDimensionalLiveCoreKit.lean:239-252`),
`hodgeBigradingAlong` (`GSTCanonicalOrbitLaws.lean:123-131`),
`pureG0BDatum_chartHodgeStatement_iff`
(`GSTG0BArbitraryWorld.lean:213-220`),
`LinearMap.mem_range` (`GSTG0BArbitraryWorld.lean:178,183`),
`Submodule.mem_top` (the wave-22 arity discipline,
`GSTFinitePointHodgeData.lean:353-366`; pin copy
`research/pin/mathlib-51e6992/Submodule_Lattice.lean:143`),
`Nat.pos_of_neZero` (`GSTFiniteLineHonestHodgeData.lean:249`),
`Subsingleton.elim` (corpus-wide).  The pin cache carries 49 files, ZERO
Hodge-theory content — the W3-A survey (`GSTG0BArbitraryWorld.lean:80-97`)
stands: the Hodge decomposition of a smooth projective carrier is NOT in
Mathlib at the pinned vintage.  This module constructs it at the one world
where the owner's own cohomology computation reaches it.

## Scope fences

No surjectivity or algebraicity statement is asserted anywhere except the
LANDED capacity row consumed by name at weight `0`
(`finitePoint_chartHodge` — the honest surjectivity onto `H⁰`, the corpus's
own theorem, re-derived here only through the landed gates).  NO
`HodgeBigradedBettiData` is assembled at a foreign analytification.  No
claim about any foreign topology's TRUE decomposition is made — the residue
FP-FOREIGN carries exactly that boundary.  The gate machinery of W3-A
(`HodgeFiltrationGate`, `hodgeBigradingOfGate`) is NOT touched: the
filtration-gate discharge at the model worlds is G2-2's lane; this module
supplies the field those gates will install.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms,
ZERO `native_decide`.

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* (P1) `finitePointZeroBigrading`'s two proof fields are the green
  `zeroBigrading` body VERBATIM at the `A`-spelled carrier
  (`GSTFinitePointHodgeData.lean:135-146`): `iSupIndep_subsingleton _` rides
  `haveI : Subsingleton (Fin 1) := fin1_subsingleton` (the index type
  `Fin (0+1)` unifies with `Fin 1` at default transparency — green-attested);
  if `iSupIndep_subsingleton` fails to resolve at the pin, the fallback is
  the WAVE-21 discipline of the same file's `deadBigrading` (`:174-187`):
  `rw [iSupIndep_def]; intro i; exact disjoint_of_subsingleton` (the
  `Disjoint` order-form).  The `spans` field's `le_iSup (f := fun _ : Fin 1
  => ⊤) ⟨0, by omega⟩` is green-attested at `:144-146`; fallback:
  `le_iSup_of_le` twice or `simp` with `iSup_eq_top`-shaped lemmas.
* (P2) The `rfl`-receipts on the match-iota (`finitePointG0BField_zero`,
  `finitePointZeroBigrading_ppComponent`, the `hpp`-haves): the match at a
  literal `0`/`q+1` iota-reduces at default transparency (the equation
  compiler's constructor equations are `rfl`).  If a `rfl` stalls: insert the
  `show`-bridge spelling the arm (`show rationalHodgeSubspace
  (finitePointZeroBigrading N A) = ⊤`) — the finite-line twin's
  `finiteLineHodgeDataHonest_deadWeights` show-discipline
  (`GSTFiniteLineHonestHodgeData.lean:343-351`).
* (P3) `finitePointG0BField_along`/`_honestDatum`: `subst hA` then the two
  rigidity lemmas; the RHS `finitePointHonestBigradingAlong N rfl p`
  iota-melts to `(finitePointHodgeData N).hodgeBigrading p` (the line twin's
  `_rfl` receipt discipline, `GSTCanonicalOrbitLaws.lean:301-306`, and the
  subst-with-Along-in-goal precedent `GSTG0IdentificationSeam.lean:341-342`).
  Fallback: `rw [finitePointHonestBigradingAlong_rfl]` after the subst; then
  the `show`-bridge at the honest-datum spelling.
* (P4) `finitePoint_pureDatum_chartHodge`: the `cl` argument is passed as
  the direct projection `(finitePointHodgeData N).cycleClass` — its
  codomain's analytification spelling is defeq (structure-projection iota)
  to the demanded `finitePointAnalytification N` one.  If the elaborator
  balks: wrap as `(fun q => (finitePointHodgeData N).cycleClass q)`.  The
  `change … at hch` is the W3-A twin (`GSTG0BArbitraryWorld.lean:171-174`)
  VERBATIM.  The positive-weight branch's `⟨0, Subsingleton.elim _ _⟩` needs
  the instance at the goal's carrier spelling — fallback: `show` the equality
  at the `finitePointAnalytification N` spelling, or
  `exact Subsingleton.elim ((finitePointHodgeData N).cycleClass (q+1) 0) x`.
* (P5) The `obtain ⟨M, rfl⟩ : ∃ M, N = M + 1` split (the
  `finitePoint_chartHodge` consumption): `rfl` substitutes `N := M + 1`
  everywhere including inside instance arguments (`[NeZero N]` rides,
  `Nat.pos_of_neZero` closes the witness equation — the corpus's own
  `⟨N - 1, by omega⟩` witness idiom).
* (P6) `finitePointHodgeData_deadFiber_eq_bot`'s `show`-bridge:
  `ClassicalHodgeFiber V H p` is the abbrev
  `rationalHodgeSubspace (H.hodgeBigrading p)`
  (`GSTClassicalHodgeFiberedCosmology.lean:44-48`); the `show` puts the
  `rw` pattern at the surface so the `← finitePointG0BField_honestDatum`
  rewrite cannot miss under the abbreviation.  Fallback:
  `unfold ClassicalHodgeFiber` before the rewrite, or
  `simp only [ClassicalHodgeFiber]`.
* (REG) Registration: append `"GSTG0BFinitePoint"` to the roots of
  `GSTHodgeProofSpineLib` (lakefile.toml:2180, after `"GSTExoticDefectOperator"`)
  AND `GSTSourceConstructionLib` (lakefile.toml:2241, same tail) AND to the
  explicit trigger list at `.github/workflows/gst-source-construction.yml:60`
  (before `'lakefile.toml'` at `:61`); regenerate
  `research/proof-assembly/module-inventory.md` AFTER the lakefile edit (the
  sequencing law, burned at `ea4c173`, fixed at `17128d8`); `git add` the
  .lean BEFORE the regen (T3); `python3 scripts/gst-proof/import-map.py`
  exits 0 (T1 held: this module is a ROOT and adds no import to any of the
  13 ACTIVE / 58 DIAGNOSTICS lane entries; its import cone — the finite-point
  lane, the kit, the packaging seam, the W3-A module — carries the
  `GSTTwelvePoint*` taint ONLY inside roots, the legal zone).
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointCohomology
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTPositiveDimensionalLiveCoreKit
open GSTCanonicalGenuineFamily
open GSTCanonicalOrbitLaws
open GSTStratificationGate
open GSTG0BArbitraryWorld
open GSTG0IdentificationSeam
open GSTClassicalHodgeFiberedCosmology

namespace GSTG0BFinitePoint

variable (N : ℕ) [NeZero N]

/-! ## §1 The honest `(0,0)` reading at an arbitrary analytification -/

/-- **THE HONEST `(0,0)`-BIGRADING AT AN ARBITRARY ANALYTIFICATION OF THE
WORLD.**  `H⁰` of a zero-dimensional analytic space is entirely of type
`(0, 0)`: the single component (the `Fin 1` index IS the `(0,0)`-position)
is the whole complexification, the decomposition trivially independent and
spanning.  This is the corpus's honest weight-zero reading `zeroBigrading`
(`GSTFinitePointHodgeData.lean:135-146`) generalized from the constructed
analytification `finitePointAnalytification N` to EVERY
`A : AnalytificationData (finitePointWorld N)` — the general-`A` twin the
A-indexed field of the record demands.  Legal at every `A` (no carrier
condition); FORCED at every `A` (any two weight-`0` bigradings of one
carrier are equal, §1 receipts below). -/
noncomputable def finitePointZeroBigrading
    (A : AnalytificationData (finitePointWorld N)) :
    HodgeBigrading (RationalSingularCohomology A 0) 0 where
  component := fun _ => ⊤
  independent := by
    -- the green `zeroBigrading.independent` body VERBATIM
    -- (GSTFinitePointHodgeData.lean:139-141): the `Fin (0+1)` goal index
    -- type unifies with `Fin 1` at default transparency.
    haveI : Subsingleton (Fin 1) := fin1_subsingleton
    exact iSupIndep_subsingleton _
  spans := by
    -- the green `zeroBigrading.spans` body VERBATIM at the `A`-spelled
    -- carrier (GSTFinitePointHodgeData.lean:142-146).
    refine le_antisymm le_top ?_
    exact le_iSup (f := fun _ : Fin 1 =>
      (⊤ : Submodule ℂ (Complexification
        (RationalSingularCohomology A 0)))) ⟨0, by omega⟩

/-- **THE DIAGONAL COMPONENT RECEIPT** — the honest reading's `(0,0)`-slot
is everything (the `hpp` of the green `zeroFiber_eq_top`,
`GSTFinitePointHodgeData.lean:377`, at the general-`A` twin). -/
theorem finitePointZeroBigrading_ppComponent
    (A : AnalytificationData (finitePointWorld N)) :
    (HodgeBigrading.ppComponent (p := 0)) (finitePointZeroBigrading N A) = ⊤ :=
  rfl

/-- **THE WEIGHT-ZERO FIBER IS LIVE AT EVERY ANALYTIFICATION.**  The
rational Hodge fiber of the honest `(0,0)` reading is the entire `H⁰` at
EVERY `A` — the general-`A` twin of the green `zeroFiber_eq_top`
(`GSTFinitePointHodgeData.lean:371-378`), through the generic
`rationalHodgeSubspace_of_top` engine (`:348-352`).  At the honest
analytification this is the landed live rank-`N` fiber of the world. -/
theorem finitePointZeroBigrading_fiber
    (A : AnalytificationData (finitePointWorld N)) :
    rationalHodgeSubspace (p := 0) (finitePointZeroBigrading N A) = ⊤ := by
  have hpp : (HodgeBigrading.ppComponent (p := 0))
      (finitePointZeroBigrading N A) = ⊤ := rfl
  exact rationalHodgeSubspace_of_top (p := 0) (finitePointZeroBigrading N A) hpp

/-- **THE WEIGHT-ZERO READING IS FORCED AT EVERY ANALYTIFICATION.**  The
honest `(0,0)` reading equals EVERY weight-`0` bigrading of the same
carrier — the one-slot rigidity (any weight-`0` bigrading's single component
is forced to `⊤` by `spans`), so the weight-`0` face of the field is never
a choice, at any `A`.  Consumed as the weight-`0` row of the forcing
verdicts of §5. -/
theorem finitePointZeroBigrading_eq_any
    (A : AnalytificationData (finitePointWorld N))
    (b : HodgeBigrading (RationalSingularCohomology A 0) 0) :
    finitePointZeroBigrading N A = b :=
  hodgeBigrading_weightZero_unique _ _

/-- **THE HONEST §2 TIE.**  At the constructed analytification the
general-`A` twin IS the honest datum's own weight-zero reading — the corpus
`zeroBigrading N` — by the one-slot rigidity.  No transport, no cast: the
reading is unique at the honest chart. -/
theorem finitePointZeroBigrading_honest :
    finitePointZeroBigrading N (finitePointAnalytification N) = zeroBigrading N :=
  hodgeBigrading_weightZero_unique _ _

/-! ## §2 THE A-INDEXED G0-B FIELD OF THE FINITE-POINT WORLD (frozen) -/

/-- **THE A-INDEXED `hodgeBigrading` FIELD OF THE FINITE-POINT WORLD.**
The exact field type of `ClassicalG0InputsAfterGAGA.hodgeBigrading`
(`GSTG0GateDischargeGAGA.lean:366-369`) at `V := finitePointWorld N`,
constructed FROM THE HONEST DATUM `finitePointHodgeData N`: the honest
datum's two readings, generalized to every analytification of the world —

* weight `0`: the honest `(0,0)` reading `finitePointZeroBigrading N A`
  (§1; forced at every `A` by the one-slot rigidity, fiber `⊤` at every
  `A`);
* positive weights: the zero-dimensional reading — the kit's dead-weight
  engine `stashBigrading` (`GSTPositiveDimensionalLiveCoreKit.lean:216-220`)
  at the `A`-carrier.  At the honest analytification this IS the honest
  datum's `deadBigrading` reading (the dead-carrier rigidity; §3 receipt),
  and at ANY `A` where the honest vanishing holds it coincides with EVERY
  other reading (§2 receipt below).  The kit's doctrine (`:32-38`): the
  reading is honest exactly for weights whose true `(p,p)`-part is zero —
  every positive weight of this world at the honest chart.

**STATEMENT FROZEN** (drop protocol, SWARM-LAWS 4). -/
noncomputable def finitePointG0BField
    (A : AnalytificationData (finitePointWorld N)) (p : ℕ) :
    HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  match p with
  | 0 => finitePointZeroBigrading N A
  | q + 1 => stashBigrading (RationalSingularCohomology A (2 * (q + 1)))
      (2 * (q + 1))

/-- Slot receipt: the field's weight-`0` face is the honest `(0,0)` reading. -/
theorem finitePointG0BField_zero (A : AnalytificationData (finitePointWorld N)) :
    finitePointG0BField N A 0 = finitePointZeroBigrading N A :=
  rfl

/-- Slot receipt: the field's positive face is the zero-dimensional reading
(the stash engine at the `A`-carrier). -/
theorem finitePointG0BField_pos (A : AnalytificationData (finitePointWorld N))
    (q : ℕ) :
    finitePointG0BField N A (q + 1) =
      stashBigrading (RationalSingularCohomology A (2 * (q + 1))) (2 * (q + 1)) :=
  rfl

/-- **THE POSITIVE-WEIGHT FORCING RECEIPT.**  At any positive weight where
the honest vanishing holds at `A`, the field equals ANY bigrading of that
carrier — the dead-carrier rigidity (any two bigradings of a subsingleton
carrier coincide, `hodgeBigrading_eq_of_subsingleton`).  The field's
positive face is therefore FORCED wherever the world's zero-dimensionality
speaks: at the honest analytification (the computed vanishing,
`finitePointCohomology_subsingleton`), and at every foreign `A` whose
positive-degree cohomology dies.  No datum, no gate: the forcing is the
rigidity theorem alone. -/
theorem finitePointG0BField_eq_of_vanishing
    (A : AnalytificationData (finitePointWorld N)) (p : ℕ) (hp : 0 < p)
    (hsub : Subsingleton (RationalSingularCohomology A (2 * p)))
    (b : HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)) :
    finitePointG0BField N A p = b := by
  rcases p with _ | q
  · exact absurd hp (by omega)
  · haveI := hsub
    exact hodgeBigrading_eq_of_subsingleton _ _

/-! ## §3 The Along twin and the honest-datum agreement -/

/-- **THE ALONG TWIN.**  Transport of the honest datum's bigrading field
along an analytification identification — the finite-point twin of the
finite-line lane's `finiteLineHonestBigradingAlong`
(`GSTCanonicalOrbitLaws.lean:276-284`; its docstring's closing note — "the
identification carries the whole field, not only the weight-`0` face of the
finite-point twin" — names THIS twin as the expected finite-point row).
The cast is the cases-defined discipline of the packaging lane: at a
reflexive identification it iota-melts to the honest datum's own bigrading
(`finitePointHonestBigradingAlong_rfl`). -/
noncomputable def finitePointHonestBigradingAlong
    {A : AnalytificationData (finitePointWorld N)}
    (hA : A = finitePointAnalytification N)
    (p : ℕ) :
    HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) := by
  cases hA
  exact (finitePointHodgeData N).hodgeBigrading p

/-- The reflexive-identification melt receipt (the line lane's twin
`finiteLineHonestBigradingAlong_rfl`,
`GSTCanonicalOrbitLaws.lean:301-306`). -/
theorem finitePointHonestBigradingAlong_rfl (p : ℕ) :
    finitePointHonestBigradingAlong N rfl p =
      (finitePointHodgeData N).hodgeBigrading p :=
  rfl

/-- **THE FIELD IS THE HONEST DATUM ALONG ANY IDENTIFICATION.**  At every
analytification identified with the constructed one, at every weight, the
A-indexed field of §2 IS the honest datum's bigrading — weight `0` by the
one-slot rigidity, positive weights by the dead-carrier rigidity through
the computed vanishing.  The G0-B row of the record at this world reads the
honest datum, verbatim, wherever the record's analytification field lands
on the constructed analytification. -/
theorem finitePointG0BField_along
    {A : AnalytificationData (finitePointWorld N)}
    (hA : A = finitePointAnalytification N) (p : ℕ) :
    finitePointG0BField N A p = finitePointHonestBigradingAlong N hA p := by
  subst hA
  rcases p with _ | q
  · exact hodgeBigrading_weightZero_unique _ _
  · haveI hsub : Subsingleton
        (RationalSingularCohomology (finitePointAnalytification N)
          (2 * (q + 1))) :=
      finitePointCohomology_subsingleton N _ (by omega)
    exact hodgeBigrading_eq_of_subsingleton _ _

/-- **THE HONEST-CHART RECEIPT.**  At the constructed analytification the
A-indexed field IS the honest datum's bigrading at EVERY weight — the
`finitePointHodgeData` row of the record assembled by no gate at all. -/
theorem finitePointG0BField_honestDatum (p : ℕ) :
    finitePointG0BField N (finitePointAnalytification N) p =
      (finitePointHodgeData N).hodgeBigrading p :=
  finitePointG0BField_along N rfl p

/-! ## §4 The fiber laws — the zero-dimensional Hodge law, A-indexed -/

/-- **THE WEIGHT-ZERO FIBER OF THE FIELD IS LIVE AT EVERY ANALYTIFICATION.**
The `(0,0)`-claim of the world's field is the whole `H⁰` at every `A` —
the A-indexed weight-`0` face the downstream weight-`0` rows consume
(the generic degree-zero law `rationalHodgeSubspace_eq_top_of_degree_zero`,
`GSTFinitePointHodgeData.lean:460-476`, derives the same face at any
assembled datum). -/
theorem finitePointG0BField_fiber_zero
    (A : AnalytificationData (finitePointWorld N)) :
    rationalHodgeSubspace (finitePointG0BField N A 0) = ⊤ := by
  have hpp : (HodgeBigrading.ppComponent (p := 0))
      (finitePointG0BField N A 0) = ⊤ := rfl
  exact rationalHodgeSubspace_of_top (p := 0) (finitePointG0BField N A 0) hpp

/-- **THE ZERO-DIMENSIONAL HODGE LAW, A-INDEXED.**  At EVERY analytification
of the finite-point world, at EVERY positive weight, the rational Hodge
fiber of the field is `⊥`: the world's `(p,p)`-claim is confined to degree
`0`, at every topology, unconditionally — no vanishing hypothesis, no
analytification hypothesis.  The dead-weight engine's fiber law
(`rationalHodgeSubspace_stash_eq_bot`,
`GSTPositiveDimensionalLiveCoreKit.lean:239-252`) at the `A`-carrier; the
`show`-bridge is the finite-line twin's discipline
(`GSTFiniteLineHonestHodgeData.lean:343-351`) with the match-iota spelled at
the `q + 1` arm. -/
theorem finitePointG0BField_fiber_pos
    (A : AnalytificationData (finitePointWorld N)) (p : ℕ) (hp : 0 < p) :
    rationalHodgeSubspace (finitePointG0BField N A p) = ⊥ := by
  rcases p with _ | q
  · exact absurd hp (by omega)
  · show rationalHodgeSubspace
        (stashBigrading (RationalSingularCohomology A (2 * (q + 1)))
          (2 * (q + 1))) = ⊥
    exact rationalHodgeSubspace_stash_eq_bot (q + 1) (by omega)

/-- **THE HONEST DATUM'S POSITIVE FIBERS ARE `⊥` EXACTLY.**  The landed
`deadFiber_subsingleton` (`GSTFinitePointHodgeData.lean:426-431`) certifies
the honest datum's positive-weight fibers subsingleton; at the honest chart
the field IS the datum (§3), and the field's fiber is `⊥` unconditionally
(§4) — so the honest datum's positive fibers are the BOTTOM, not merely
subsingleton.  The DeadStratum row (`GSTStratificationGate.lean:123-125`)
consumes this exact form for free. -/
theorem finitePointHodgeData_deadFiber_eq_bot (p : ℕ) (hp : 0 < p) :
    ClassicalHodgeFiber (finitePointWorld N) (finitePointHodgeData N) p = ⊥ := by
  -- the abbrev unfolds definitionally; the `show`-bridge puts the rewrite
  -- pattern at the surface (the rw-under-abbrev repair point P6).
  show rationalHodgeSubspace ((finitePointHodgeData N).hodgeBigrading p) = ⊥
  rw [← finitePointG0BField_honestDatum N p]
  exact finitePointG0BField_fiber_pos N (finitePointAnalytification N) p hp

/-! ## §5 The forcing verdicts — the field is unique at the honest chart -/

/-- **THE G0-B ROW AT THE FINITE-POINT WORLD IS FORCED.**  EVERY candidate
A-indexed field — any function assigning a bigrading of the right carrier to
every analytification and weight — reads the SAME value at the honest
chart, at EVERY weight: the honest datum's own bigrading.  Weight `0`: the
one-slot rigidity.  Positive weights: the computed vanishing
(`finitePointCohomology_subsingleton`) plus the dead-carrier rigidity.  The
finite-point world is the first model world whose entire G0-B identification
content is a rigidity theorem: nothing is chosen, nothing can be rogued. -/
theorem finitePoint_field_forced_at_honest
    (F : ∀ (A : AnalytificationData (finitePointWorld N)) (p : ℕ),
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (p : ℕ) :
    F (finitePointAnalytification N) p =
      (finitePointHodgeData N).hodgeBigrading p := by
  rcases p with _ | q
  · exact hodgeBigrading_weightZero_unique _ _
  · haveI hsub : Subsingleton
        (RationalSingularCohomology (finitePointAnalytification N)
          (2 * (q + 1))) :=
      finitePointCohomology_subsingleton N _ (by omega)
    exact hodgeBigrading_eq_of_subsingleton _ _

/-- **THE W3-A PURE FIELD AGREES WITH THE HONEST DATUM AT THE HONEST CHART.**
The degenerate type-discharge of the arbitrary-world strike
(`pureAfterGAGABField`, `GSTG0BArbitraryWorld.lean:138-141`) — which at
general worlds inflates the chart statement into a classically-false
surjectivity — reads, at the finite-point world's honest chart, the honest
datum's bigrading at every weight.  The instance row of the forcing verdict
above; the degeneracy verdict's inflation machinery never fires a lie at
THIS world (§6 quantifies this). -/
theorem finitePoint_pureField_eq_honestDatum (p : ℕ) :
    pureAfterGAGABField (finitePointWorld N) (finitePointAnalytification N) p =
      (finitePointHodgeData N).hodgeBigrading p :=
  finitePoint_field_forced_at_honest N
    (fun (A : AnalytificationData (finitePointWorld N)) (p : ℕ) =>
      pureAfterGAGABField (finitePointWorld N) A p) p

/-- **THE PACKAGING GATE `hbig` AT THE FINITE-POINT WORLD, CLOSED.**  For
any canonical input record whose analytification field at the finite-point
world IS the constructed one (`hA`), the full field identification of the
packaging seam — `inp.hodgeBigrading (finitePointWorld N) p = the honest
datum's bigrading, transported Along`, EVERY weight at once — is a THEOREM
with ZERO gates: weight `0` by the seam's generic free row
(`hbig_zero_free_at_any_world`,
`GSTG0IdentificationSeam.lean:280-284`), positive weights by the seam's
generic vanishing row (`hbig_of_vanishing_at_any_world`, `:292-298`) fed
with the computed vanishing of the world.  The finite-line twin of this row
needs FL-PURITY + FL-H2 + FL-VANISH (`finiteLine_hbig_of_gates`, `:405-419`);
ℙⁿ needs `AmbientProjectiveCohomologyData` (`GSTG0DebtPn.lean:141-149`);
twelve-point rides the synthesized datum.  THE FINITE-POINT WORLD NEEDS
NOTHING.  This row is the input the record assembly (G2-3) and the seam
transports (G2-10) consume at this world. -/
theorem finitePoint_hbig_unconditional (inp : ClassicalG0Inputs)
    (hA : inp.analytification (finitePointWorld N) = finitePointAnalytification N) :
    ∀ p : ℕ, inp.hodgeBigrading (finitePointWorld N) p =
      hodgeBigradingAlong (finitePointHodgeData N)
        (hA.trans (finitePointHodgeData_analytification_eq N).symm) p := by
  intro p
  rcases p with _ | q
  · exact hbig_zero_free_at_any_world inp (finitePointHodgeData N)
      (hA.trans (finitePointHodgeData_analytification_eq N).symm)
  · refine hbig_of_vanishing_at_any_world inp (finitePointHodgeData N)
      (hA.trans (finitePointHodgeData_analytification_eq N).symm) (q + 1) ?_
    rw [hA]
    exact finitePointCohomology_subsingleton N (2 * (q + 1)) (by omega)

/-! ## §6 The W3-A degenerate reading at this world: the inflation fires on
truth -/

/-- **THE PURE DATUM'S CHART STATEMENT IS TRUE AT EVERY WEIGHT AT THE HONEST
CHART.**  The inflation certificate `chartHodgeStatement_of_fiberTop_iff`
(`GSTG0BArbitraryWorld.lean:165-183`) proves that under the pure
(fiber-`⊤`) reading the chart Hodge statement becomes full surjectivity of
the cycle-class map — the statement that at general worlds is classically
false.  At the finite-point world's honest chart it is TRUE at every
weight, unconditionally:

* weight `0`: the honest surjectivity IS the landed capacity row
  (`finitePoint_chartHodge`, `GSTFinitePointCapacityAssembly.lean:796-798`,
  consumed through the generic degree-zero fiber law
  `rationalHodgeSubspace_eq_top_of_degree_zero`,
  `GSTFinitePointHodgeData.lean:460-476`) — every weight-`0` class is the
  class of an actual zero-cycle;
* positive weights: the honest carrier is dead
  (`finitePointCohomology_subsingleton`) — every class IS the class of the
  zero cycle, and the statement is vacuous-true.

The W3-A verdict "the pure type-discharge is not a discharge of G0-B's
content" is therefore a statement about OTHER worlds at their honest
charts, and about foreign analytifications everywhere: at THIS world's
honest chart the pure reading and the honest datum coincide (§5), and the
inflated statement holds.  The pure datum assembled here is
`pureG0BDatum` (`GSTG0BArbitraryWorld.lean:202-208`) at the honest
analytification with the honest datum's cycle-class field — no new datum
is built. -/
theorem finitePoint_pureDatum_chartHodge (p : ℕ) :
    ChartHodgeStatement (finitePointWorld N)
      (pureG0BDatum (finitePointWorld N) (finitePointAnalytification N)
        (finitePointHodgeData N).cycleClass) p := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by
    have := Nat.pos_of_neZero N
    omega⟩
  -- the analytification defeq-bridge (finitePointHodgeData_analytification_eq is rfl):
  -- make the datum's field spelling self-consistent so the iff-pattern elaborates
  show ChartHodgeStatement (finitePointWorld (M + 1))
      (pureG0BDatum (finitePointWorld (M + 1))
        (finitePointHodgeData (M + 1)).analytification
        (finitePointHodgeData (M + 1)).cycleClass) p
  rw [pureG0BDatum_chartHodgeStatement_iff]
  intro x
  rcases p with _ | q
  · -- weight 0: the landed honest surjectivity, through the chart row
    have hch : ChartHodgeStatement (finitePointWorld (M + 1))
        (finitePointHodgeData (M + 1)) 0 :=
      finitePoint_chartHodge M
    change rationalHodgeSubspace ((finitePointHodgeData (M + 1)).hodgeBigrading 0) ≤
      LinearMap.range ((finitePointHodgeData (M + 1)).cycleClass 0) at hch
    have htop : rationalHodgeSubspace
        ((finitePointHodgeData (M + 1)).hodgeBigrading 0) = ⊤ :=
      rationalHodgeSubspace_eq_top_of_degree_zero _
    have hx : x ∈ rationalHodgeSubspace
        ((finitePointHodgeData (M + 1)).hodgeBigrading 0) := by
      rw [htop]
      exact Submodule.mem_top
    exact LinearMap.mem_range.mp (hch hx)
  · -- positive weight: the honest carrier is dead — the zero cycle closes
    haveI hsub : Subsingleton
        (RationalSingularCohomology (finitePointAnalytification (M + 1))
          (2 * (q + 1))) :=
      finitePointCohomology_subsingleton (M + 1) _ (by omega)
    exact ⟨0, @Subsingleton.elim _ hsub _ _⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check finitePointZeroBigrading
#check finitePointZeroBigrading_ppComponent
#check finitePointZeroBigrading_fiber
#check finitePointZeroBigrading_eq_any
#check finitePointZeroBigrading_honest
#check finitePointG0BField
#check finitePointG0BField_zero
#check finitePointG0BField_pos
#check finitePointG0BField_eq_of_vanishing
#check finitePointHonestBigradingAlong
#check finitePointHonestBigradingAlong_rfl
#check finitePointG0BField_along
#check finitePointG0BField_honestDatum
#check finitePointG0BField_fiber_zero
#check finitePointG0BField_fiber_pos
#check finitePointHodgeData_deadFiber_eq_bot
#check finitePoint_field_forced_at_honest
#check finitePoint_pureField_eq_honestDatum
#check finitePoint_hbig_unconditional
#check finitePoint_pureDatum_chartHodge

#print axioms finitePointZeroBigrading
#print axioms finitePointZeroBigrading_ppComponent
#print axioms finitePointZeroBigrading_fiber
#print axioms finitePointZeroBigrading_eq_any
#print axioms finitePointZeroBigrading_honest
#print axioms finitePointG0BField
#print axioms finitePointG0BField_zero
#print axioms finitePointG0BField_pos
#print axioms finitePointG0BField_eq_of_vanishing
#print axioms finitePointHonestBigradingAlong
#print axioms finitePointHonestBigradingAlong_rfl
#print axioms finitePointG0BField_along
#print axioms finitePointG0BField_honestDatum
#print axioms finitePointG0BField_fiber_zero
#print axioms finitePointG0BField_fiber_pos
#print axioms finitePointHodgeData_deadFiber_eq_bot
#print axioms finitePoint_field_forced_at_honest
#print axioms finitePoint_pureField_eq_honestDatum
#print axioms finitePoint_hbig_unconditional
#print axioms finitePoint_pureDatum_chartHodge

end GSTG0BFinitePoint

end -- noncomputable section
