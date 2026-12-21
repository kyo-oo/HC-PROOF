import Mathlib
import GSTG0BArbitraryWorld
import GSTG0IdentificationSeam
import GSTProjectiveHodgeBigrading
import GSTG0DebtPn
import GSTG0GateDischargeGAGA
import GSTStratificationGate
import GSTAmbientRankOneClosure
import GSTClassicalHodgeFiberedCosmology
import GSTProjectiveOverC
import GSTGeometricRealizationStage2D
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# G2-7 — G0-B AT THE PROJECTIVE WORLDS: THE FIELD, AND THE GATES IT CONSUMES

M1's ambient row (`AUDIT-W2I` §6; the record
`ClassicalG0InputsAfterGAGA.hodgeBigrading`,
`GSTG0GateDischargeGAGA.lean:366-369`): the A-indexed G0-B field — the genuine
Hodge decomposition of `H^{2p}(V(ℂ), ℚ)` — at the projective worlds
`projectiveWorld n`, with every gate the construction consumes NAMED and
graded.  The parenthetical of the strike order — the ambient data
`AmbientProjectiveCohomologyData` (`GSTG0DebtPn.lean:164-172`) — is answered
line by line: the computation gate's two fields are consumed exactly where
they bite, and NOWHERE else is anything assumed.

## The five findings

1. **THE FIELD IS GREEN AT THE PROJECTIVE WORLDS, AND ITS VALUE IS FORCED.**
   The slice `g0BProjectiveField` — a term of the record's exact field type at
   `V := projectiveWorld n`, at every analytification `A`, every weight — is
   the wave-9 pure-`(p,p)` engine: one line, zero gates for the TYPE.  At the
   honest analytification it IS the wave-9 ℙⁿ row
   (`theProjectiveHodgeBigrading.bigrading`), the honest ambient datum's
   bigrading (`ambientGenuineDatum`), and W3-A's pure type-discharge — all
   three `rfl`.  The value is UNIQUE, not chosen: any bigrading of the
   world's degree-`2p` carrier whose rational fiber is everything EQUALS the
   field (`fiberTop_bigrading_eq_purePP` — the seam's purity rigidity
   `hodgeBigrading_eq_of_pure` plus fiber-detects-purity
   `ppComponent_of_rationalHodgeSubspace_top`).  The ONE classical input at
   this world is therefore the ambient FIBER LAW (purity of ℙⁿ: every rational
   degree-`2p` class is of type `(p,p)`) — and that premise is what the
   identification row `afterGAGA_hodgeBigrading_projective_eq_of_fiberTop`
   consumes.  Dead weights are FORCED by the computation gate's vanishing
   field alone (`g0BProjectiveField_deadWeight_unique`).

2. **THE W3-A GATE MACHINERY FIRES GREEN AT ℙⁿ — THE PURE STEP FILTRATION.**
   The two conjugate-span lemmas (`conjugateSpan_bot`, `conjugateSpan_top`)
   are green for EVERY conjugation interface: `rational_fixed` makes the
   conjugate image contain every rational pure tensor, whose ℂ-span is
   everything.  On them the pure step filtration `F^a = ⊤` for `a ≤ p`, `⊥`
   above discharges the SHAPE of W3-A's gate at EVERY carrier and EVERY
   conjugation (`pureFiltrationGate κ p : HodgeFiltrationGate VQ (2 * p)`):
   W3-A's two named gates HB-CONJ + HB-FIL collapse to ONE — the rigid
   conjugation interface HB-CONJ.  **THE ENGINE RECEIPT**
   `hodgeBigradingOfGate_pureFiltration_eq_purePP`: W3-A's green engine
   `hodgeBigradingOfGate`, fed the pure steps, RE-DERIVES the wave-9 pure
   decomposition — the module-header promise of the W3-A ledger's HB-FIL row
   ("under `AmbientProjectiveCohomologyData` the filtration is pure ... and
   the engine rederives the wave-9 pure decomposition",
   `GSTG0BArbitraryWorld.lean:69`), now a theorem.  The A-indexed composite:
   the conjugation-to-filtration adapter `arbitraryFiltrationOfConjugations`
   feeds W3-A's manufacture `g0B_field_of_filtration`, and the manufactured
   field at EVERY world is the pure family
   (`g0B_field_of_pureGates`) — the gate route adds no content beyond the
   conjugation interface; at the projective world its output IS the field
   (`g0BProjectiveField_of_pureGates`).

3. **THE ODD-WEIGHT WALL (a refuted route, with the anchors).**  The pure
   one-step gate is REFUTED at odd weights on any live carrier:
   `oddWeight_gate_middle_twoStep` — at weight `2p+1` the gate's own
   `disj`/`split` at the middle index `p+1` demand `F(p+1) ⊓ κ̄(F(p+1)) = ⊥`
   while `F(p+1) ⊕ κ̄(F(p+1))` covers everything; a one-step middle (`⊤` or
   `⊥`) forces the complexification SUBSINGLETON (the `⊤` case through
   `conjugateSpan_top`, the `⊥` case through the split decomposition).  A
   live odd-weight gate demands a GENUINE two-step middle — the
   linear-algebra shadow of paired odd-weight components.  The field never
   sits there (its weights are `2p`), and classically ℙⁿ's odd-degree
   cohomology vanishes; the wall stamps the shape demand, nothing more.

4. **THE AMBIENT COMPUTATION GATE'S ROWS — `AmbientProjectiveCohomologyData`
   consumed, both fields.**
   * Live weights `p ≤ n` (`finrank_two_p`): the field's rational fiber is
     ONE-DIMENSIONAL from the computation gate + fiber-`⊤` + ANY nonzero
     class (`ambient_pureFiber_finrank_one`) — the corpus's
     `ambient_fiber_finrank_one` row with the G0-C dependency DROPPED: at the
     pure field every nonzero class seeds the fiber engine, the G0-C
     nonvanishing was an artifact of the seed choice.
   * The inflation kill REFUTED at ℙⁿ: under the computation gate and the
     G0-C nonvanishing gate, W3-A's inflation certificate
     `chartHodgeStatement_of_fiberTop_iff` applied to the corpus's
     gate-derived chart row yields FULL SURJECTIVITY of the cycle-class map
     (`ambient_cycleClass_surjective_of_gates`) — NO non-algebraic witness
     exists (`ambient_no_nonalgebraic_witness_of_gates`).  This is the exact
     negation of the arbitrary-world verdict (`chartHodgeStatement_pure_kill`,
     `GSTG0BArbitraryWorld.lean:190-198`), DERIVED at the one family of worlds
     where it is classically true.
   * Every weight: `g0BProjectiveField_chartHodge_of_gate` — the field's chart
     is honest at EVERY weight of every ambient projective world (live: the
     computation + nonvanishing gates through the corpus row; dead: the
     computation gate ALONE — the dead row `pureG0BDatum_deadChart_of_gate`
     holds at the pure datum for ANY cycle-class map).

5. **WHICH GATES THE FIELD CONSUMES — the ledger** (the strike's demanded
   answer, row by row):

| Row | Consumes | Grade |
|---|---|---|
| The field TYPE at `projectiveWorld n` (every `A`, every `p`) | NOTHING — the wave-9 pure-`(p,p)` engine, legal at every rational carrier | GREEN (constructed) |
| Field = wave-9 ℙⁿ row = honest ambient datum's bigrading = W3-A's pure discharge | definitional (`rfl`) | GREEN |
| The value pinned among fiber-`⊤` bigradings | the seam's purity rigidity + fiber-detects-purity | GREEN — the CLASSICAL premise is the ambient fiber law (purity of ℙⁿ), named, never assumed |
| Dead weights forced | `AmbientProjectiveCohomologyData.vanishing` + W3-A's dead-carrier rigidity | the computation gate's vanishing field consumed |
| Fiber rank one at live weights | `AmbientProjectiveCohomologyData.finrank_two_p` + fiber-`⊤` (any nonzero seed) | the computation gate's dimension field consumed; the G0-C gate DROPPED |
| Chart honesty at every weight | live: the computation gate + the G0-C nonvanishing gate (the corpus row); dead: the computation gate alone | both ambient gates consumed where they bite |
| The W3-A gate-route manufacture | HB-CONJ alone (the rigid conjugation interface, a named classical residue); HB-FIL's shape is a GREEN theorem at the pure steps | the two named gates reduce to one |
| The identification of the pure steps with the TRUE Hodge filtration of ℙⁿ | classical purity (the true `F^a H^{2p}` is `⊤` for `a ≤ p`, `⊥` above) | named, as ever — and at ℙⁿ the green choice IS the honest one |

## Scope fences

NO gate is claimed discharged beyond the constructed ones: the conjugation
interface `HodgeConjugation` stays the named residue HB-CONJ (rigid by
`HodgeConjugation_map_unique`, never instantiated here); the ambient
computation gate and the G0-C nonvanishing gate stay the named
classical-unimplemented inputs they are in `GSTG0DebtPn`'s ledger.  The
surjectivity statements occur ONLY as derived consequences of the named
ambient gates at the projective worlds (the corpus's own honesty-ledger item
1, "H^{2p} one-dimensional, generated by the class of a linear ℙ^{n-p}"),
never gate-free, never at arbitrary `V`.  No claim about odd weights beyond
the wall theorem.  Nothing here subtracts from the arbitrary-`V` G0 debt.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTProjectiveHodgeBigrading
open GSTG0GateDischargeGAGA
open GSTStratificationGate
open GSTClassicalHodgeFiberedCosmology
open GSTAmbientRankOneClosure
open GSTG0BArbitraryWorld
open GSTG0IdentificationSeam
open GSTG0DebtPn

namespace GSTG0BProjective

/-! ## §1 The field at the projective worlds (the type-discharge, unconditional) -/

/-- **THE G0-B FIELD AT THE PROJECTIVE WORLDS.**  The A-indexed slice of
`ClassicalG0InputsAfterGAGA.hodgeBigrading` (`GSTG0GateDischargeGAGA.lean:366-369`)
at `V := projectiveWorld n`: at every ambient dimension, every
analytification of the packaged world, every codimension weight — the
wave-9 pure-`(p,p)` engine (`GSTProjectiveHodgeBigrading.lean:130-134`),
legal at every rational carrier.  Zero gates consumed for the TYPE. -/
noncomputable def g0BProjectiveField (n : Nat) (A : AnalytificationData (projectiveWorld n))
    (p : Nat) : HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  purePPBigrading (RationalSingularCohomology A (2 * p)) p

/-- **THE PURITY LAW AT THE SLICE** — the `(p,p)`-component is everything
(the wave-9 law at every analytification of every ambient world). -/
theorem g0BProjectiveField_pure (n : Nat) (A : AnalytificationData (projectiveWorld n))
    (p : Nat) :
    (g0BProjectiveField n A p).ppComponent = ⊤ :=
  purePPBigrading_ppComponent (RationalSingularCohomology A (2 * p)) p

/-- **THE DEGENERACY LAW AT THE SLICE** — every off-diagonal component is
zero (the wave-9 law at every analytification of every ambient world). -/
theorem g0BProjectiveField_degenerate (n : Nat) (A : AnalytificationData (projectiveWorld n))
    (p : Nat) (j : Fin (2 * p + 1)) (hj : j ≠ ppIndex p) :
    (g0BProjectiveField n A p).component j = ⊥ :=
  purePPBigrading_component_ne_pp (RationalSingularCohomology A (2 * p)) p j hj

/-- **THE FIBER LAW AT THE SLICE** — the rational Hodge fiber of the field is
the whole degree-`2p` cohomology group, at every analytification, every
weight (the wave-9 fiber law, `rationalHodgeSubspace_purePP_eq_top`,
`GSTProjectiveHodgeBigrading.lean:162-166`). -/
theorem g0BProjectiveField_fiber_top (n : Nat) (A : AnalytificationData (projectiveWorld n))
    (p : Nat) :
    rationalHodgeSubspace (g0BProjectiveField n A p) = ⊤ :=
  rationalHodgeSubspace_purePP_eq_top (RationalSingularCohomology A (2 * p)) p

/-- **THE HONEST-READING RECEIPT.**  At the honest wave-8/9 analytification
the field IS the wave-9 ℙⁿ record row
(`theProjectiveHodgeBigrading.bigrading`, the first G0-B row of the
nine-gate ledger, `GSTProjectiveHodgeBigrading.lean:354-358`) — definitional. -/
theorem g0BProjectiveField_honest (n : Nat) (p : Nat) :
    g0BProjectiveField n (projectiveWorldAnalytification n) p =
      theProjectiveHodgeBigrading.bigrading n p :=
  rfl

/-- **THE HONEST-DATUM RECEIPT.**  The field at the honest analytification IS
the bigrading of the honest ambient datum (`ambientGenuineDatum`,
`GSTG0DebtPn.lean:224-230`) — the datum the G0-C gate assembles —
definitional through the reducible datum. -/
theorem g0BProjectiveField_eq_ambientGenuineDatum (n : Nat)
    (D : AmbientLinearSubspaceClassData) (p : Nat) :
    g0BProjectiveField n (projectiveWorldAnalytification n) p =
      (ambientGenuineDatum n D).hodgeBigrading p :=
  rfl

/-- **THE TYPE-DISCHARGE COINCIDENCE.**  W3-A's arbitrary-world pure
type-discharge `pureAfterGAGABField`
(`GSTG0BArbitraryWorld.lean:138-141`), restricted to the projective world,
IS the field — the two constructed readings of the record's B-field type
coincide at `projectiveWorld n` by the same engine. -/
theorem g0BProjectiveField_eq_pureAfterGAGA (n : Nat)
    (A : AnalytificationData (projectiveWorld n)) (p : Nat) :
    g0BProjectiveField n A p =
      pureAfterGAGABField (projectiveWorld n) A p :=
  rfl

/-! ## §2 The pure step filtration: W3-A's gate discharged in SHAPE at every carrier -/

/-- **THE CONJUGATE OF THE ZERO SUBMODULE IS ZERO.**  The bottom's carrier is
`{0}`, its conjugate image is `{0}`, the span is `⊥`.  Green for every
conjugation interface. -/
theorem conjugateSpan_bot {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) :
    conjugateSpan κ (⊥ : Submodule ℂ (Complexification VQ)) = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.2
  rintro y ⟨x, rfl⟩
  have hx0 : (x : Complexification VQ) = 0 := (Submodule.mem_bot ℂ).mp x.2
  have h0 : κ.map (x : Complexification VQ) = 0 := by
    rw [hx0]
    exact map_zero _
  show κ.map (x : Complexification VQ) ∈ (⊥ : Submodule ℂ (Complexification VQ))
  rw [h0]
  exact Submodule.zero_mem _

/-- **THE CONJUGATE OF EVERYTHING IS EVERYTHING.**  For EVERY conjugation
interface: `rational_fixed` pins every rational pure tensor inside the
conjugate image, and the ℂ-span of the rational image is the whole
complexification (the seam's tensor-induction generation idiom,
`GSTG0IdentificationSeam.lean:234-269`).  Green, κ-arbitrary. -/
theorem conjugateSpan_top {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) :
    conjugateSpan κ (⊤ : Submodule ℂ (Complexification VQ)) = ⊤ := by
  have hrat : ∀ v : VQ, complexificationMapQ VQ v ∈
      conjugateSpan κ (⊤ : Submodule ℂ (Complexification VQ)) := by
    intro v
    refine Submodule.subset_span ⟨(⟨complexificationMapQ VQ v, Submodule.mem_top⟩ :
      (⊤ : Submodule ℂ (Complexification VQ))), ?_⟩
    exact κ.rational_fixed v
  have hgen : ∀ z : Complexification VQ,
      z ∈ conjugateSpan κ (⊤ : Submodule ℂ (Complexification VQ)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul r v =>
        have hsmul : r • ((1 : ℂ) ⊗ₜ[ℚ] v) = r ⊗ₜ[ℚ] v := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ (hrat v)
    | add z₁ z₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  apply Submodule.ext
  intro z
  constructor
  · intro _
    exact Submodule.mem_top
  · intro _
    exact hgen z

/-- **THE PURE STEP FILTRATION** at weight `2p`: `F^a = ⊤` for `a ≤ p`,
`⊥` above — classically the TRUE Hodge filtration of `ℙⁿ`'s degree-`2p`
cohomology (purity: `F^a H^{2p} = H^{2p}` for `a ≤ p`, `0` above).  The
wave-9 `purePPComponents` pattern (`GSTProjectiveHodgeBigrading.lean:87-89`)
on the `ℕ`-indexed filtration index. -/
def pureFiltrationSteps (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p : Nat) : Nat → Submodule ℂ (Complexification VQ) :=
  fun a => if a ≤ p then ⊤ else ⊥

/-- **THE STEP LAW BELOW THE CUTOFF.** -/
theorem pureFiltrationSteps_le (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p a : Nat) (h : a ≤ p) :
    pureFiltrationSteps VQ p a = ⊤ :=
  if_pos h

/-- **THE STEP LAW ABOVE THE CUTOFF.** -/
theorem pureFiltrationSteps_gt (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p a : Nat) (h : p < a) :
    pureFiltrationSteps VQ p a = ⊥ :=
  if_neg (by omega)

/-- **THE FILTRATION IS ANTITONE.**  A step function `⊤…⊤⊥…⊥` decreases. -/
theorem pureFiltrationSteps_anti (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (p a b : Nat) (hab : a ≤ b) :
    pureFiltrationSteps VQ p b ≤ pureFiltrationSteps VQ p a := by
  by_cases hb : b ≤ p
  · have ha : a ≤ p := hab.trans hb
    -- the double rewrite lands at `⊤ ≤ ⊤`; the rw epilogue closes it
    rw [pureFiltrationSteps_le VQ p b hb, pureFiltrationSteps_le VQ p a ha]
  · rw [pureFiltrationSteps_gt VQ p b (by omega)]
    exact bot_le

/-- **THE DISJOINTNESS LAW** — `F^a ⊓ κ̄(F^{2p+1-a}) = ⊥` at every level: below
the cutoff the conjugate side is the conjugate of `⊥`; above it the
filtration side IS `⊥`. -/
theorem pureFiltrationSteps_disj (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) :
    (pureFiltrationSteps VQ p a) ⊓
      (conjugateSpan κ (pureFiltrationSteps VQ p (2 * p + 1 - a))) = ⊥ := by
  by_cases ha : a ≤ p
  · rw [pureFiltrationSteps_le VQ p a ha,
      pureFiltrationSteps_gt VQ p (2 * p + 1 - a) (by omega), conjugateSpan_bot,
      top_inf_eq]
  · rw [pureFiltrationSteps_gt VQ p a (by omega)]
    exact (Submodule.eq_bot_iff _).mpr fun z hz =>
      (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)

/-- **THE SPLIT LAW** — `F^a` and `κ̄(F^{2p+1-a})` jointly cover: below the
cutoff the filtration side is everything and `0` rides the conjugate of `⊥`;
above it the conjugate side is the conjugate of `⊤` (everything) and `0`
rides `⊥`. -/
theorem pureFiltrationSteps_split (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) (x : Complexification VQ) :
    ∃ u v : Complexification VQ,
      u ∈ pureFiltrationSteps VQ p a ∧
      v ∈ conjugateSpan κ (pureFiltrationSteps VQ p (2 * p + 1 - a)) ∧
      u + v = x := by
  by_cases ha : a ≤ p
  · have hFa : pureFiltrationSteps VQ p a = ⊤ := pureFiltrationSteps_le VQ p a ha
    have hFb : pureFiltrationSteps VQ p (2 * p + 1 - a) = ⊥ :=
      pureFiltrationSteps_gt VQ p (2 * p + 1 - a) (by omega)
    refine ⟨x, 0, ?_, ?_, ?_⟩
    · rw [hFa]
      exact Submodule.mem_top
    · rw [hFb, conjugateSpan_bot]
      exact Submodule.zero_mem _
    · rw [add_zero]
  · have hFa : pureFiltrationSteps VQ p a = ⊥ := pureFiltrationSteps_gt VQ p a (by omega)
    have hFb : pureFiltrationSteps VQ p (2 * p + 1 - a) = ⊤ :=
      pureFiltrationSteps_le VQ p (2 * p + 1 - a) (by omega)
    refine ⟨0, x, ?_, ?_, ?_⟩
    · rw [hFa]
      exact Submodule.zero_mem _
    · rw [hFb, conjugateSpan_top]
      exact Submodule.mem_top
    · rw [zero_add]

/-- **THE PURE FILTRATION GATE (W3-A's HB-FIL, discharged in SHAPE).**  The
pure step filtration satisfies EVERY field of W3-A's
`HodgeFiltrationGate VQ (2 * p)` (`GSTG0BArbitraryWorld.lean:375-391`) at
EVERY rational carrier, for EVERY conjugation interface — the gate's
filtration shape is a THEOREM, and the named residue HB-FIL reduces to the
named residue HB-CONJ (the rigid conjugation interface,
`HodgeConjugation_map_unique`).  Classically, at `ℙⁿ` this gate IS the true
one: the pure steps are the true Hodge filtration by purity. -/
noncomputable def pureFiltrationGate (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p : Nat) : HodgeFiltrationGate VQ (2 * p) where
  κ := κ
  F := pureFiltrationSteps VQ p
  anti := pureFiltrationSteps_anti VQ p
  F_zero := pureFiltrationSteps_le VQ p 0 (by omega)
  F_top := pureFiltrationSteps_gt VQ p (2 * p + 1) (by omega)
  disj := pureFiltrationSteps_disj VQ κ p
  split := pureFiltrationSteps_split VQ κ p

/-- Step receipt: the gate's `F^a` is `⊤` at `a ≤ p`. -/
theorem pureFiltrationGate_F_of_le (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) (h : a ≤ p) :
    (pureFiltrationGate VQ κ p).F a = ⊤ :=
  pureFiltrationSteps_le VQ p a h

/-- Step receipt: the gate's `F^a` is `⊥` above `p`. -/
theorem pureFiltrationGate_F_of_gt (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (p a : Nat) (h : p < a) :
    (pureFiltrationGate VQ κ p).F a = ⊥ :=
  pureFiltrationSteps_gt VQ p a h

/-- **THE ENGINE RECEIPT — W3-A'S ENGINE RE-DERIVES THE WAVE-9 DECOMPOSITION.**
  `hodgeBigradingOfGate` at the pure gate outputs EXACTLY the wave-9 pure-`(p,p)`
  bigrading: at the diagonal slot the component is `F^p ⊓ κ̄(F^p) = ⊤`, off it
  `⊥` — the ℙⁿ-base promise of the W3-A ledger's HB-FIL row
  (`GSTG0BArbitraryWorld.lean:69`), proved.  The two G0-B routes — wave-9's
  direct engine and W3-A's filtration-gate engine — COINCIDE at the pure
  steps, at every carrier, every weight, every conjugation. -/
theorem hodgeBigradingOfGate_pureFiltration_eq_purePP {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (κ : HodgeConjugation VQ) (p : Nat) :
    hodgeBigradingOfGate (pureFiltrationGate VQ κ p) = purePPBigrading VQ p := by
  apply hodgeBigrading_eq_of_component
  intro j
  by_cases hj : j = ppIndex p
  · subst hj
    rw [hodgeBigradingOfGate_component, purePPBigrading_component]
    have hv : (ppIndex p).val = p := rfl
    rw [hv, show 2 * p - p = p from by omega]
    rw [pureFiltrationGate_F_of_le VQ κ p p (le_refl p), conjugateSpan_top,
      top_inf_eq, purePPComponents_pp]
  · have hjv : j.val ≠ p := fun h => hj (Fin.ext h)
    rw [hodgeBigradingOfGate_component, purePPBigrading_component, purePPComponents_ne hj]
    by_cases hlt : j.val < p
    · rw [pureFiltrationGate_F_of_le VQ κ p j.val (by omega),
        pureFiltrationGate_F_of_gt VQ κ p (2 * p - j.val) (by omega),
        conjugateSpan_bot, top_inf_eq]
    · rw [pureFiltrationGate_F_of_gt VQ κ p j.val (by omega)]
      exact (Submodule.eq_bot_iff _).mpr fun z hz =>
        (Submodule.mem_bot ℂ).mp ((Submodule.mem_inf.mp hz).1)

/-- **THE OUTPUT IS CONJUGATION-INDEPENDENT.**  The engine's output at the
pure gate does not depend on the conjugation interface (the components are
`⊤`/`⊥` steps) — and the interface is rigid anyway
(`HodgeConjugation_map_unique`).  The gate route pins ONE field. -/
theorem hodgeBigradingOfGate_pureFiltration_conj_indep {VQ : Type} [AddCommGroup VQ]
    [Module ℚ VQ] (κ₁ κ₂ : HodgeConjugation VQ) (p : Nat) :
    hodgeBigradingOfGate (pureFiltrationGate VQ κ₁ p) =
      hodgeBigradingOfGate (pureFiltrationGate VQ κ₂ p) := by
  rw [hodgeBigradingOfGate_pureFiltration_eq_purePP,
    hodgeBigradingOfGate_pureFiltration_eq_purePP]

/-- **THE ODD-WEIGHT WALL (a refuted route).**  At odd weight `2p+1` the
gate's own laws at the MIDDLE index `p+1` — `disj` : `F ⊓ κ̄(F) = ⊥` with
BOTH sides at the same level `n+1-(p+1) = p+1`, `split` : the same pair
covers — force any ONE-STEP middle (`F(p+1) = ⊤` or `⊥`) onto a DEAD
carrier.  A live odd-weight gate demands a genuine two-step middle.  The
field never sits at odd weights (its weights are `2p`); the wall stamps the
shape demand of the gate interface itself. -/
theorem oddWeight_gate_middle_twoStep {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (p : Nat) (G : HodgeFiltrationGate VQ (2 * p + 1))
    (hstep : G.F (p + 1) = ⊤ ∨ G.F (p + 1) = ⊥) :
    Subsingleton (Complexification VQ) := by
  have hidx : 2 * p + 1 + 1 - (p + 1) = p + 1 := by omega
  refine ⟨fun x y => ?_⟩
  rcases hstep with h | h
  · have hd := G.disj (p + 1)
    rw [hidx, h, conjugateSpan_top, top_inf_eq] at hd
    have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp (by rw [← hd]; exact Submodule.mem_top)
    have hy0 : y = 0 := (Submodule.mem_bot ℂ).mp (by rw [← hd]; exact Submodule.mem_top)
    rw [hx0, hy0]
  · obtain ⟨u, v, hu, hv, huv⟩ := G.split (p + 1) x
    obtain ⟨u', v', hu', hv', huv'⟩ := G.split (p + 1) y
    rw [hidx] at hv hv'
    rw [h] at hu hu'
    rw [h, conjugateSpan_bot] at hv
    rw [h, conjugateSpan_bot] at hv'
    have hx0 : x = 0 := by
      rw [← huv, (Submodule.mem_bot ℂ).mp hu, (Submodule.mem_bot ℂ).mp hv, add_zero]
    have hy0 : y = 0 := by
      rw [← huv', (Submodule.mem_bot ℂ).mp hu', (Submodule.mem_bot ℂ).mp hv', add_zero]
    rw [hx0, hy0]

/-- **THE CONJUGATION-TO-FILTRATION ADAPTER.**  From a conjugation interface
family (the W3-A ledger's named residue HB-CONJ, promoted to the record's
A-indexed shape) the pure gates assemble W3-A's
`ArbitraryHodgeFiltrationData` (`GSTG0BArbitraryWorld.lean:560-563`) —
HB-FIL manufactured from HB-CONJ at every world, every analytification,
every weight, by the pure step theorem above. -/
noncomputable def arbitraryFiltrationOfConjugations
    (κF : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat), HodgeConjugation (RationalSingularCohomology A (2 * p))) :
    ArbitraryHodgeFiltrationData where
  gate V A p := pureFiltrationGate (RationalSingularCohomology A (2 * p)) (κF V A p) p

/-- **THE MANUFACTURE VERDICT.**  W3-A's field manufacture
`g0B_field_of_filtration`, fed the pure gates, outputs the PURE FAMILY at
every world, every analytification, every weight — the gate route adds no
content beyond the conjugation interface: the record's B-field through W3-A's
gate machinery is a THEOREM of HB-CONJ alone, and its value is the degenerate
reading at every world carrying a non-algebraic even class (W3-A §1's
verdict) — the HONEST reading at the projective worlds (§4 below). -/
theorem g0B_field_of_pureGates
    (κF : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat), HodgeConjugation (RationalSingularCohomology A (2 * p)))
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : Nat) :
    g0B_field_of_filtration (arbitraryFiltrationOfConjugations κF) V A p =
      purePPBigrading (RationalSingularCohomology A (2 * p)) p :=
  hodgeBigradingOfGate_pureFiltration_eq_purePP (κF V A p) p

/-- **THE GATE-ROUTE FIELD AT THE PROJECTIVE WORLD IS THE FIELD.**  W3-A's
manufacture, restricted to `projectiveWorld n`, lands exactly the slice of
§1 — the third constructed reading of the same value. -/
theorem g0BProjectiveField_of_pureGates
    (κF : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
      (p : Nat), HodgeConjugation (RationalSingularCohomology A (2 * p)))
    (n : Nat) (A : AnalytificationData (projectiveWorld n)) (p : Nat) :
    g0B_field_of_filtration (arbitraryFiltrationOfConjugations κF)
        (projectiveWorld n) A p =
      g0BProjectiveField n A p :=
  g0B_field_of_pureGates κF (projectiveWorld n) A p

/-! ## §3 The rigidity: the content gate at the projective world is the FIBER LAW alone -/

/-- **THE MASTER RIGIDITY (any carrier, zero geometry).**  A bigrading at
weight `2p` whose rational Hodge fiber is everything EQUALS the wave-9 pure
engine's output: fiber-`⊤` forces the `(p,p)`-component `⊤`
(`ppComponent_of_rationalHodgeSubspace_top`,
`GSTG0IdentificationSeam.lean:231-269`), and purity determines the whole
decomposition (`hodgeBigrading_eq_of_pure`, `:214-223`).  The fiber-`⊤`
bigradings of any carrier form a SINGLETON — the pure one. -/
theorem fiberTop_bigrading_eq_purePP {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {p : Nat} (b : HodgeBigrading VQ (2 * p))
    (htop : rationalHodgeSubspace b = ⊤) :
    b = purePPBigrading VQ p :=
  hodgeBigrading_eq_of_pure b (purePPBigrading VQ p)
    (ppComponent_of_rationalHodgeSubspace_top b htop)
    (purePPBigrading_ppComponent VQ p)

/-- **THE FIELD IS UNIQUE AT THE PROJECTIVE WORLDS, GIVEN THE AMBIENT FIBER
LAW.**  At every analytification of every ambient projective world, every
weight: ANY bigrading of the world's degree-`2p` carrier with fiber `⊤` IS
the field.  The ONE classical input at this world is the premise — the
ambient fiber law (purity of `ℙⁿ`, classically true: every rational
degree-`2p` class is of type `(p,p)`) — and nothing else. -/
theorem g0BProjectiveField_unique_of_fiberTop (n : Nat)
    (A : AnalytificationData (projectiveWorld n)) (p : Nat)
    (b : HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p))
    (htop : rationalHodgeSubspace b = ⊤) :
    b = g0BProjectiveField n A p :=
  fiberTop_bigrading_eq_purePP b htop

/-- **THE RECORD-FACING IDENTIFICATION ROW (the W2-S5 packaging-seam shape,
at the projective world).**  For ANY after-GAGA input record, the record's
own B-field at `projectiveWorld n` — at any analytification, any weight —
equals the constructed field of §1 whenever the ambient fiber law holds
there.  This is the row the model-world record assembly consumes: the
record's ℙⁿ face is pinned by the fiber law alone, with zero further input. -/
theorem afterGAGA_hodgeBigrading_projective_eq_of_fiberTop
    (D : ClassicalG0InputsAfterGAGA) (n : Nat)
    (A : AnalytificationData (projectiveWorld n)) (p : Nat)
    (htop : rationalHodgeSubspace
      (D.hodgeBigrading (projectiveWorld n) A p) = ⊤) :
    D.hodgeBigrading (projectiveWorld n) A p = g0BProjectiveField n A p :=
  fiberTop_bigrading_eq_purePP _ htop

/-- **DEAD WEIGHTS ARE FORCED BY THE COMPUTATION GATE ALONE.**  Above the
cutoff, `AmbientProjectiveCohomologyData.vanishing` kills the carrier, and
W3-A's dead-carrier rigidity (`g0B_deadWeight_free`,
`GSTG0BArbitraryWorld.lean:297-302`) collapses every bigrading onto the
field: at the dead weights of the ambient worlds the G0-B field is not a
choice at all. -/
theorem g0BProjectiveField_deadWeight_unique (B : AmbientProjectiveCohomologyData)
    (n p : Nat) (hp : n < p)
    (b : HodgeBigrading
      (RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p)) (2 * p)) :
    b = g0BProjectiveField n (projectiveWorldAnalytification n) p := by
  haveI hsub : Subsingleton
      (RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p)) :=
    B.vanishing n p hp
  exact g0B_deadWeight_free (projectiveWorld n) (projectiveWorldAnalytification n) p b _

/-! ## §4 The ambient computation gate's rows (`AmbientProjectiveCohomologyData` consumed) -/

/-- **THE BARE-CLASS SEED NONVANISHING** — the rank-one closure's
`seed_ne_zero_of_class_ne_zero` idiom
(`GSTAmbientRankOneClosure.lean:90-99`), at a class that is not a cycle-class
application: the seed subtype is nonzero exactly when the underlying class
is (the `congrArg Subtype.val` transport, verbatim body).  Needed so the
fiber rank row below can seed on ANY nonzero class, not on a subspace
cycle's class. -/
theorem fiberSeed_ne_zero_of_class_ne_zero {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    {kappa : RationalSingularCohomology H.analytification (2 * p)}
    (hmem : kappa ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hne : kappa ≠ 0) :
    (⟨kappa, hmem⟩ : ClassicalHodgeFiber V H p) ≠ 0 := by
  intro h0
  apply hne
  have hv := congrArg Subtype.val h0
  simpa using hv

/-- **THE FIBER RANK ROW (the computation gate's dimension field consumed,
the G0-C gate DROPPED).**  Under the ambient computation gate, at every live
weight, the field's rational Hodge fiber — the WHOLE degree-`2p` group by
the green fiber law — is ONE-DIMENSIONAL: ANY nonzero class seeds the
corpus's rank-one engine.  The corpus's `ambient_fiber_finrank_one`
(`GSTG0DebtPn.lean:311-327`) needed the G0-C nonvanishing gate to exhibit a
nonzero cycle-class seed; at the pure field every nonzero class is a Hodge
class, so the seed is free and the row consumes the computation gate alone. -/
theorem ambient_pureFiber_finrank_one (B : AmbientProjectiveCohomologyData)
    (D : AmbientLinearSubspaceClassData) (n p : Nat) (hp : p ≤ n)
    (kappa : RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p))
    (hkappa : kappa ≠ 0) :
    Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n) (ambientGenuineDatum n D) p)
      = 1 := by
  have hmem : kappa ∈ rationalHodgeSubspace ((ambientGenuineDatum n D).hodgeBigrading p) := by
    rw [ambientGenuineDatum_fiber_eq_top n D p]
    exact Submodule.mem_top
  refine (finrank_eq_one_iff_of_nonzero'
    (⟨kappa, hmem⟩ : ClassicalHodgeFiber (projectiveWorld n) (ambientGenuineDatum n D) p)
    (fiberSeed_ne_zero_of_class_ne_zero hmem hkappa)).mpr ?_
  intro w
  obtain ⟨q, hq⟩ := ambient_multiple_of_finrank_one B n p hp kappa hkappa w.1
  exact ⟨q, Subtype.ext hq⟩

/-- **THE INFLATION KILL REFUTED AT ℙⁿ (surjectivity derived, both ambient
gates consumed).**  Under the computation gate and the G0-C nonvanishing
gate, the chart Hodge statement holds at the honest ambient datum (the
corpus row `ambient_chartHodgeStatement_of_gates`,
`GSTG0DebtPn.lean:495-503`), and W3-A's inflation certificate
(`chartHodgeStatement_of_fiberTop_iff`,
`GSTG0BArbitraryWorld.lean:165-183`) converts it — the bigrading being the
field's, fiber `⊤` by construction — into FULL SURJECTIVITY of the
cycle-class map onto `H^{2p}`.  At the arbitrary world the same certificate
inflates the fiber-`⊤` reading into a classical falsehood
(`chartHodgeStatement_pure_kill`); at the ambient projective worlds it is
TRUE, derived from the named gates — the honesty-ledger item 1 of
`GSTAmbientProjectiveChartLaw`. -/
theorem ambient_cycleClass_surjective_of_gates (B : AmbientProjectiveCohomologyData)
    (D : AmbientLinearSubspaceClassData) (n p : Nat) (hp : p ≤ n)
    (x : RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p)) :
    ∃ Z : codimensionCycles (projectiveWorld n).X p,
      (ambientGenuineDatum n D).cycleClass p Z = x :=
  (chartHodgeStatement_of_fiberTop_iff (ambientGenuineDatum_fiber_eq_top n D p)).mp
    (ambient_chartHodgeStatement_of_gates B D n p hp) x

/-- **NO NON-ALGEBRAIC WITNESS EXISTS AT THE AMBIENT WORLDS, UNDER THE
GATES.**  W3-A's kill (`chartHodgeStatement_pure_kill`) demands a rational
class outside the cycle-class range; at every live chart of every ambient
projective world the gates REFUTE its existence.  The pure reading of the
field is honest exactly where the record needs it. -/
theorem ambient_no_nonalgebraic_witness_of_gates (B : AmbientProjectiveCohomologyData)
    (D : AmbientLinearSubspaceClassData) (n p : Nat) (hp : p ≤ n) :
    ¬ ∃ x : RationalSingularCohomology (projectiveWorldAnalytification n) (2 * p),
      ∀ Z : codimensionCycles (projectiveWorld n).X p,
        (ambientGenuineDatum n D).cycleClass p Z ≠ x := by
  rintro ⟨x, hx⟩
  obtain ⟨Z, hZ⟩ := ambient_cycleClass_surjective_of_gates B D n p hp x
  exact hx Z hZ

/-- **THE DEAD-CHART ROW AT THE PURE DATUM, COMPUTATION GATE ALONE.**  Above
the cutoff the carrier vanishes by the computation gate, so the chart Hodge
statement holds at the pure datum for ANY cycle-class map whatsoever (the
corpus's `ambient_deadWeight_chartHodge` body,
`GSTG0DebtPn.lean:343-352`, at W3-A's `pureG0BDatum` with the class map an
arbitrary parameter — zero map included). -/
theorem pureG0BDatum_deadChart_of_gate (B : AmbientProjectiveCohomologyData)
    (n p : Nat) (hp : n < p)
    (cl : ∀ q : Nat, codimensionCycles (projectiveWorld n).X q →ₗ[ℚ]
      RationalSingularCohomology (projectiveWorldAnalytification n) (2 * q)) :
    ChartHodgeStatement (projectiveWorld n)
      (pureG0BDatum (projectiveWorld n) (projectiveWorldAnalytification n) cl) p := by
  haveI hsub : Subsingleton
      (RationalSingularCohomology
        (pureG0BDatum (projectiveWorld n) (projectiveWorldAnalytification n) cl).analytification
        (2 * p)) := B.vanishing n p hp
  intro x hx
  have hx0 : x = 0 := Subsingleton.elim x 0
  refine LinearMap.mem_range.mpr ⟨0, ?_⟩
  rw [map_zero]
  exact hx0.symm

/-- **THE TERMINAL ROW: THE FIELD'S CHART IS HONEST AT EVERY WEIGHT OF EVERY
AMBIENT PROJECTIVE WORLD, UNDER THE AMBIENT GATES.**  Live weights: the
computation gate plus the G0-C nonvanishing gate, through the corpus row.
Dead weights: the computation gate alone (the dead-chart row above, at the
honest datum's own class maps).  The fiber-`⊤` reading of the field — the
degenerate reading at worlds with non-algebraic even classes — is CERTIFIED
HONEST at the projective worlds at every weight, gate-derived, with the
inflation kill refuted exactly where the record needs the field. -/
theorem g0BProjectiveField_chartHodge_of_gate (B : AmbientProjectiveCohomologyData)
    (D : AmbientLinearSubspaceClassData) (n p : Nat) :
    ChartHodgeStatement (projectiveWorld n) (ambientGenuineDatum n D) p := by
  by_cases hp : p ≤ n
  · exact ambient_chartHodgeStatement_of_gates B D n p hp
  · exact ambient_deadWeight_chartHodge B n p (by omega) D

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check g0BProjectiveField
#check g0BProjectiveField_pure
#check g0BProjectiveField_degenerate
#check g0BProjectiveField_fiber_top
#check g0BProjectiveField_honest
#check g0BProjectiveField_eq_ambientGenuineDatum
#check g0BProjectiveField_eq_pureAfterGAGA
#check conjugateSpan_bot
#check conjugateSpan_top
#check pureFiltrationSteps
#check pureFiltrationSteps_le
#check pureFiltrationSteps_gt
#check pureFiltrationSteps_anti
#check pureFiltrationSteps_disj
#check pureFiltrationSteps_split
#check pureFiltrationGate
#check pureFiltrationGate_F_of_le
#check pureFiltrationGate_F_of_gt
#check hodgeBigradingOfGate_pureFiltration_eq_purePP
#check hodgeBigradingOfGate_pureFiltration_conj_indep
#check oddWeight_gate_middle_twoStep
#check arbitraryFiltrationOfConjugations
#check g0B_field_of_pureGates
#check g0BProjectiveField_of_pureGates
#check fiberTop_bigrading_eq_purePP
#check g0BProjectiveField_unique_of_fiberTop
#check afterGAGA_hodgeBigrading_projective_eq_of_fiberTop
#check g0BProjectiveField_deadWeight_unique
#check fiberSeed_ne_zero_of_class_ne_zero
#check ambient_pureFiber_finrank_one
#check ambient_cycleClass_surjective_of_gates
#check ambient_no_nonalgebraic_witness_of_gates
#check pureG0BDatum_deadChart_of_gate
#check g0BProjectiveField_chartHodge_of_gate

#print axioms g0BProjectiveField_pure
#print axioms g0BProjectiveField_degenerate
#print axioms g0BProjectiveField_fiber_top
#print axioms g0BProjectiveField_honest
#print axioms g0BProjectiveField_eq_ambientGenuineDatum
#print axioms g0BProjectiveField_eq_pureAfterGAGA
#print axioms conjugateSpan_bot
#print axioms conjugateSpan_top
#print axioms pureFiltrationSteps_le
#print axioms pureFiltrationSteps_gt
#print axioms pureFiltrationSteps_anti
#print axioms pureFiltrationSteps_disj
#print axioms pureFiltrationSteps_split
#print axioms pureFiltrationGate_F_of_le
#print axioms pureFiltrationGate_F_of_gt
#print axioms hodgeBigradingOfGate_pureFiltration_eq_purePP
#print axioms hodgeBigradingOfGate_pureFiltration_conj_indep
#print axioms oddWeight_gate_middle_twoStep
#print axioms g0B_field_of_pureGates
#print axioms g0BProjectiveField_of_pureGates
#print axioms fiberTop_bigrading_eq_purePP
#print axioms g0BProjectiveField_unique_of_fiberTop
#print axioms afterGAGA_hodgeBigrading_projective_eq_of_fiberTop
#print axioms g0BProjectiveField_deadWeight_unique
#print axioms fiberSeed_ne_zero_of_class_ne_zero
#print axioms ambient_pureFiber_finrank_one
#print axioms ambient_cycleClass_surjective_of_gates
#print axioms ambient_no_nonalgebraic_witness_of_gates
#print axioms pureG0BDatum_deadChart_of_gate
#print axioms g0BProjectiveField_chartHodge_of_gate

end GSTG0BProjective

end -- noncomputable section

/-!
MODULE STATUS (G2-7 — G0-B at the projective worlds, delivered with the gate
ledger).  The A-indexed G0-B field at `projectiveWorld n` is CONSTRUCTED at
every analytification and weight (the wave-9 pure engine), and its value is
PINNED: unique among fiber-`⊤` bigradings by the seam's purity rigidity (the
ONE classical input at this world is the ambient fiber law — purity of `ℙⁿ`),
forced at dead weights by the computation gate's vanishing field alone.
W3-A's filtration-gate machinery fires green at the world: the pure step
filtration discharges the gate's shape at every carrier for every conjugation
interface (HB-FIL reduces to the rigid HB-CONJ), and the gate engine
RE-DERIVES the wave-9 decomposition (the W3-A ledger's ℙⁿ-base promise,
proved).  The ambient computation gate `AmbientProjectiveCohomologyData` is
consumed exactly at its two fields: the dimension row gives the field's
one-dimensional fiber with the G0-C dependency dropped (any nonzero class
seeds), the vanishing row forces the dead weights and carries the dead
charts; together with the G0-C nonvanishing gate the live charts close and
W3-A's inflation certificate yields full surjectivity — the inflation kill
REFUTED at the ambient worlds, the negation of the arbitrary-world verdict
at the worlds where it is classically true.  The odd-weight wall stamps the
gate interface's shape demand (one-step middles die).  ZERO placeholder
tokens, ZERO kernel-bridging tactics, ZERO new axioms; expected axiom set
for every `#print axioms` receipt above: `[propext, Classical.choice,
Quot.sound]`.

DESIGNATED CI REPAIR POINTS (no local build, by campaign law):
* P1 — `hodgeBigradingOfGate_pureFiltration_eq_purePP`: the diagonal
  `rw [hv, show 2 * p - p = p from by omega]` chain; if the vintage's `rw`
  balks at the `rfl`-proven `hv` or the folded `n - a.val` display, re-spell
  with `show` (the component equality in `F p ⊓ conjugateSpan … (F (2 * p - p))`
  form) and rewrite with the `F_of_le` receipts; fallback
  `simp only [hodgeBigradingOfGate_component, purePPBigrading_component,
  pureFiltrationGate_F_of_le, pureFiltrationGate_F_of_gt, conjugateSpan_bot,
  conjugateSpan_top, top_inf_eq, purePPComponents_pp, purePPComponents_ne]`
  then `split_ifs`-free case cleanup.
* P2 — `oddWeight_gate_middle_twoStep`: the `rw [← hd]; exact
  Submodule.mem_top` membership terms; if `rw [← hd]` motive-traps, re-spell
  as `hd ▸ Submodule.mem_top` or prove the membership by
  `Submodule.mem_bot`-elimination from `hd`'s subtype reading.
* P3 — `g0B_field_of_pureGates`: the defeq composition
  `g0B_field_of_filtration (arbitraryFiltrationOfConjugations κF) V A p`
  against the engine receipt; if `exact` refuses to unfold the two defs,
  `show hodgeBigradingOfGate (pureFiltrationGate _ (κF V A p) p) = _` first.
* P4 — `ambient_cycleClass_surjective_of_gates`: the iff-`mp` application
  needs `(ambientGenuineDatum n D).analytification` to unfold to
  `projectiveWorldAnalytification n` for `x`'s type — reducible by
  construction (`ambientGenuineDatum` is `@[reducible]`,
  `GSTG0DebtPn.lean:224`); if the vintage complains, `show` the statement
  with the unfolded analytification.
* P5 — the `Fin.ext` reorientation in
  `hodgeBigradingOfGate_pureFiltration_eq_purePP`'s `hjv`
  (`fun h => hj (Fin.ext h)`); if `Fin.ext`'s binder shape moved at the pin,
  re-spell as `by simp [ppIndex]`.

REGISTRATION NOTE for the push protocol (WAVE2 §P / REGISTRATION-RECIPE §4):
registered as a NEW ROOT of `GSTHodgeProofSpineLib` (append `"GSTG0BProjective"`
to the roots list at lakefile.toml) and the module inventory regenerated
(scripts/gst-proof/import-map.py); the import cone here is Mathlib + the
landed G0 lane (GSTG0BArbitraryWorld, GSTG0IdentificationSeam,
GSTG0DebtPn, GSTG0GateDischargeGAGA, GSTProjectiveHodgeBigrading,
GSTStratificationGate, GSTAmbientRankOneClosure,
GSTClassicalHodgeFiberedCosmology) + the Stage-2D/2F/2G substrate — no
`GSTTwelvePoint*`, no `GSTHypothesisSpanning*`, no
`GSTDegenerateFamilyRefutation`, no `GSTModelWorldClosure` (the model-family
weight-0 tie composes at the assembly task from the `rfl` receipts here).
-/
