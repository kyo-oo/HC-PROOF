import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricTruncationTower
import GSTQuadricTruncationZ
import GSTQuadricRulingAction
import GSTQuadricRulingPointSwap
import GSTG5ComapChain
import GSTKeptVariableCorrectedLattice

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R8-K10 — THE G5 UPPER TRANSPORT, A-FACE (the chain war's high-weight half, re-struck clean)

**Strike K10 of the R8 quadric keystone front (the G5 chain's UPPER map, the
A-face).**  G5 is the seeds' ruling lattice gate `QuadricRulingLattice m`
(`GSTQuadricSeeds.lean:441-443`): both ruling coheights `= m`.  K09 (this
wave) landed the LOWER comap chain's B-mirror; C08 (the crest) landed the
A-half's tower chain, the ruling link, and the lower bound
`quadricRulingLatticeA_coheight_ge` (`GSTG5ComapChain.lean:740`).  THIS
MODULE owns the mirror motion — the UPPER half: it MOVES THE RULING-LATTICE
ROW UP THE LINEAR LADDER (the truncation tower's own isotropic family) and
lands it as W6-H's corrected gate

  QuadricLinearLatticeCorrected m  (`GSTQuadricTruncationZ.lean:266`)

— the coheight of every linear point at its CODIMENSION `2m - q` — plus the
three transports that close the sandwich at the ruling and the middle cell's
Z-family intake.

## THE DEAD NAME, KILLED (the re-strike's cause)

The landed upper-transport substrate (`GSTG5UpperTransport.lean`, R6-C09)
still spells a constant that exists NOWHERE — `quadricLinearPoint` at the
three statement sites `:115`/`:150`/`:163` (and five proof-internal sites):
the tower's true name is `quadLinearPoint` (`GSTQuadricTruncationTower.lean:80`);
repo-wide grep carries no such declaration, and the corrected gate's own home
already received the name-level repair (`quadLinearPoint` at Z's `:268`,
`quadLinearPoint_top`'s statement `:306`, the `#check` `:522` — the C11 P1
posture, `GSTKeptVariableCorrectedLattice.lean:488-501`).  THIS MODULE re-forges
the substrate's rows at the POST-REPAIR spelling — the dead name is AVOIDED
entirely — and the ONE row whose substrate body carried an un-CI'd defeq load
(the gate's satisfaction) rides C11's LANDED dual route instead
(`quadLinearLatticeCorrected_of_coheight_le`, `GSTKeptVariableCorrectedLattice.lean:447`:
the kept-variable receipt at the comap — `quadLinearKeptVariable_not_mem :194`,
the strict rungs `:240`/`:254`, the junction `:294`, the ascent `:357`, the
lower bound `:399`, the arithmetic bridge `:428`).  C09 and GSTZFamilyCompletion
(C14) are DELIBERATELY NOT in this cone (the K11 audit's law); when Front R
repairs the three sites, the substrate and this module become twin landings
of the same slice (the corpus's own either-landing law).

## THE MIDDLE CELL'S CONTRACT (the row the ledger consumes)

The minimal gate ledger of the `2m`-degree middle cell
(`quadricMiddleChart_hcCellClosed_minimalGates`,
`GSTQuadricMiddleChartHC.lean:458-472`; K08's tightened face at
`strike-drops/R8-K08/GSTQuadricMiddleGateRow.lean:159-170`) reads the four
binders `{hM, G5, QL, QH}` and consumes the family terms
`quadricZFamily m QL QH` + `quadricZFamily_ne_zero m QL QH`
(`GSTQuadricTruncationZ.lean:327`/`:390`).  THIS MODULE hands the ledger:

* **QH AS A THEOREM** — `quadricLinearLatticeCorrected_of_upper` (§4): the
  corrected gate from the keystone + the one named upper gate; the QH binder
  of every ledger row dies at it (K08's seam: "{hM, QL} if QL⇒QH lands").
* **THE `hZne` SLOT AS A THEOREM** — `quadricZFamily_ne_zero_of_upper` (§4):
  W6-H's nonvanishing row `:390` re-fired at the discharged gate — the exact
  `hZne` argument shape `quadricMiddleChartDatum` consumes.
* **G5 AS A THEOREM** — `quadricRulingLattice_of_upper` (§4): BOTH ruling
  conjuncts from the keystone + the upper gate alone (side A through the
  sandwich, side B through the σ-transport) — the G5 binder of the ledger
  and K09's `hupB` seam both die at it.

The four pinned lines of the corrected-lattice face all land here:
`QuadricTruncationLattice` (Z `:213`, row 7's named `QL`),
`QuadricLinearLatticeCorrected` (Z `:266`, row 4's OUTPUT),
`quadricZFamily` (Z `:327`) and `quadricZFamily_ne_zero` (Z `:390`, row 7's
body) — the truncation tower's ruling-lattice row, moved up and landed as
the corrected lattice, at the middle cell's own term spellings.

## What this module proves

* §0 THE NAMED UPPER GATE — `QuadricLinearLatticeUpper m` (the A-face's one
  named residual, the substrate's own def re-spelled: the strict-chain
  transport through the side retraction + the polynomial coheight
  bound — the W6-H route ledger `:257-265`, the successor front; NEVER
  restated as proved here).  Its body is VERBATIM C11's `hup` shape — K11's
  SEAM-HIGH contract (`strike-drops/R8-K11`, NOTES §3).
* §1 THE LINEAR LADDER IS GREEN AND UNCONDITIONAL — the linear kept sets
  are isotropic for `q ≤ m` (`quadLinearKept_isotropic`,
  `GSTQuadricTruncationTower.lean:70`), so the seeds' side-retraction
  primality (`quadSideIdeal_isPrime`, `GSTQuadricSeeds.lean:269`) fires at
  every rung with NO keystone; the ideals nest; the point's ideal is its
  side ideal (`quadSidePoint_asIdeal`, `:346`, `rfl`); and the kept variable
  `X_{q+1}` (killed at rung `q`, kept at rung `q+1`) makes every rung step
  STRICT — the ladder `x_q < x_{q+1} < … < x_m = rulingA`
  (`quadLinearPoint_top`, `GSTQuadricTruncationZ.lean:305`, `rfl`).
* §2 THE RULING ROW CLIMBS THE LADDER (the motion of the strike): C08's
  keystone-gated ruling lower bound (`quadricRulingLatticeA_coheight_ge`)
  read at the ladder's top through the `rfl` receipt, lifted rung by rung
  through `Order.coheight_add_one_le` (`Order_KrullDimension.lean:306`) —
  `((2 * m - q : ℕ) : ℕ∞) ≤ coheight x_q` at every `q ≤ m`, the corrected
  gate's lower half, THIS module's own route (C11's junction route is the
  landed twin; either landing carries the shared content).
* §3 THE σ-TRANSPORT — the ruling involution preserves the coheight of
  every linear point (`quadricRulingInvolution_coheight`,
  `GSTQuadricRulingAction.lean:142`, the pin's `Order.coheight_eq_of_strictMono`
  transport, `:331`): the upper gate at the head ladder transports to the
  tail lattice verbatim (the side-B mirror — K09's dual complement).
* §4 THE SANDWICH CLOSES — G5-A from the gate's `q = m` row alone (C08's
  packaging `quadricRulingLatticeA_of_coheight_le :769`); BOTH G5 conjuncts
  (side B via `quadricRulingInvolution_pointA`, strike 140,
  `GSTQuadricRulingPointSwap.lean:177`, UNCONDITIONAL); THE CORRECTED GATE
  from the two named fronts (C11's dual route, one application); the
  high-slice reindex (`quadLinearPoint_coheight_weight`, Z `:274`);
  the high-weight Z-cycles nonvanishing (`quadricZHigh_ne_zero`, Z `:293`);
  THE `hZne` GATE, PRODUCED (`quadricZFamily_ne_zero`, Z `:390`); and the
  lockstep receipt (W6-H's anchor and the sandwich's side-A identity are
  the same coheight identity).

Receipt ledger: every statement is proved unconditionally at its stated gate
scope; the hyperbolic-primality keystone (`QuadricTruncationPrimality m`,
`GSTQuadricTruncationZ.lean:195` — the C10 front, K01-K07's war) and the
upper transport (`QuadricLinearLatticeUpper m`, §0 — the strict-chain
transport, the successor front) enter ONLY as named hypotheses — W6-H's own
interfaces, never restated as proved.  The σ rows are unconditional (strike
140).  Zero placeholder tokens, zero assumed content, zero kernel-bridging
tactics.  CI-only law: the kernel is the arbiter.  Designated repair points
P1-P8 in the footer.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTQuadricTruncationTower GSTQuadricTruncationZ
open GSTQuadricRulingInvolution GSTQuadricRulingAction GSTQuadricRulingPointSwap
open GSTG5ComapChain
open MvPolynomial

-- The order on the quadric scheme's points is the SPECIALIZATION order of
-- its Zariski topology (`x ≤ y ↔ x ∈ closure {y}`), provisioned locally —
-- the corpus discipline (`GSTQuadricSeeds.lean:436`, the C08 twin `:153`,
-- the C11 twin `:122`); every `≤` and every `Order.coheight` below is
-- stated against this order.
attribute [local instance] specializationOrder

namespace GSTG5UpperTransportA

/-! ## §0 The named gate (the upper transport, the A-face residual) -/

/-- **THE LINEAR LATTICE UPPER TRANSPORT GATE** — the coheight of every
linear point is AT MOST its codimension `2m - q` (the strict-chain
transport's target).  THE ROUTE (the W6-H route ledger,
`GSTQuadricTruncationZ.lean:257-265`): every strict chain of points above
the linear point `x_q` splits at the ruling `A` — the rungs between `I_q`
and `A` transport through the side retraction
(`quadSideRetraction_ker`, `quadComap_isPrime`, `quadComap_le_of_ruling`,
the kernel-green `GSTQuadricRulingLattice.lean` §1 bricks) into strict
chains of head-ring primes below the head slice ideal, bounded by the
POLYNOMIAL-RING COHEIGHT BOUND (the finite-line templates
`Order.coheight_eq_of_strictMono`, `lineGenericPoint_coheight`); the rungs
below `A` are the G5-A upper bound itself (the `q = m` row of THIS gate).
The battle is the successor front's (the polynomial dimension engine,
C10-style); the sandwich machinery below consumes it as a named input.
The body is VERBATIM C11's `hup` shape (`GSTKeptVariableCorrectedLattice.lean:449`)
and the substrate's frozen gate modulo the name repair
(`GSTG5UpperTransport.lean:113-115`). -/
def QuadricLinearLatticeUpper (m : ℕ) : Prop :=
  ∀ q : ℕ, ∀ (hq : q ≤ m),
    Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)

/-! ## §1 The linear ladder (unconditional primality, strict rungs) -/

/-- **THE LINEAR IDEALS ARE PRIME — UNCONDITIONALLY.**  The linear kept
sets are isotropic for `q ≤ m` (the partner `2m+1-i` of a kept head
variable is a killed tail variable, `quadLinearKept_isotropic`), so the
seeds' side-retraction primality fires at every rung: the retraction at
the linear kept set kills exactly the linear ideal
(`mem_quadSideIdeal_iff`, `GSTQuadricSeeds.lean:235`) and lands in
`MvPolynomial` over `ℂ`, a domain.  NO hyperbolic keystone is consumed —
the form dies on the kept head variables, the sub-quadric battle never
starts.  This is the load-bearing difference between the linear ladder
(green) and the truncation tower (keystone-gated, C08/K09). -/
theorem quadLinearIdeal_isPrime (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    (quadSideIdeal m (quadLinearKept m q)).IsPrime :=
  quadSideIdeal_isPrime m (quadLinearKept m q) (quadLinearKept_isotropic m hq)

/-- **THE LINEAR IDEALS NEST** — the kept family grows with the rung index
(`i < q'+1` gives `i < q+1` for `q ≤ q'`), so the kill family shrinks and
the rung-`q'` ideal sits inside the rung-`q` one (the span transfer, the
C08 `quadTruncIdeal_mono` twin at the linear predicate family). -/
theorem quadLinearIdeal_mono (m : ℕ) {q q' : ℕ} (hqq' : q ≤ q') :
    quadSideIdeal m (quadLinearKept m q') ≤ quadSideIdeal m (quadLinearKept m q) := by
  rw [quadSideIdeal, quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  refine Ideal.subset_span ⟨⟨j.1, ?_⟩, rfl⟩
  have hj : ¬ ((j.1 : Fin (2 * m + 2)) : ℕ) < q' + 1 := j.2
  show ¬ ((j.1 : Fin (2 * m + 2)) : ℕ) < q + 1
  omega

/-- **THE LINEAR POINT'S IDEAL IS THE LINEAR IDEAL** (the seeds'
`quadSidePoint_asIdeal` receipt, `GSTQuadricSeeds.lean:346`, read at the
linear kept set — `rfl` one delta through `quadLinearPoint`). -/
theorem quadLinearPoint_asIdeal (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    (quadLinearPoint m q hq).asHomogeneousIdeal.toIdeal =
      quadSideIdeal m (quadLinearKept m q) :=
  quadSidePoint_asIdeal m (quadLinearKept m q) (quadLinearKept_isotropic m hq)
    ⟨0, by omega⟩ (by show (0 : ℕ) < q + 1; omega)

/-- **THE LINEAR RUNG STEP IS STRICT** — the variable `X_{q+1}` is killed
at rung `q` and kept at rung `q+1`, so the points strictly climb:
`x_q < x_{q+1}` (the order bridge turns the ideal strictness into the
specialization strictness — the C08 `quadTruncTowerPoint_lt` twin at the
linear rungs; the kept-variable receipt is the seeds' own
`quadQuotientMap_X_not_mem_quadSideIdeal`, `:289`, at the isotropic
linear family — no evaluation ladder needed). -/
theorem quadLinearPoint_lt (m : ℕ) {q : ℕ} (hq : q + 1 ≤ m) :
    quadLinearPoint m q (by omega) < quadLinearPoint m (q + 1) (by omega) := by
  have hkept : quadLinearKept m (q + 1) ⟨q + 1, by omega⟩ :=
    by show ((q + 1 : ℕ) < (q + 1) + 1); omega
  have hmem : quadQuotientMap m (X ⟨q + 1, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadLinearKept m q) := by
    refine mem_quadSideIdeal m (quadLinearKept m q) ?_
    show ¬ ((q + 1 : ℕ) < q + 1)
    omega
  have hnotmem := quadQuotientMap_X_not_mem_quadSideIdeal m (quadLinearKept m (q + 1))
    (quadLinearKept_isotropic m (by omega)) hkept
  refine ⟨(quadricScheme_le_iff_ideal m _ _).mpr ?_, fun hbad => ?_⟩
  · exact quadLinearIdeal_mono m (Nat.le_succ q)
  · have hge : quadSideIdeal m (quadLinearKept m q) ≤
        quadSideIdeal m (quadLinearKept m (q + 1)) :=
      (quadricScheme_le_iff_ideal m _ _).mp hbad
    exact hnotmem (hge hmem)

/-! ## §2 The lower bound at the linear points (the ruling row climbs the
ladder) -/

/-- **THE LINEAR POINT'S COHEIGHT LOWER BOUND** — the full ladder
`x_q < x_{q+1} < … < x_m = rulingA` (§1, unconditional rungs) joined to
C08's ruling lower bound (`m ≤ coheight rulingA` under the keystone, the
comap chain below the ruling) delivers the corrected gate's lower half at
every rung:

    ((2 * m - q : ℕ) : ℕ∞) ≤ Order.coheight (quadLinearPoint m q hq).

THE MOTION OF THE STRIKE: the ruling-lattice row (C08's lower bound, read
at the ladder's top through the `rfl` receipt `quadLinearPoint_top`,
`GSTQuadricTruncationZ.lean:305`) climbs the linear ladder rung by rung
(one `Order.coheight_add_one_le` lift per strict step,
`Order_KrullDimension.lean:306`).  The statement is C11's landed twin's
(`GSTKeptVariableCorrectedLattice.lean:399`, the junction route) — either
landing carries the shared content; THIS route is the substrate's own
(`GSTG5UpperTransport.lean:198-227`, the distance induction, re-spelled). -/
theorem quadLinearPoint_coheight_ge (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m) {q : ℕ} (hq : q ≤ m) :
    ((2 * m - q : ℕ) : ℕ∞) ≤ Order.coheight (quadLinearPoint m q hq) := by
  have key : ∀ d : ℕ, ∀ k : ℕ, ∀ (_ : m - k = d), ∀ (_ : q ≤ k), ∀ (hkm : k ≤ m),
      ((m + d : ℕ) : ℕ∞) ≤ Order.coheight (quadLinearPoint m k hkm) := by
    intro d
    induction d with
    | zero =>
        intro k hk hqk hkm
        have hkm2 : k = m := by omega
        subst k
        rw [Nat.add_zero,GSTQuadricTruncationZ.quadLinearPoint_top]
        exact quadricRulingLatticeA_coheight_ge m QP
    | succ d ih =>
        intro k hk hqk hkm
        have hb := ih (k + 1) (by omega) (by omega) (by omega)
        have hlt := quadLinearPoint_lt m (show k + 1 ≤ m by omega)
        have hone := Order.coheight_add_one_le hlt
        show ((m + d + 1 : ℕ) : ℕ∞) ≤ Order.coheight (quadLinearPoint m k hkm)
        rw [Nat.cast_succ]
        calc ((m + d : ℕ) : ℕ∞) + 1 ≤
            Order.coheight (quadLinearPoint m (k + 1) (by omega)) + 1 := by
              gcongr

          _ ≤ Order.coheight (quadLinearPoint m k hkm) := hone
  have hfin := key (m - q) q (by omega) (Nat.le_refl q) hq
  have hcast : ((m + (m - q) : ℕ) : ℕ∞) = ((2 * m - q : ℕ) : ℕ∞) := by
    apply congrArg
    omega
  rw [← hcast]
  exact hfin

/-! ## §3 The σ-transport receipt (the involution at the linear points) -/

/-- **THE σ-TRANSPORT AT THE LINEAR POINTS** — the ruling involution (the
Route-C word's letter) preserves the coheight of every point of the
quadric world (`quadricRulingInvolution_coheight`, the Route-C LINK 1,
the pin's `Order.coheight_eq_of_strictMono` transport,
`Order_KrullDimension.lean:331`): the tail-side image `σ x_q` of every
linear point carries the same coheight, so the upper transport gate at
the head linear ladder transports to the tail lattice verbatim (the
side-B mirror of the whole §1-§2 machinery — the index reflection
`i ↦ 2m+1-i`; K09's mirror chain is the dual complement). -/
theorem quadLinearPoint_coheight_sigma (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    Order.coheight ((quadricRulingInvolution m).hom (quadLinearPoint m q hq)) =
      Order.coheight (quadLinearPoint m q hq) :=
  quadricRulingInvolution_coheight m (quadLinearPoint m q hq)

/-! ## §4 THE SANDWICH — the gate's satisfaction, the G5 kill, the Z
family -/

/-- **G5-A'S UPPER HALF** — the ruling-A coheight identity (the FIRST
conjunct of `QuadricRulingLattice m`) fires from the upper transport gate
alone: the `q = m` row of `QuadricLinearLatticeUpper` is the ruling's
upper bound (the `rfl` top receipt `quadLinearPoint_top` reads the ruling
point off the ladder's top), and C08's packaging receipt
`quadricRulingLatticeA_of_coheight_le` (`GSTG5ComapChain.lean:769`) closes
it against C08's lower comap chain (the keystone's business).  THE
SANDWICH'S SIDE A. -/
theorem quadricRulingLatticeA_coheight_of_upper (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m) :
    Order.coheight (quadricRulingPointA m) = ((m : ℕ) : ℕ∞) := by
  have h := QU m (Nat.le_refl m)
  have h2m : (2 * m - m : ℕ) = m := by omega
  rw [h2m] at h
  rw [quadLinearPoint_top m] at h
  exact quadricRulingLatticeA_of_coheight_le m QP h

/-- **THE G5 KILL — BOTH RULING CONJUNCTS FROM THE UPPER TRANSPORT.**
Given the hyperbolic-primality keystone (the C10 front) and the upper
transport gate (§0, the successor front), the seeds' ruling lattice gate

    QuadricRulingLattice m  (`GSTQuadricSeeds.lean:441`)

discharges: side A through the sandwich (§4 above), side B through the
ROUTE-C TRANSPORT — the involution exchanges the two ruling generic
points (`quadricRulingInvolution_pointA`, strike 140, UNCONDITIONAL,
`GSTQuadricRulingPointSwap.lean:177`) and preserves coheight (§3), so the
side-B identity is the side-A identity carried along Route-C.  THE
LATTICE IDENTIFICATION, TRANSPORTED — K09's `hupB` seam and the ledger's
G5 binder both die at this row. -/
theorem quadricRulingLattice_of_upper (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m) :
    GSTQuadricSeeds.QuadricRulingLattice m := by
  refine ⟨quadricRulingLatticeA_coheight_of_upper m QP QU, ?_⟩
  have hco := quadricRulingInvolution_coheight m (quadricRulingPointA m)
  have hswap : quadricRulingPointB m =
      (quadricRulingInvolution m).hom (quadricRulingPointA m) :=
    (quadricRulingInvolution_pointA m).symm
  rw [hswap]
  exact hco.trans (quadricRulingLatticeA_coheight_of_upper m QP QU)

/-- **THE CORRECTED GATE SATISFIED** — `QuadricLinearLatticeCorrected m`
(W6-H's high-weight gate, `GSTQuadricTruncationZ.lean:266`, statement
verbatim) fires at the WHOLE slice `q ≤ m` from the two named fronts: the
upper transport (§0, the hypothesis) and the lower half (C11's LANDED
kept-variable receipt at the comap — `quadLinearLatticeCorrected_of_coheight_le`,
`GSTKeptVariableCorrectedLattice.lean:447`, whose `hup` binder is THIS
module's gate VERBATIM — the dual route, one application, zero new proof
content; the substrate's own distance-induction route is §2 above, the
designated fallback).  The high slice `m < p ≤ 2m` is the reindex
`q = 2m - p` (the receipt below). -/
theorem quadricLinearLatticeCorrected_of_upper (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m) :
    GSTQuadricTruncationZ.QuadricLinearLatticeCorrected m :=
  GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le m QP QU

/-- **THE HIGH-SLICE INSTANCE** — the corrected gate at the high weights:
at `m < p ≤ 2m` the linear point at `q = 2m - p` has coheight `p` (W6-H's
green reindex `quadLinearPoint_coheight_weight`, `:274`, consumed at
the discharged gate).  THE LINEAR POINT AT `q = 2m - p`, IDENTIFIED. -/
theorem quadricLinearLatticeCorrected_highSlice (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m)
    {p : ℕ} (hpm : m < p) (hp2m : p ≤ 2 * m) :
    Order.coheight (quadLinearPoint m (2 * m - p) (by omega)) = ((p : ℕ) : ℕ∞) :=
  GSTQuadricTruncationZ.quadLinearPoint_coheight_weight m
    (quadricLinearLatticeCorrected_of_upper m QP QU) hp2m (by omega)

/-- **THE HIGH-WEIGHT Z-CYCLES DO NOT VANISH** — at every high weight
`m < p ≤ 2m` the corrected linear cycle (the `hZne` gate's high half) is
nonzero at the discharged gate (W6-H's green `quadricZHigh_ne_zero`
receipt, `:293`). -/
theorem quadricZHigh_ne_zero_highSlice (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m)
    {p : ℕ} (hpm : m < p) (hp2m : p ≤ 2 * m) :
    GSTQuadricTruncationZ.quadricZHigh m
      (quadricLinearLatticeCorrected_of_upper m QP QU) hp2m (by omega) ≠ 0 :=
  GSTQuadricTruncationZ.quadricZHigh_ne_zero m
    (quadricLinearLatticeCorrected_of_upper m QP QU) hp2m (by omega)

/-- **THE `hZne` GATE, PRODUCED** — the middle cell's Z-family intake:
W6-H's full nonvanishing row (`quadricZFamily_ne_zero`,
`GSTQuadricTruncationZ.lean:390`) re-fired at the discharged corrected
gate — at the low weights the truncation cycles of the named `QL`, at
high weights THIS module's corrected linear cycles, the exact
`quadricZFamily m QL QH`/`quadricZFamily_ne_zero m QL QH` argument pair
`quadricMiddleChartDatum` consumes
(`GSTQuadricMiddleChartHC.lean:467-468`, the K08 ledger row's own terms).
The ledger's QH binder dies here. -/
theorem quadricZFamily_ne_zero_of_upper (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m)
    (QL : GSTQuadricTruncationZ.QuadricTruncationLattice m) :
    ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      GSTQuadricTruncationZ.quadricZFamily m QL
        (quadricLinearLatticeCorrected_of_upper m QP QU) p ≠ 0 :=
  GSTQuadricTruncationZ.quadricZFamily_ne_zero m QL
    (quadricLinearLatticeCorrected_of_upper m QP QU)

/-- **THE TWO G5-A ROUTES AGREE** — the corrected gate's own ruling-A
anchor receipt (W6-H, `quadricLinearLatticeCorrected_rulingA`,
`GSTQuadricTruncationZ.lean:312`) and the sandwich's side-A identity (§4)
are the same coheight identity (kernel proof irrelevance at the two
defeq elaborations of the `= m` spelling).  The corrected gate is one
level under G5 and in lockstep with it. -/
theorem quadricLinearLatticeCorrected_rulingA_agrees (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m) :
    GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA m
      (quadricLinearLatticeCorrected_of_upper m QP QU) =
      quadricRulingLatticeA_coheight_of_upper m QP QU := rfl

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) THE NAME REPAIR IS THE STRIKE: the landed substrate
  `GSTG5UpperTransport.lean` spells the DEAD `quadricLinearPoint` at its
  three statement sites (`:115`/`:150`/`:163`) and five proof-internal
  sites — plus a FOURTH dead-constant site the audit upgraded: its
  highSlice body consumes `quadricLinearPoint_coheight_weight` (`:309`),
  whose true name is `quadLinearPoint_coheight_weight`
  (`GSTQuadricTruncationZ.lean:274`; C14 spells the true name at its own
  `:373`).  The constants exist NOWHERE (the tower's true names are
  `quadLinearPoint`, `GSTQuadricTruncationTower.lean:80`, and
  `quadLinearPoint_coheight_weight`, Z `:274`; repo-wide grep: the only
  live-lemma hits are the substrate's own and prose, never a declaration).
  Z's own module already received the
  C11-P1 name repair (`quadLinearPoint` at `:268`/`:306`/`:522`); THIS
  module re-forges the substrate's rows at the post-repair spelling and
  is written to land as the substrate's CLEAN TWIN (statement-frozen:
  every re-forged statement is the substrate's own modulo the one name).
  If Front R executes the four-site name repair on the substrate
  (the three statement sites + the `:309` body site), the two modules
  dual-land the same slice (the corpus's
  either-landing law, `GSTG5ComapChain.lean:84-88` posture).
* (P2) the §1 bodies are the substrate's audited bodies verbatim modulo
  the respell; the `⟨_, fun hbad => _⟩` point-level strictness
  constructor is C08's landed precedent (`quadricRulingPoint_lt_truncTowerPoint`,
  `GSTG5ComapChain.lean:633-648`); fallback `lt_of_le_not_le` with the
  same two components (C08's P6 twin).
* (P3) §2's distance induction: the zero case's `exact
  quadricRulingLatticeA_coheight_ge m QP` rides TWO defeq loads — the
  `rfl` receipt `quadLinearPoint_top` (the two `quadSidePoint`
  applications differ only in proof arguments; W6-H landed it `rfl`,
  `GSTQuadricTruncationZ.lean:305`, the tower's `quadLinearKept_top`
  `:65` the first delta) and the `((m + 0 : ℕ) : ℕ∞)`-vs-`((m : ℕ) : ℕ∞)`
  cast (`Nat.add` iota).  The succ case's `show ((m + d + 1 : ℕ) : ℕ∞) ≤ _`
  bridges the associativity (defeq at default); `gcongr` is the corpus's
  additive-lift law (`GSTAmbientSubspaceSource.lean:610-618`; C08's P7);
  `hcast`'s `apply congrArg; omega` is the substrate's own closing.  If
  the zero-case `subst hkm2` fights the direction, close with
  `show ((m + 0 : ℕ) : ℕ∞) ≤ _` + the same `exact`.
* (P4) `quadricRulingLatticeA_coheight_of_upper`'s two `rw`s: the
  `2 * m - m` rewrite under the ℕ-cast, then `quadLinearPoint_top` at the
  EXACT `Nat.le_refl` spelling (the gate def's own instance — `h` comes
  from `QU m (Nat.le_refl m)`); if `rw [quadLinearPoint_top m] at h`
  fights the instance-arg spelling, replace with `show` + `exact`
  (defeq at default via the `rfl` receipt).
* (P5) the §3/§4 σ blocks carry the world-carrier defeq
  (`quadricWorld_carrier`, `GSTQuadricWorld.lean:132`, `rfl`):
  `quadricRulingInvolution_coheight` takes `x : (quadricWorld m).X` while
  the ruling/linear points are `quadricScheme m` — the application
  unifies at default transparency (the LANDED record melt
  `GSTQuadricGateRecord.lean:250-257` is the defeq witness).  NEVER `rw`
  across the two carrier spellings (strike-140's repair-1 posture,
  `GSTQuadricRulingPointSwap.lean:88-93`); the side-B closing
  `hco.trans …` unifies the two `= m` elaborations at default
  (fallback: `show Order.coheight (quadricRulingPointB m) = ((m : ℕ) : ℕ∞)`
  before the `exact`).
* (P6) `quadricLinearLatticeCorrected_of_upper`'s body is C11's LANDED
  dual route (one application; the `hup` binder is the gate VERBATIM).
  The substrate's own body — `intro q hq; exact
  quadricScheme_coheight_eq_of_le_of_ge m (QU q hq)
  (quadLinearPoint_coheight_ge m QP hq)` — is the designated fallback if
  C11's cone bleeds; it carries the ENat-subtraction defeq load
  `((2 * m - q : ℕ) : ℕ∞) = 2 * m - q` (C11 minted the `omega` bridge
  `quadLinearGateRHS_coe` `:428` for exactly this gap; W6-H's `:279`/`:317`
  `omega`s are the canary — if the fallback fights, repair rides W6-H's
  module first, the same stroke).
* (P7) `quadricLinearLatticeCorrected_rulingA_agrees` is `rfl`: both
  sides are proofs of the same proposition (the two RHS elaborations
  `m` and `((m : ℕ) : ℕ∞)` are defeq), closed by kernel proof
  irrelevance.  Fallback: drop the row (documentation-grade — no row
  below consumes it), or `exact proof_irrel _ _` if the elaborations
  split at a future Mathlib generation.
* (P8) THE CONE/RESOLUTION LAWS: imports ONLY registered roots
  (`GSTQuadricTruncationTower`, `GSTQuadricTruncationZ`, `GSTG5ComapChain`,
  `GSTQuadricRulingAction`, `GSTQuadricRulingPointSwap`,
  `GSTKeptVariableCorrectedLattice` + the quadric base — all in the
  lakefile's spine-lib roots at the crest); `GSTG5UpperTransport` (the
  dead-name substrate) and `GSTZFamilyCompletion` (C14, whose cone
  carries the substrate) are DELIBERATELY NOT imported.  The C11
  namespace is NEVER opened — its twins `quadLinearPoint_asIdeal`/
  `quadLinearPoint_lt`/`quadLinearPoint_coheight_ge` (this module's
  §1-§2) and `quadricRulingLatticeA_of_coheight_le` (C08's `:769`) are
  two-candidate ambiguous under a double open (the f10a30f kill class);
  the ONE C11 consumption is the qualified
  `quadLinearLatticeCorrected_of_coheight_le`.  Lands as a spine-lib
  ROOT after `GSTKeptVariableCorrectedLattice`; NEVER add this module to
  an ACTIVE/DIAGNOSTICS lane entry (the W6-H P5/T1 law).  Verdict read:
  `Built GSTG5UpperTransportA` must appear in `gst-proof-spine.log`.
-/

#check QuadricLinearLatticeUpper
#check quadLinearIdeal_isPrime
#check quadLinearIdeal_mono
#check quadLinearPoint_asIdeal
#check quadLinearPoint_lt
#check quadLinearPoint_coheight_ge
#check quadLinearPoint_coheight_sigma
#check quadricRulingLatticeA_coheight_of_upper
#check quadricRulingLattice_of_upper
#check quadricLinearLatticeCorrected_of_upper
#check quadricLinearLatticeCorrected_highSlice
#check quadricZHigh_ne_zero_highSlice
#check quadricZFamily_ne_zero_of_upper
#check quadricLinearLatticeCorrected_rulingA_agrees
#check quadLinearPoint
#check quadLinearKept
#check quadLinearKept_isotropic
#check quadLinearKept_top
#check quadricRulingPointA
#check quadricRulingPointB
#check GSTQuadricSeeds.QuadricRulingLattice
#check GSTQuadricTruncationZ.QuadricLinearLatticeCorrected
#check GSTQuadricTruncationZ.QuadricTruncationLattice
#check QuadricTruncationPrimality
#check quadLinearPoint_top
#check quadricLinearLatticeCorrected_rulingA
#check quadLinearPoint_coheight_weight
#check quadricZHigh
#check quadricZHigh_ne_zero
#check quadricZFamily
#check quadricZFamily_ne_zero
#check quadricRulingInvolution_coheight
#check quadricRulingInvolution_pointA
#check quadricScheme_le_iff_ideal
#check quadricScheme_coheight_eq_of_le_of_ge
#check quadricRulingLatticeA_coheight_ge
#check quadricRulingLatticeA_of_coheight_le
#check GSTKeptVariableCorrectedLattice.quadLinearLatticeCorrected_of_coheight_le

#print axioms quadLinearIdeal_isPrime
#print axioms quadLinearIdeal_mono
#print axioms quadLinearPoint_asIdeal
#print axioms quadLinearPoint_lt
#print axioms quadLinearPoint_coheight_ge
#print axioms quadLinearPoint_coheight_sigma
#print axioms quadricRulingLatticeA_coheight_of_upper
#print axioms quadricRulingLattice_of_upper
#print axioms quadricLinearLatticeCorrected_of_upper
#print axioms quadricLinearLatticeCorrected_highSlice
#print axioms quadricZHigh_ne_zero_highSlice
#print axioms quadricZFamily_ne_zero_of_upper
#print axioms quadricLinearLatticeCorrected_rulingA_agrees

end GSTG5UpperTransportA

end -- noncomputable section
