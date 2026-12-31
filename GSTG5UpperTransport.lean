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

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-C09 — THE G5 UPPER TRANSPORT (the chain war's high-weight half)

**Strike C09 of the GST quadric gates (the G5 chain war's UPPER half).**
The corrected linear lattice gate
`QuadricLinearLatticeCorrected m` (`GSTQuadricTruncationZ.lean:266` — W6-H's
mirrored-weight finding) claims the coheight of every linear point at its
CODIMENSION: `Order.coheight (quadLinearPoint m q hq) = 2 * m - q` at
every `q ≤ m`.  C08 (the LOWER comap chain, this wave) owns the LOWER
bounds — the tower chain below the ruling (`m ≤ coheight rulingA` under
the hyperbolic-primality keystone); THIS MODULE owns the UPPER half and
the three transports that close the sandwich:

* **§1 THE LINEAR LADDER IS GREEN AND UNCONDITIONAL.**  The linear kept
  sets are isotropic for `q ≤ m` (`quadLinearKept_isotropic`,
  `GSTQuadricTruncationTower.lean:70`), so the seeds' own side-retraction
  primality (`quadSideIdeal_isPrime`, `GSTQuadricSeeds.lean:269` — the
  retraction lands in a polynomial ring over `ℂ`, a domain) fires at every
  linear rung: the linear ideals are prime with NO keystone, and the kept
  variable `X_{q+1}` (killed at rung `q`, kept at rung `q+1`) makes every
  rung step strict through the C08 order bridge.  The linear points climb
  strictly to the ruling: `x_q < x_{q+1} < … < x_m = rulingA`
  (`quadLinearPoint_top`, `GSTQuadricTruncationZ.lean:305`, `rfl`).

* **§2 THE LOWER BOUND AT THE LINEAR POINTS (the corrected gate's low
  half at the high slice).**  The linear ladder (§1, unconditional) joined
  to C08's ruling-to-tower link (keystone-gated: `rulingA < x_{m-1} < … <
  x_0` top) delivers `((2 * m - q : ℕ) : ℕ∞) ≤ coheight x_q` — the full
  `2m - q` strict steps upward, the mirror of C08's tower induction at the
  linear rungs.  This row exists in NO prior module: C08 delivered the
  tower points and the ruling only.

* **§3 THE ROUTE-C TRANSPORT RECEIPTS** — the σ-involution preserves
  coheight (`quadricRulingInvolution_coheight`,
  `GSTQuadricRulingAction.lean:142` — the pin's
  `Order.coheight_eq_of_strictMono` transport, the Route-C LINK 1
  machinery) and exchanges the two ruling generic points
  (`quadricRulingInvolution_pointA/B`, strike 140,
  `GSTQuadricRulingPointSwap.lean` — UNCONDITIONAL, kernel-green): the
  lattice identification rides Route-C from side A to side B.

* **§4 THE SANDWICH CLOSES.**  The upper bound enters as THIS MODULE's
  one named gate — `QuadricLinearLatticeUpper m` (the strict-chain
  transport through the side retraction, closed with the polynomial-ring
  coheight bound — the W6-H route ledger's own successor front,
  `GSTQuadricTruncationZ.lean:257-265`) — and from it, with the keystone
  and C08's lower comap chain, BOTH G5 conjuncts of
  `QuadricRulingLattice m` (`GSTQuadricSeeds.lean:441`) discharge:
  side A through C08's packaging receipt, side B through the Route-C
  σ-transport (§3).  The corrected gate fires at the WHOLE slice `q ≤ m`
  (hence at the high slice `m < p ≤ 2m`, `q = 2m - p`, through W6-H's
  green reindex `quadLinearPoint_coheight_weight`), and the high-weight
  Z-cycles do not vanish (`quadricZHigh_ne_zero` at the discharged gate).

Receipt ledger: every statement is proved unconditionally at its stated
gate scope; the keystone (`QuadricTruncationPrimality m`, the C10 front)
and the upper transport (`QuadricLinearLatticeUpper m`, the polynomial
coheight battle) enter ONLY as named hypotheses — W6-H's own interfaces,
never restated as proved.  Zero placeholder tokens, zero assumed content,
zero kernel-bridging tactics.  CI-only law: the kernel is the arbiter.
Designated repair points P1-P8 in the footer.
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
-- the corpus discipline (`GSTQuadricSeeds.lean:436`, the C08 twin `:153`);
-- every `≤` and every `Order.coheight` below is stated against this order.
attribute [local instance] specializationOrder

namespace GSTG5UpperTransport

/-! ## §0 The named gate (the upper transport, the successor front) -/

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
C10-style); the sandwich machinery below consumes it as a named input. -/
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
(green) and the truncation tower (keystone-gated, C08). -/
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

/-! ## §2 The lower bound at the linear points (the corrected gate's low
half at the high slice) -/

/-- **THE LINEAR POINT'S COHEIGHT LOWER BOUND** — the full ladder
`x_q < x_{q+1} < … < x_m = rulingA` (§1, unconditional rungs) joined to
C08's ruling lower bound (`m ≤ coheight rulingA` under the keystone, the
comap chain below the ruling) delivers the corrected gate's lower half at
every rung:

    ((2 * m - q : ℕ) : ℕ∞) ≤ Order.coheight (quadLinearPoint m q hq).

THE ROUTE: distance induction toward the ruling (C08's
`quadTruncTowerPoint_coheight_ge` skeleton mirrored at the linear family —
the point chain runs UP to `x_m` and one rung step is one
`Order.coheight_add_one_le` lift); the base is C08's keystone-gated ruling
bound through the `rfl` top receipt `quadLinearPoint_top`.  The tower part
of the chain below the ruling is C08's; the linear part above it is THIS
module's. -/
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
        subst hkm2
        rw [Nat.add_zero,quadLinearPoint_top]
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

/-! ## §3 The Route-C transport receipts (the σ-involution) -/

/-- **THE σ-TRANSPORT AT THE LINEAR POINTS** — the ruling involution (the
Route-C word's letter) preserves the coheight of every point of the
quadric world (`quadricRulingInvolution_coheight`, the Route-C LINK 1,
the pin's `Order.coheight_eq_of_strictMono` transport): the tail-side
image `σ x_q` of every linear point carries the same coheight, so the
upper transport gate at the head linear ladder transports to the tail
lattice verbatim (the side-B mirror of the whole §1-§2 machinery — the
index reflection `i ↦ 2m+1-i`). -/
theorem quadLinearPoint_coheight_sigma (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    Order.coheight ((quadricRulingInvolution m).hom (quadLinearPoint m q hq)) =
      Order.coheight (quadLinearPoint m q hq) :=
  quadricRulingInvolution_coheight m (quadLinearPoint m q hq)

/-! ## §4 THE SANDWICH — the gate's satisfaction and the G5 kill -/

/-- **G5-A'S UPPER HALF** — the ruling-A coheight identity (the FIRST
conjunct of `QuadricRulingLattice m`) fires from the upper transport gate
alone: the `q = m` row of `QuadricLinearLatticeUpper` is the ruling's
upper bound (the `rfl` top receipt `quadLinearPoint_top` reads the ruling
point off the ladder's top), and C08's packaging receipt
`quadricRulingLatticeA_of_coheight_le` closes it against C08's lower
comap chain (the keystone's business).  THE SANDWICH'S SIDE A. -/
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
points (`quadricRulingInvolution_pointA`, strike 140, UNCONDITIONAL) and
preserves coheight (§3), so the side-B identity is the side-A identity
carried along Route-C.  THE LATTICE IDENTIFICATION, TRANSPORTED. -/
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
(W6-H's high-weight gate, `GSTQuadricTruncationZ.lean:266`) fires at the
WHOLE slice `q ≤ m` from the two named fronts: the upper transport (§0,
the hypothesis) and this module's linear lower bound (§2, the keystone's
tower link below the ruling).  The high slice `m < p ≤ 2m` is the reindex
`q = 2m - p` (the receipt below). -/
theorem quadricLinearLatticeCorrected_of_upper (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m) :
    GSTQuadricTruncationZ.QuadricLinearLatticeCorrected m := by
  intro q hq
  have e : ((2 * m - q : ℕ) : ℕ∞) = 2 * m - q := by norm_cast
  rw [← e]
  exact quadricScheme_coheight_eq_of_le_of_ge m (QU q hq)
    (quadLinearPoint_coheight_ge m QP hq)

/-- **THE HIGH-SLICE INSTANCE** — the corrected gate at the high weights:
at `m < p ≤ 2m` the linear point at `q = 2m - p` has coheight `p` (W6-H's
green reindex `quadLinearPoint_coheight_weight`, consumed at the
discharged gate).  THE LINEAR POINT AT `q = 2m - p`, IDENTIFIED. -/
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
receipt). -/
theorem quadricZHigh_ne_zero_highSlice (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m)
    {p : ℕ} (hpm : m < p) (hp2m : p ≤ 2 * m) :
    GSTQuadricTruncationZ.quadricZHigh m
      (quadricLinearLatticeCorrected_of_upper m QP QU) hp2m (by omega) ≠ 0 :=
  GSTQuadricTruncationZ.quadricZHigh_ne_zero m
    (quadricLinearLatticeCorrected_of_upper m QP QU) hp2m (by omega)

/-- **THE TWO G5-A ROUTES AGREE** — the corrected gate's own ruling-A
anchor receipt (W6-H, `quadricLinearLatticeCorrected_rulingA`) and the
sandwich's side-A identity (§4) are the same coheight identity (proof
irrelevance at the two elaborations).  The corrected gate is one level
under G5 and in lockstep with it. -/
theorem quadricLinearLatticeCorrected_rulingA_agrees (m : ℕ) [NeZero m]
    (QP : QuadricTruncationPrimality m)
    (QU : QuadricLinearLatticeUpper m) :
    GSTQuadricTruncationZ.quadricLinearLatticeCorrected_rulingA m
      (quadricLinearLatticeCorrected_of_upper m QP QU) =
      quadricRulingLatticeA_coheight_of_upper m QP QU := rfl

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) `quadLinearIdeal_mono`/`quadLinearPoint_lt`'s span-and-bridge
  blocks (§1) are the C08 `quadTruncIdeal_mono`/`quadTruncTowerPoint_lt`
  bodies transposed at the linear predicate family; the `have hj := j.2`
  spelling and the `show ¬ … < q + 1` bridges ride the same defeq loads
  (C08's P3/P5 twins).  Fallback: `change … at …` on the hypothesis.
* (P2) `quadLinearPoint_asIdeal` applies the seeds' `rfl` receipt one
  delta through `quadLinearPoint`; if the application fights the
  `DecidablePred` instance (the tower's own instance is in scope), close
  with `rfl` directly — the seeds' own `quadSidePoint_asIdeal` precedent.
* (P3) `quadLinearPoint_coheight_ge`'s distance induction (§2): the
  zero-case `subst` and the defeq `exact quadricRulingLatticeA_coheight_ge`
  ride `quadLinearPoint_top`'s `rfl` (W6-H's own load, kernel-pending
  there too); the succ-case `show ((m + d + 1 : ℕ) : ℕ∞) ≤ _` bridges the
  associativity (defeq at default).  The `gcongr` lift is C08's P7 idiom;
  fallback: the `exact_mod_cast` route of `quadric_carriers_positive_
  dimensional` (`GSTQuadricCarrierGrowth.lean:373-378`).
* (P4) the anonymous `⟨_, _⟩` strictness constructor (§1) is the corpus's
  `lineClosedPointAt_lt` precedent; fallback `lt_of_le_not_le` with the
  same two components (C08's P6 twin).
* (P5) `quadricRulingLatticeA_coheight_of_upper`'s two `rw`s: the
  `2 * m - m` rewrite under the ℕ-cast, then `quadLinearPoint_top` at the
  EXACT `Nat.le_refl` spelling (the gate def's own instance); if the
  `rw [quadLinearPoint_top m] at h` pattern fights the instance-arg
  spelling, replace with `show` + `exact` (defeq at default via the `rfl`
  receipt).
* (P6) the B-side Route-C block (§4): the `hswap` have carries the
  world-carrier defeq (`quadricWorld_carrier`, `GSTQuadricWorld.lean:132`,
  `rfl`); `hco.trans …` unifies the middle coheights at default
  transparency.  NEVER `rw` across the two carrier spellings — the
  corpus's own coe-law precedent (strike-140's repair 1,
  `GSTQuadricRulingPointSwap.lean:88-93`).
* (P7) `quadricZHigh_ne_zero_highSlice` and the high-slice receipts
  consume W6-H's green reindex at the exact gate spellings; the `(by
  omega)` side conditions (`2 * m - p ≤ m`) close at the hypotheses in
  scope.
* (P8) THE SEQUENCING LAW: this module imports `GSTQuadricTruncationZ`
  (riding the incoming push), the kernel-green ruling-action/point-swap
  cone, and THIS WAVE's C08 drop `GSTG5ComapChain` (lands FLAT at the
  repo root per the registration recipe) — its CI verdict is downstream
  of TruncationZ's cone and C08's.  Legal as a spine-lib ROOT (the W6-H
  precedent); NEVER add this module to an ACTIVE/DIAGNOSTICS lane entry.
  If C08's module lands SECOND, the four consumed bricks (the order
  bridge, the coheight antisymmetry helper, the ruling lower bound, the
  ruling packaging receipt) re-forge in one pass from its audited bodies
  (the substrate law: identical statements modulo the namespace).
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
#check quadricLinearLatticeCorrected_rulingA_agrees
#check quadLinearPoint
#check quadricRulingPointA
#check quadricRulingPointB
#check GSTQuadricSeeds.QuadricRulingLattice
#check GSTQuadricTruncationZ.QuadricLinearLatticeCorrected
#check QuadricTruncationPrimality
#check quadricRulingInvolution_coheight
#check quadricRulingInvolution_pointA
#check quadricScheme_le_iff_ideal
#check quadricScheme_coheight_eq_of_le_of_ge
#check quadricRulingLatticeA_coheight_ge
#check quadricRulingLatticeA_of_coheight_le
#check quadLinearPoint_top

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
#print axioms quadricLinearLatticeCorrected_rulingA_agrees

end GSTG5UpperTransport

end -- noncomputable section
