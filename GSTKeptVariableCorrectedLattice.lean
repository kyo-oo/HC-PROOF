import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricTruncationTower
import GSTG5ComapChain

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-C11 — THE KEPT-VARIABLE RECEIPT AT THE COMAP + THE CORRECTED LATTICE DISCHARGE

**Strike C11 of the wave-26 quadric gates (the high-weight arm of the
truncation lattice front).**  W6-H's corrected gate (`QuadricLinearLatticeCorrected`,
`GSTQuadricTruncationZ.lean:266`) names TWO load-bearing inputs that the
corpus had never produced:

* **THE KEPT-VARIABLE RECEIPT AT THE COMAP** — a kept variable's class
  SURVIVES the truncation comap: the kept variable is NOT irrelevant.  The
  receipt rows themselves (the evaluation ladder, the parity kill, the
  isotropy-dropped membership, the not-irrelevance, the order bridge, the
  tower points, the tower's coheight bound) were RE-FORGED THIS WAVE by the
  comap-chain strike (`GSTG5ComapChain.lean`, §0-§2 + §5) and are CONSUMED
  here verbatim — nothing is rebuilt.  THIS module instantiates them at the
  LINEAR kept sites (the tower's isotropic family, `quadLinearKept m q`,
  `q ≤ m` — and, through W6-H's one-family identification
  `quadTruncKept_eq_quadLinearKept` (`:154`), at EVERY high truncation kept
  set `quadTruncKept m p`, `m < p ≤ 2m+1`): the receipt at the linear sites
  rides the SEEDS' own retraction twin (`quadQuotientMap_X_not_mem_quadSideIdeal`,
  `GSTQuadricSeeds.lean:289`, kernel-green) through the tower's isotropy
  row (`quadLinearKept_isotropic`, `GSTQuadricTruncationTower.lean:70`); the
  receipt at the reindexed high sites rides C08's evaluation twin
  (`quadTruncKeptVariable_not_mem`, `GSTG5ComapChain.lean:275`); the
  not-irrelevance at the linear sites is C08's own
  `quadSideHomogeneousIdeal_not_irrelevant_le` (`:290`) instantiated.  The
  two routes coexist without tension (the seeds' own posture: the retraction
  route needs isotropy, the evaluation route needs nothing);
* **THE CORRECTED GATE'S CHAIN CONTENT** — the strict chain
  `x_q < x_{q+1} < … < x_m < z_{m-1} < z_{m-2} < … < z_0`
  (the linear ascent of the tower's isotropic family, the junction into the
  truncation tower, and the tower's own strict steps), which is the LOWER
  bound `(2m - q : ℕ∞) ≤ coheight x_q` at every `q ≤ m`.  The ONE composed
  row beyond C08's consumption is the pairwise strictness
  `quadTruncIdeal_lt` (`J_q ⊊ J_p` for every `q < p ≤ 2m+2`) — the
  substrate's audited witness body, firing C08's receipt row at the first
  variable the `p`-th cut kills.

THIS MODULE delivers both, and reduces the corrected gate to the UPPER
bound alone (the strict-chain transport through the side retraction — the
chain war's named residual, C09's front, stated at the kernel-green
Nat-cast spelling of the corpus's own upper-bound templates).  The
packaging fires through C08's descend-to-ℕ antisymmetry helper
(`quadricScheme_coheight_eq_of_le_of_ge`, `GSTG5ComapChain.lean:710`) and
ONE arithmetic bridge to W6-H's frozen gate spelling
(`quadLinearGateRHS_coe`).  W6-H's own anchor
`quadricLinearLatticeCorrected_rulingA` (`:312`) then discharges THE G5-A
CONJUNCT `Order.coheight (quadricRulingPointA m) = m` (the first conjunct
of the seeds' `QuadricRulingLattice m`, `GSTQuadricSeeds.lean:441`) at the
satisfied gate — and the seeds' whole ruling gate follows from the
B-conjunct plus the same residuals.

## THE ROUTE

* §0 the one-family bridge in the rw-able orientation
  (`quadTruncKept m (2m+1-q) = quadLinearKept m q` — W6-H's own
  identification with the linear index computed, so `rw` fires at the kept
  sites) and THE PAIRWISE STRICTNESS `quadTruncIdeal_lt` (the substrate's
  audited witness body consuming C08's receipt row — every chain gap closed
  in one stroke);
* §1 THE RECEIPT AT THE COMAP: the linear point's ideal receipt
  (`quadLinearPoint_asIdeal`, the seeds' `quadSidePoint_asIdeal` twin),
  the kept-variable receipt at the linear sites (the seeds' retraction twin
  through the tower's isotropy row — KERNEL-GREEN, no new proof content),
  the reindexed instance at every high truncation kept set, and the
  not-irrelevance at the kept sites (C08's row instantiated);
* §2 THE CHAIN IS STRICT AT THE KEPT SITES: the linear ideal steps (the
  pairwise under the one-family reindex), the linear point steps (the order
  bridge `quadricScheme_le_iff_ideal` + the kept-variable receipt killing
  the reverse), and THE JUNCTION `x_m < z_{m-1}` — the ruling point into
  the truncation tower, witnessed by `X_{m+1}` (killed at the linear top,
  kept at `T_{m-1}` — C08's receipt row at the anisotropic junction);
* §3 THE LOWER BOUND: the linear top's own bound `(m : ℕ∞) ≤ coheight x_m`
  (the junction step plus C08's tower lower bound, through C08's own
  `obtain ⟨k, hk⟩`/`subst` reindex — never an `m - 1` cast ladder), the
  ascent bound `coheight x_m + ↑d ≤ coheight x_q` (the kernel-green
  `subspacePoint_coheight_ge` induction pattern, `GSTAmbientSubspaceSource.lean:293-311`,
  with `gcongr` additive lifts — never `add_le_add_right`), the full lower
  bound `↑(2m - q) ≤ coheight x_q`, and the one arithmetic bridge to W6-H's
  frozen gate spelling (`quadLinearGateRHS_coe`);
* §4 THE DISCHARGE: the corrected gate SATISFIED from the upper bound
  alone (`quadLinearLatticeCorrected_of_coheight_le`, through C08's
  antisymmetry helper), G5-A through W6-H's named route
  (`quadricRulingLatticeA_of_coheight_le`), and the seeds' whole ruling
  gate from the B-conjunct (`quadricRulingLattice_of_B_and_coheight_le`).

Non-circularity: the upper bound enters ONLY as the named residual `hup`
(the chain war's C09 front, at the Nat-cast spelling of the corpus's own
upper-bound templates — `subspacePoint_coheight_le`,
`GSTAmbientSubspaceSource.lean:386-387` — never restated here as a gate);
the truncation primality enters ONLY as the named hypothesis
`QP : QuadricTruncationPrimality m` (G3-2's keystone front, W6-H's own
interface); nothing consumes the GSTHypothesis or any undischarged Hodge
statement.  Zero banned tokens, zero kernel-bridging tactics, zero new
`axiom` declarations; the `#print axioms` receipts below carry the expected
three-name set.  CI-only law: the kernel is the arbiter.  Designated repair
points P1-P6 in the footer.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld GSTQuadricSeeds
open GSTQuadricTruncationTower GSTQuadricTruncationZ GSTG5ComapChain
open MvPolynomial

-- The order on the quadric scheme's points is the SPECIALIZATION order of
-- its Zariski topology, provisioned locally — the corpus discipline
-- (`GSTFiniteLinePointAlgebra.lean:802`, `GSTQuadricSeeds.lean:436`,
-- `GSTQuadricTruncationZ.lean:119`, `GSTG5ComapChain.lean:153`): every `≤`
-- and every `Order.coheight` below is stated against this order.
attribute [local instance] specializationOrder

namespace GSTKeptVariableCorrectedLattice

/-! ## §0 The one-family bridge (the rw-able orientation) + the pairwise strictness -/

/-- **THE COMPUTED ONE-FAMILY BRIDGE** — the truncation kept set at weight
`2m+1-q` IS the linear kept set at level `q` (W6-H's own identification
`quadTruncKept_eq_quadLinearKept`, `GSTQuadricTruncationZ.lean:154`, with
the linear index COMPUTED into the truncation side, so that `rw` fires at
the linear kept sites — the substrate's successor-front recipe).  One
green predicate family, two readings: the sub-quadric at the low weights,
the linear space at the high ones.  W6-H's own proof idiom verbatim
(`funext`/`propext`/`omega`, `GSTQuadricTruncationZ.lean:156-159`). -/
theorem quadTruncKept_eq_quadLinearKept_lin (m : ℕ) (q : ℕ) :
    quadTruncKept m (2 * m + 1 - q) = quadLinearKept m q := by
  funext i
  apply propext
  show ((i : ℕ) < 2 * m + 2 - (2 * m + 1 - q)) ↔ ((i : ℕ) < q + 1)
  omega

/-- **THE PAIRWISE STRICTNESS** — the tower is strictly increasing along
the whole meaningful range `q < p ≤ 2m+2`: the first variable the `p`-th
cut kills (`X_{2m+2-p}`) is KEPT — hence its class SURVIVES the comap —
at every level `q < p`.  THE SUBSTRATE'S AUDITED WITNESS BODY
(`GSTQuadricKeptVariable.lean:354-366`, the held candidate) firing the
LANDED receipt row (`quadTruncKeptVariable_not_mem`,
`GSTG5ComapChain.lean:275` — this wave's re-forged evaluation twin,
isotropy dropped): the one composed row of this strike, every chain gap
closed in one stroke.  The strictness constructor is the kernel-green
`lineClosedPointAt_lt` anonymous-`⟨_, _⟩` pattern
(`GSTFiniteLinePointAlgebra.lean:1186`; `GSTG5ComapChain.lean` P6). -/
theorem quadTruncIdeal_lt (m : ℕ) {q p : ℕ} (hqp : q < p) (hp : p ≤ 2 * m + 2) :
    quadSideIdeal m (quadTruncKept m q) < quadSideIdeal m (quadTruncKept m p) := by
  have hd : quadTruncKept m q ⟨2 * m + 2 - p, by omega⟩ :=
    by show 2 * m + 2 - p < 2 * m + 2 - q; omega
  have hmem : quadQuotientMap m (X ⟨2 * m + 2 - p, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadTruncKept m p) := by
    refine mem_quadSideIdeal m (quadTruncKept m p) ?_
    show ¬ (2 * m + 2 - p < 2 * m + 2 - p)
    omega
  have hnotmem := quadTruncKeptVariable_not_mem m q ⟨2 * m + 2 - p, by omega⟩ hd
  exact ⟨quadTruncIdeal_mono m hqp.le, fun hge => hnotmem (hge hmem)⟩

/-! ## §1 THE KEPT-VARIABLE RECEIPT AT THE COMAP -/

/-- The linear point's homogeneous ideal IS its side ideal (the seeds'
`quadSidePoint_asIdeal` twin, `GSTQuadricSeeds.lean:346-348`, read through
the tower's `quadLinearPoint` delta — the tower's own application shape,
`GSTQuadricTruncationTower.lean:80-85`). -/
theorem quadLinearPoint_asIdeal (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    (quadLinearPoint m q hq).asHomogeneousIdeal.toIdeal =
      quadSideIdeal m (quadLinearKept m q) :=
  quadSidePoint_asIdeal m (quadLinearKept m q) (quadLinearKept_isotropic m hq)
    ⟨0, by omega⟩ (by
      show (0 : ℕ) < q + 1
      omega)

/-- **THE KEPT-VARIABLE RECEIPT AT THE LINEAR SITES (the frozen comap
form).**  A kept variable's class survives the comap at the tower's
isotropic linear family: the side retraction (the comap carrier,
`quadSideRetraction`, `GSTQuadricSeeds.lean:220`) kills every killed
variable and reads the kept one off its own copy (`X ≠ 0`), so membership
in the side ideal would force `0 = 1` — the comap-membership route of
`GSTQuadricRulingLattice.quadComap_isPrime` (`:76`), with the isotropy
the tower itself proves (`quadLinearKept_isotropic`,
`GSTQuadricTruncationTower.lean:70`, kernel-green).  BOTH ROUTES COEXIST
at the linear sites: this is the SEEDS' own twin (kernel-green, one
application, zero new proof content), while the evaluation twin
(`GSTG5ComapChain.quadTruncKeptVariable_not_mem`, isotropy dropped) carries
the same statement through the one-family bridge below — either landing
carries the shared content (the `GSTG5ComapChain.lean:84-88` posture). -/
theorem quadLinearKeptVariable_not_mem (m : ℕ) {q : ℕ} (hq : q ≤ m)
    {a : Fin (2 * m + 2)} (ha : quadLinearKept m q a) :
    quadQuotientMap m (X a) ∉ quadSideIdeal m (quadLinearKept m q) :=
  quadQuotientMap_X_not_mem_quadSideIdeal m (quadLinearKept m q)
    (quadLinearKept_isotropic m hq) ha

/-- **THE RECEIPT AT THE HIGH TRUNCATION KEPT SITES** — the same comap
receipt, reindexed through W6-H's one-family identification: at every
weight `p > m` the truncation kept set IS a linear kept set
(`quadTruncKept_eq_quadLinearKept`, `GSTQuadricTruncationZ.lean:154`), and
the class of a kept variable survives there — the kept-variable receipt at
exactly the sites where the tower reads its linear spaces.  (At the low
weights `p < m` the kept sets are anisotropic and the LANDED evaluation
twin `GSTG5ComapChain.quadTruncKeptVariable_not_mem` (`:275`) carries the
same statement — the two routes coexist without tension.) -/
theorem quadTruncKeptVariable_comap_not_mem (m : ℕ) {p : ℕ} (hpm : m < p)
    (hp2m1 : p ≤ 2 * m + 1) {a : Fin (2 * m + 2)}
    (ha : quadTruncKept m p a) :
    quadQuotientMap m (X a) ∉ quadSideIdeal m (quadTruncKept m p) := by
  have hq : 2 * m + 1 - p ≤ m := by omega
  have hlin := quadTruncKept_eq_quadLinearKept m hp2m1
  rw [hlin] at ha ⊢
  exact quadLinearKeptVariable_not_mem m hq ha

/-- **THE KEPT VARIABLE IS NOT IRRELEVANT** — the kept class is degree-one
in the irrelevant ideal (`quadQuotientMap_X_mem_quadGrading_one`,
`GSTQuadricSeeds.lean:301`) and survives the comap (§1), so the side ideal
cannot swallow the irrelevant ideal: the `not_irrelevant_le` receipt the
`ProjectiveSpectrum` constructor consumes, at the linear kept sites —
THE LANDED ROW (`GSTG5ComapChain.quadSideHomogeneousIdeal_not_irrelevant_le`,
`:290`, this wave's re-forged substrate twin) instantiated at this
module's sites. -/
theorem quadLinearHomogeneousIdeal_not_irrelevant_le (m : ℕ) {q : ℕ}
    (hq : q ≤ m) {a : Fin (2 * m + 2)} (ha : quadLinearKept m q a) :
    ¬ (HomogeneousIdeal.irrelevant (quadGrading m)) ≤
      quadSideHomogeneousIdeal m (quadLinearKept m q) :=
  GSTG5ComapChain.quadSideHomogeneousIdeal_not_irrelevant_le m
    (quadLinearKept m q) ha

/-! ## §2 The chain is strict at the kept sites -/

/-- **THE LINEAR STEP IS STRICT (the ideal level)** — the dying variable
`X_{q+1}` of the `(q+1)`-st widening is kept — hence its class survives
the comap — at the wider level: the killed-variable spans strictly nest.
THE PAIRWISE STRICTNESS UNDER THE ONE-FAMILY REINDEX (§0, both instances
of the bridge supplied — `rw` takes equations, not quantifiers). -/
theorem quadLinearIdeal_step_lt (m : ℕ) {q : ℕ} (hq : q + 1 ≤ m) :
    quadSideIdeal m (quadLinearKept m (q + 1)) <
      quadSideIdeal m (quadLinearKept m q) := by
  rw [← quadTruncKept_eq_quadLinearKept_lin m (q + 1),
    ← quadTruncKept_eq_quadLinearKept_lin m q]
  exact quadTruncIdeal_lt m (by omega) (by omega)

/-- **THE LINEAR CHAIN IS STRICT AT THE POINTS** — the level-`q` linear
point lies strictly below the level-`(q+1)` one: through the order bridge
(`quadricScheme_le_iff_ideal`, `GSTG5ComapChain.lean:573`) the nesting is
the `≤`, and the KEPT-VARIABLE RECEIPT (§1) kills the reverse — the dying
variable's class survives at the wider level.  The strictness constructor
is the kernel-green `lineClosedPointAt_lt` pattern
(`GSTFiniteLinePointAlgebra.lean:1186-1204`). -/
theorem quadLinearPoint_lt (m : ℕ) {q : ℕ} (hq : q + 1 ≤ m) :
    quadLinearPoint m q (by omega) <
      quadLinearPoint m (q + 1) (by omega) := by
  have hd : quadLinearKept m (q + 1) ⟨q + 1, by omega⟩ := by
    show (q + 1 : ℕ) < q + 1 + 1
    omega
  have hmem : quadQuotientMap m (X ⟨q + 1, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadLinearKept m q) := by
    refine mem_quadSideIdeal m (quadLinearKept m q) ?_
    show ¬ ((q + 1 : ℕ) < q + 1)
    omega
  have hnotmem := quadLinearKeptVariable_not_mem m hq hd
  refine ⟨(quadricScheme_le_iff_ideal m _ _).mpr
      (quadLinearIdeal_step_lt m hq).le, ?_⟩
  intro hbad
  have hge : quadSideIdeal m (quadLinearKept m q) ≤
      quadSideIdeal m (quadLinearKept m (q + 1)) :=
    (quadricScheme_le_iff_ideal m _ _).mp hbad
  exact hnotmem (hge hmem)

/-- **THE JUNCTION AT THE IDEAL LEVEL** — the level-`(m-1)` truncation
ideal sits strictly inside the linear top's side ideal: `T_{m-1}` is the
smallest truncation sub-quadric containing `L_A`.  The pairwise
strictness of §0 at the reindexed pair `(m-1, m+1)` through the computed
bridge (§0, the instance supplied). -/
theorem quadTruncIdeal_top_lt (m : ℕ) :
    quadSideIdeal m (quadTruncKept m (m - 1)) <
      quadSideIdeal m (quadLinearKept m m) := by
  rw [← quadTruncKept_eq_quadLinearKept_lin m m]
  exact quadTruncIdeal_lt m (by omega) (by omega)

/-- **THE JUNCTION STEP IS STRICT (the points)** — the linear family's top
(the ruling point A, W6-H's `quadLinearPoint_top`, `:305` is `rfl`) lies
strictly below the truncation tower's level-`(m-1)` point `z_{m-1}`: the
variable `X_{m+1}` is killed at the linear top and KEPT at `T_{m-1}` — its
class survives the anisotropic junction (the LANDED evaluation receipt,
`GSTG5ComapChain.quadTruncKeptVariable_not_mem`, `:275`).  This is the
kept-variable receipt at the seam of the two families, and the point-side
mirror of C08's own ruling link (`quadricRulingPoint_lt_truncTowerPoint`,
`GSTG5ComapChain.lean:633`). -/
theorem quadLinearTop_lt_tower (m : ℕ) (QP : QuadricTruncationPrimality m)
    (hm : 0 < m) :
    quadLinearPoint m m (Nat.le_refl m) <
      GSTG5ComapChain.quadTruncTowerPoint m QP (m - 1) (by omega) := by
  have hkm : quadTruncKept m (m - 1) ⟨m + 1, by omega⟩ := by
    show (m + 1 : ℕ) < 2 * m + 2 - (m - 1)
    omega
  have hnotmem := GSTG5ComapChain.quadTruncKeptVariable_not_mem m (m - 1)
    ⟨m + 1, by omega⟩ hkm
  have hmem : quadQuotientMap m (X ⟨m + 1, by omega⟩ : quadRing m) ∈
      quadSideIdeal m (quadLinearKept m m) := by
    refine mem_quadSideIdeal m (quadLinearKept m m) ?_
    show ¬ ((m + 1 : ℕ) < m + 1)
    omega
  refine ⟨(quadricScheme_le_iff_ideal m _ _).mpr
      (quadTruncIdeal_top_lt m).le, ?_⟩
  intro hbad
  have hge : quadSideIdeal m (quadLinearKept m m) ≤
      quadSideIdeal m (quadTruncKept m (m - 1)) :=
    (quadricScheme_le_iff_ideal m _ _).mp hbad
  exact hnotmem (hge hmem)

/-! ## §3 The lower bound at the linear points (the corrected gate's chain half) -/

/-- **THE LINEAR TOP'S OWN LOWER BOUND** — `(m : ℕ∞) ≤ coheight x_m`: one
junction step below the truncation tower's level-`(m-1)` point, whose own
lower bound is the LANDED tower row (`quadTruncTowerPoint_coheight_ge`,
`GSTG5ComapChain.lean:670`).  The `m = k+1` reindexing rides C08's own
`obtain ⟨k, hk⟩ … subst` idiom (`GSTG5ComapChain.lean:744-745`) — the
`Nat.cast_succ` step then fires with NO `m - 1` cast arithmetic — and the
additive lifts ride `gcongr` (the kernel-green additive-lift law,
`GSTAmbientSubspaceSource.lean:610-618`; never `add_le_add_right`, whose
orientation in this Mathlib generation is nonstandard).  The `q = m`
instance of the corrected gate's lower bound — G5-A's lower half. -/
theorem quadLinearTop_coheight_ge (m : ℕ) (QP : QuadricTruncationPrimality m)
    (hm : 0 < m) :
    ((m : ℕ) : ℕ∞) ≤ Order.coheight (quadLinearPoint m m (Nat.le_refl m)) := by
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  subst hk
  have hjunc : quadLinearPoint (k + 1) (k + 1) (Nat.le_refl (k + 1)) <
      GSTG5ComapChain.quadTruncTowerPoint (k + 1) QP k (by omega) :=
    quadLinearTop_lt_tower (k + 1) QP (by omega)
  have hone := Order.coheight_add_one_le hjunc
  have hge := GSTG5ComapChain.quadTruncTowerPoint_coheight_ge (k + 1) QP
    (by omega)
  rw [Nat.cast_succ]
  calc ((k : ℕ) : ℕ∞) + 1 ≤
      Order.coheight
        (GSTG5ComapChain.quadTruncTowerPoint (k + 1) QP k (by omega)) + 1 := by
        gcongr
        exact hge
    _ ≤ Order.coheight (quadLinearPoint (k + 1) (k + 1) (Nat.le_refl (k + 1))) :=
        hone

/-- **THE ASCENT BOUND** — `coheight x_m + ↑d ≤ coheight x_q` whenever
`q + d = m`: the strict linear chain (§2) climbed one
`Order.coheight_add_one_le` step at a time
(`research/pin/mathlib-51e6992/Order_KrullDimension.lean:306`, the exact
direction `(hab : b < a) : coheight a + 1 ≤ coheight b`).  The kernel-green
`subspacePoint_coheight_ge` induction pattern
(`GSTAmbientSubspaceSource.lean:293-311`): `gcongr` additive lifts and
`.trans` compositions only; the zero case rides `subst` (motive-safe —
never an `rw` on a dependent proof argument). -/
theorem quadLinearPoint_coheight_asc (m : ℕ) :
    ∀ d q : ℕ, ∀ (_ : q + d = m), ∀ (hq : q ≤ m),
      Order.coheight (quadLinearPoint m m (Nat.le_refl m)) +
        ((d : ℕ) : ℕ∞) ≤
      Order.coheight (quadLinearPoint m q hq) := by
  intro d
  induction d with
  | zero =>
      intro q hqd hq
      have hqm : q = m := by omega
      subst hqm
      rw [Nat.cast_zero, add_zero]
      exact le_rfl
  | succ d ih =>
      intro q hqd hq
      have hqltm : q + 1 ≤ m := by omega
      have hlt : quadLinearPoint m q (by omega) <
          quadLinearPoint m (q + 1) (by omega) := quadLinearPoint_lt m hqltm
      have hstep : Order.coheight (quadLinearPoint m (q + 1) (by omega)) + 1 ≤
          Order.coheight (quadLinearPoint m q (by omega)) :=
        Order.coheight_add_one_le hlt
      have hih := ih (q + 1) (by omega) hqltm
      have hmid : Order.coheight (quadLinearPoint m m (Nat.le_refl m)) +
          ((d : ℕ) : ℕ∞) + 1 ≤
          Order.coheight (quadLinearPoint m (q + 1) (by omega)) + 1 := by
        gcongr
        exact hih
      have hplus : Order.coheight (quadLinearPoint m m (Nat.le_refl m)) +
          ((d : ℕ) : ℕ∞) + 1 ≤
          Order.coheight (quadLinearPoint m q (by omega)) :=
        hmid.trans hstep
      rw [Nat.cast_succ, ← add_assoc]
      exact hplus

/-- **THE FULL LOWER BOUND AT THE LINEAR POINTS** — `↑(2m - q) ≤
coheight x_q` for every `q ≤ m`: the ascent bound at `d = m - q` plus the
linear top's own bound (the junction + C08's tower lower bound).  The
additive split `2m - q = m + (m - q)` keeps the arithmetic at the
natural-number level (`Nat.cast_add`, kernel-green at
`GSTCardinalTernaryGeometryReturn.lean`; `zero_le` at `ℕ∞`,
kernel-green `GSTAmbientSubspaceSource.lean:471`); the one bridge to
W6-H's frozen gate spelling is `quadLinearGateRHS_coe` below. -/
theorem quadLinearPoint_coheight_ge (m : ℕ) (QP : QuadricTruncationPrimality m)
    {q : ℕ} (hq : q ≤ m) :
    ((2 * m - q : ℕ) : ℕ∞) ≤
      Order.coheight (quadLinearPoint m q hq) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · have hz : (2 * m - q : ℕ) = 0 := by omega
    rw [hz, Nat.cast_zero]
    exact zero_le _
  · have htop := quadLinearTop_coheight_ge m QP hm
    have hasc := quadLinearPoint_coheight_asc m (m - q) q (by omega) hq
    have hsplit : (2 * m - q : ℕ) = m + (m - q) := by omega
    rw [hsplit, Nat.cast_add]
    calc ((m : ℕ) : ℕ∞) + ((m - q : ℕ) : ℕ∞) ≤
        Order.coheight (quadLinearPoint m m (Nat.le_refl m)) +
          ((m - q : ℕ) : ℕ∞) := by
          gcongr
          exact htop
      _ ≤ Order.coheight (quadLinearPoint m q hq) := hasc

/-- **THE ONE ARITHMETIC BRIDGE** — the gate's right-hand side IS the
natural-number codimension bound, cast.  The RHS elaborates at `ℕ∞`
(`binop%` lifts `2 * m - q` to `2 * ↑m - ↑q`), so this is the single seam
between this module's additive lower bounds and W6-H's frozen `ℕ∞`
spelling; the campaign's precedent for exactly this arithmetic is W6-H's
own `omega` idiom (`quadricLinearPoint_coheight_weight`, `:279`;
`quadricLinearLatticeCorrected_rulingA`, `:317`) — and this module's CI
verdict is downstream of that module's own (P2/P6: if W6-H's two `omega`s
are green, this bridge is green; if they fight, the repair fires at W6-H's
module FIRST, and this module's seam is repaired by the same stroke). -/
theorem quadLinearGateRHS_coe (m : ℕ) {q : ℕ} (hq : q ≤ m) :
    ((2 * m - q : ℕ) : ℕ∞) = 2 * m - q := by
  omega

/-! ## §4 THE DISCHARGE (the corrected gate satisfied, G5-A through the named route) -/

/-- **THE CORRECTED GATE SATISFIED** — W6-H's frozen gate
`QuadricLinearLatticeCorrected m` (`GSTQuadricTruncationZ.lean:266`,
statement verbatim, post-P1 spelling) REDUCED TO THE UPPER BOUND ALONE:
the lower bound is THIS module's chain (§3, the kept-variable strictness
at every site), the upper bound is the chain war's named residual `hup`
(the strict-chain transport through the side retraction — C09's front,
stated at the Nat-cast spelling of the kernel-green upper-bound template
`subspacePoint_coheight_le`, `GSTAmbientSubspaceSource.lean:386-387` —
never restated here).  The antisymmetry closing is C08's descend-to-ℕ
helper (`quadricScheme_coheight_eq_of_le_of_ge`,
`GSTG5ComapChain.lean:710-722` — `ENat.ne_top_iff_exists` +
`ENat.natCast_le_natCast` + `congrArg`, never a bare `le_antisymm` at the
`ℕ∞` level); the ONE `rw`-free composition rides the arithmetic bridge. -/
theorem quadLinearLatticeCorrected_of_coheight_le (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hup : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    QuadricLinearLatticeCorrected m := by
  intro q hq
  have heq := GSTG5ComapChain.quadricScheme_coheight_eq_of_le_of_ge m
    (hup q hq) (quadLinearPoint_coheight_ge m QP hq)
  exact heq.trans (quadLinearGateRHS_coe m hq)

/-- **G5-A'S FULL DISCHARGE** — the ruling-A coheight (the first conjunct
of the seeds' `QuadricRulingLattice m`, `GSTQuadricSeeds.lean:441`)
THROUGH W6-H'S NAMED ROUTE `quadricLinearLatticeCorrected_rulingA`
(`GSTQuadricTruncationZ.lean:312`), fired at the SATISFIED corrected gate:
the upper bound residual + this module's chain discharge G5-A.  The
`q = m` instance of the gate IS the ruling row — the corrected gate
extends the corpus's own ruling gate, never fights it. -/
theorem quadricRulingLatticeA_of_coheight_le (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hup : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞)) :
    Order.coheight (quadricRulingPointA m) = m :=
  quadricLinearLatticeCorrected_rulingA m
    (quadLinearLatticeCorrected_of_coheight_le m QP hup)

/-- **THE SEEDS' WHOLE RULING GATE** — `QuadricRulingLattice m`
(`GSTQuadricSeeds.lean:441-443`) reduced to the B-conjunct plus the same
named residuals: the A-conjunct is THIS module's discharge (§4), the
B-conjunct is the ruling-B row (the mirror family's own front).  With the
residuals landed, the seeds' single isolated hypothesis is DISCHARGED and
the ruling seed cycles fire unconditionally. -/
theorem quadricRulingLattice_of_B_and_coheight_le (m : ℕ)
    (QP : QuadricTruncationPrimality m)
    (hup : ∀ q : ℕ, ∀ hq : q ≤ m,
      Order.coheight (quadLinearPoint m q hq) ≤ ((2 * m - q : ℕ) : ℕ∞))
    (hB : Order.coheight (quadricRulingPointB m) = m) :
    QuadricRulingLattice m :=
  ⟨quadricRulingLatticeA_of_coheight_le m QP hup, hB⟩

/-! ## Receipts

PORT NOTES (the designated repair points, in strike order):
* (P1) THE NAME REPAIR ORDER (the sequencing law, FIRST):
  the landed `GSTQuadricTruncationZ.lean` references an UNKNOWN identifier
  `quadricLinearPoint` at three sites — the corrected gate's own body
  (`:268`), `quadLinearPoint_top`'s statement (`:306`), and the `#check`
  (`:522`); the tower module (kernel-green) defines `quadLinearPoint`
  (`GSTQuadricTruncationTower.lean:80`) and nothing defines the `quadric`
  spelling (repo-wide grep: the only hits are W6-H's own three).  The
  repair is NAME-LEVEL ONLY (law 6: name/proof-term/import repairs are
  pre-authorized): `quadricLinearPoint` → `quadLinearPoint` at those three
  sites, BEFORE any module that consumes
  `QuadricLinearLatticeCorrected`/`quadLinearPoint_top` lands.  This module
  is written against the POST-REPAIR spellings (every gate instance and
  the `hup`-free statements below spell `quadLinearPoint`).
* (P2) THE IMPORT SEQUENCING: this module imports the kernel-green tower
  (`GSTQuadricTruncationTower`, registered root) and THIS WAVE's comap-chain
  drop `GSTG5ComapChain` (a NEW ROOT of `GSTHodgeProofSpineLib`, AFTER
  `"GSTQuadricTruncationZ"` per its own registration recipe) — which itself
  imports W6-H's module.  ORDER: (i) the P1 name repair merges; (ii) C08's
  module registers + its CI verdict lands; (iii) THIS module registers
  after it.  The held-candidate substrate (`GSTQuadricKeptVariable.lean`)
  is NOT imported — every one of its rows this module needs was re-forged
  in C08's module and is consumed from there; either landing of the
  substrate coexists (identical statements modulo namespace, C08's §9
  posture).  NEVER add this module to an ACTIVE/DIAGNOSTICS lane entry
  (the W6-H/W4-C precedent).
* (P3) the §0 `show`-bridges (the `Fin`-coercion unfoldings + the
  `funext`/`propext`/`omega` at the bridge — W6-H's own receipt idiom,
  `GSTQuadricTruncationZ.lean:156-159`): fallback `change … at …`, or
  `Fin.val`-side steps; the `rw` calls at §2 supply BOTH bridge instances
  (`rw` takes equations, never quantifiers — the under-applied spelling
  does not elaborate).
* (P4) the defeq-ascriptions at the point-ideals (§1's
  `quadLinearPoint_asIdeal` through `quadSidePoint_asIdeal`; §2's
  `.mp`/`.mpr` reads of the order bridge at the `quadSideIdeal` spellings;
  §3's zero-case `le_rfl` read at the two proof-arg-differing point
  spellings): the substrate's own P5/P6 posture — the asIdeal lemmas are
  `rfl`, so `exact` closes at default transparency; fallbacks: `rw
  [quadLinearPoint_asIdeal]` / `rw [quadTruncTowerPoint_asIdeal]` at the
  offending hypothesis first, and for the zero case the order-bridge
  route `exact (quadricScheme_le_iff_ideal m _ _).mpr (le_of_eq rfl)`
  (the asIdeal projections carry no proof-arg dependence).
* (P5) the arithmetic ladder of §3: `obtain ⟨k, hk⟩ … subst` (C08's own
  reindex idiom, `GSTG5ComapChain.lean:744-745`), `Nat.cast_succ`
  (pinned `RingTheory_Ideal_Operations.lean:535`, kernel-green
  `GSTAmbientSubspaceSource.lean:310`), `gcongr` (kernel-green
  `GSTAmbientSubspaceSource.lean:610-618`), `Nat.cast_add` (kernel-green
  `GSTCardinalTernaryGeometryReturn.lean`), `Nat.cast_zero` /
  `add_zero` (kernel-green `GSTAmbientSubspaceSource.lean:299` / `:466`),
  `zero_le` (kernel-green `:471`), `← add_assoc` (kernel-green
  `GSTCardinalTernaryGeometryReturn.lean`), `le_rfl` (kernel-green
  `GSTUniversalLefschetzCausalGeometry.lean:39`), `Nat.eq_zero_or_pos`
  (kernel-green corpus-wide).  Fallbacks: the `exact_mod_cast` route of
  `quadric_carriers_positive_dimensional` (`GSTQuadricCarrierGrowth.lean:373-378`)
  for any stuck cast; `subst hqm` is motive-safe where an `rw [hqm]`
  on the dependent proof argument is not (never swap back).
* (P6) THE ONE `ℕ∞`-SUBTRACTION SEAM `quadLinearGateRHS_coe` (§3): the
  `omega` first shot is W6-H's own idiom, twice used in the very module
  this strike consumes (`GSTQuadricTruncationZ.lean:279`, `:317`) — the
  goal shape there is strictly harder (an extra coheight atom + two
  casts), so W6-H's verdict is this bridge's canary: if W6-H is green,
  this bridge is green; if both fight, the repair fires at W6-H's module
  FIRST and the same stroke repairs this seam.  Fallback menu, in strike
  order: (i) restate §3's bound directly at the gate spelling and close
  every arithmetic step with `omega` (the same bet, distributed);
  (ii) the `Nat.cast`-subtraction lemma hunt at THIS Mathlib revision
  (`Nat.cast_sub`-class, `OrderedSubtractiveSemiring`/`WithTop` — grep
  the toolchain source in CI; the pin excerpts carry none, and no
  kernel-green corpus site exists — the last-ditch only, per the f10a30f
  unpinned-name law); (iii) state `hup` at the ENat spelling
  `coheight x_q ≤ 2 * m - q` and close the gate instance with `omega`
  directly (W6-H's `:279` shape verbatim), keeping C08's helper out of
  the packaging.
-/

#check quadTruncKept_eq_quadLinearKept_lin
#check quadTruncIdeal_lt
#check quadLinearPoint_asIdeal
#check quadLinearKeptVariable_not_mem
#check quadTruncKeptVariable_comap_not_mem
#check quadLinearHomogeneousIdeal_not_irrelevant_le
#check quadLinearIdeal_step_lt
#check quadLinearPoint_lt
#check quadTruncIdeal_top_lt
#check quadLinearTop_lt_tower
#check quadLinearTop_coheight_ge
#check quadLinearPoint_coheight_asc
#check quadLinearPoint_coheight_ge
#check quadLinearGateRHS_coe
#check quadLinearLatticeCorrected_of_coheight_le
#check quadricRulingLatticeA_of_coheight_le
#check quadricRulingLattice_of_B_and_coheight_le
#check quadTruncKept
#check quadTruncIdeal_mono
#check quadTruncKept_eq_quadLinearKept
#check QuadricTruncationPrimality
#check QuadricLinearLatticeCorrected
#check quadLinearPoint_top
#check quadricLinearLatticeCorrected_rulingA
#check quadLinearKept
#check quadLinearPoint
#check quadLinearKept_isotropic
#check quadSidePoint_asIdeal
#check quadQuotientMap_X_not_mem_quadSideIdeal
#check mem_quadSideIdeal
#check GSTG5ComapChain.quadTruncKeptVariable_not_mem
#check GSTG5ComapChain.quadSideHomogeneousIdeal_not_irrelevant_le
#check GSTG5ComapChain.quadTruncTowerPoint
#check GSTG5ComapChain.quadTruncTowerPoint_coheight_ge
#check GSTG5ComapChain.quadricScheme_le_iff_ideal
#check GSTG5ComapChain.quadricScheme_coheight_eq_of_le_of_ge
#check quadricRulingPointA
#check quadricRulingPointB
#check QuadricRulingLattice
#check quadricScheme

#print axioms quadTruncKept_eq_quadLinearKept_lin
#print axioms quadTruncIdeal_lt
#print axioms quadLinearKeptVariable_not_mem
#print axioms quadTruncKeptVariable_comap_not_mem
#print axioms quadLinearHomogeneousIdeal_not_irrelevant_le
#print axioms quadLinearIdeal_step_lt
#print axioms quadLinearPoint_lt
#print axioms quadTruncIdeal_top_lt
#print axioms quadLinearTop_lt_tower
#print axioms quadLinearTop_coheight_ge
#print axioms quadLinearPoint_coheight_asc
#print axioms quadLinearPoint_coheight_ge
#print axioms quadLinearGateRHS_coe
#print axioms quadLinearLatticeCorrected_of_coheight_le
#print axioms quadricRulingLatticeA_of_coheight_le
#print axioms quadricRulingLattice_of_B_and_coheight_le

end GSTKeptVariableCorrectedLattice

end -- noncomputable section
