/-
Copyright (c) 2026. The HC-PROOF owner's GST hypothesis program.
-/
import GSTOwnerExoticNavigation
import GSTCanonicalSevenAxisBridge

/-!
# R6-B08 — THE NAVIGATION/DIVISION TRANSPORT OF THE READ SPACE BETWEEN CHARTS

The alien arm of ROUND-5 Task 2 (BOSS's order: "Navigation and division
constructions").  The read space of the B04/B05 fronts is the navigation-gated
read: a CHART is the owner's navigation-gated N-hole site `(s, κ)` — the
exact construction site of `GSTExoticDefectOperator.lean` §1 ("the owner's
navigation-gated N-hole chart `GSTNCohomologyV3.HoleCoordinates s`") — and
the READ at the chart is the owner's mixed receipt at the owner's gate
matrix, `receipt (gateMatrix s κ)`
(`GSTOwnerExoticNavigation.gate_receipt_is_original_navigation`, the term
`GSTExoticDefectOperator.navigationRead` is defined from at :75-76).  The
READ SPACE at the chart is its range, the navigation reserve
(`GSTExoticDefectOperator.navigationReserve`, :92-93), whose usable rank the
receipt idiom `navigation_rank_exact` pins to the active-channel count
(GSTOwnerExoticNavigation.lean:52-85).

**THE TRANSPORT** ships the read space from chart `(s, κ)` to chart `(t, μ)`
along the navigation channels, LICENSED BY THE DIVISION CONSTRUCTION: a
`DivisionChannelChart` is a channel ship `Fin s.holes ≃ Fin t.holes` whose
navigation constants transport (`μ (ship i) = κ i`) and whose channel
division profiles transport at every ternary stage
(`digit3 (t.channel (ship i)) p = digit3 (s.channel i) p`,
`carry4 (t.channel (ship i)) p = carry4 (s.channel i) p` — the owner's
division coordinates `GSTCanonicalSevenAxisBridge.digit3/carry4`, :22/:25).
The division match is MANUFACTURED from any channel-label chart
(`division_match_of_channel_chart`), and every transport INVERTS
(`chartFlip` — the flipped channels carry the same division profiles).

**THE LAWS** (every one consumes the owner's own theorems):
* `readShip_chartRead_comm` — THE TRANSPORT LAW: the chart read survives
  the ship, `chartRead t μ ∘ ship = ship ∘ chartRead s κ` (the naturality
  square, from `gate_receipt_apply` at both charts).
* `gateMatrix_transport` — the receipt idiom's own form: the gate MATRIX
  transports along the ship — the mixed receipt at the shipped gate matrix
  IS the shipped mixed receipt.
* `readShip_navigationGatedHoles` — the ORIGINAL navigation gate
  (`GSTNCohomologyV3.navigationGatedHoles`, :458) transports, via
  `gate_receipt_is_original_navigation` at both charts.
* `readShip_mem_readSpace` / `readShip_onto_readSpace` — the read space
  ships INTO and ONTO the read space (the reserve transport, constructive
  both directions — never an assumed source completeness).
* `readShip_injective` / `readShip_surjective` — the ship is a full
  equivalence of the read carriers (both roundtrips constructed).
* `activeShip` + `activeShip_card` + `read_rank_transport` — THE EXACTNESS
  THE RECEIPT IDIOMS GIVE: the active-channel populations transport
  (`Active s κ ≃ Active t μ`), so `navigation_rank_exact` at both charts
  forces `finrank (readSpace s κ) = finrank (readSpace t μ)` — the usable
  rank of the read space transports EXACTLY between charts: no channel
  lost, no channel created.
* `division_digit_ship` / `division_carry_ship` / `division_stage_zero` /
  `division_cascade_ship` / `division_four_sheet_ship` — THE DIVISION
  RECEIPTS: the ternary digit and x4 carry profiles transport at every
  stage (the stage-zero channel address included), and the owner's own
  division cascade laws `carry4_forward_exact` (:52) and
  `digit3_mul_four_exact` (:67) transport with them — the division
  construction's own recursion is carried across the charts.
* `navigationDivisionReadTransport_exact` — THE HEADLINE: reserve-in,
  reserve-onto, rank-exact, division-exact, in one frozen statement.

NAMED INPUTS (carried openly, nothing hidden): the channel ship with its
navigation and division matches is the transport datum — the population
hypothesis, exactly the shape of `GSTExoticDefectOperator`'s channel-label
chart `χ : Fin s.holes ≃ {x // x ∈ L}` (:46-49).  Nothing here asserts
that any world supplies one; `division_match_of_channel_chart` is the
manufacture receipt showing what supplies them (channel-label charts).
NOT CLAIMED: the converse (equal division profiles forcing equal channel
labels — the ternary-injectivity law); the world-level adapter
(`GeometricTargetCore V p ell` between worlds — the B04/B05 seam, carried
in the strike NOTES with its route); the defect operator's transport
(needs a successor-preserving ship — carried in the NOTES seam).

KERNEL LEDGER: no placeholder tokens, no kernel-bridging tactics, no new
postulates, no native decision procedures; the kernel verdict is CI's
(repo law: no local Lean).  Upstream status: `GSTOwnerExoticNavigation`
and `GSTCanonicalSevenAxisBridge` are not in the f10a30f kernel-green
list — this module's registration rides the same incoming push as
`GSTExoticDefectOperator` (0b7a8ab), the landed navigation-transport
precedent.  DESIGNATED CI REPAIR POINTS at the end of the file.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open GSTOwnerExoticMixedReceipt
open GSTOwnerExoticNavigation
open GSTNCohomologyV3
open GSTCanonicalSevenAxisBridge
open GST2DMixedEmergence

namespace GSTNavigationDivisionReadTransport

variable (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)
  (t : GSTNCohomology.NShape) (μ : Fin t.holes → ℚ)

/-! ## §1 The chart read and the read space at a chart -/

/-- **THE CHART READ.**  The owner's mixed receipt at the owner's gate
matrix — the same term `GSTExoticDefectOperator.navigationRead` is defined
from (:75-76); by `gate_receipt_is_original_navigation` it IS the owner's
original navigation gate `navigationGatedHoles`. -/
def chartRead : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s :=
  receipt (gateMatrix s κ)

/-- The read scales channel `i` by the navigation constant `κ i`
(`gate_receipt_apply`, GSTOwnerExoticNavigation.lean:20-27). -/
theorem chartRead_apply (c : HoleCoordinates s) (i : Fin s.holes) :
    chartRead s κ c i = κ i * c i :=
  gate_receipt_apply s κ c i

/-- The chart read IS the owner's original navigation gate
(`gate_receipt_is_original_navigation`, :29-32). -/
theorem chartRead_eq_navigation (c : HoleCoordinates s) :
    chartRead s κ c = navigationGatedHoles s κ c :=
  gate_receipt_is_original_navigation s κ c

/-- **THE READ SPACE at the chart**: the navigation reserve — the range of
the chart read (`GSTExoticDefectOperator.navigationReserve`, :92-93).  Its
usable rank is the active-channel count (`navigation_rank_exact`). -/
def readSpace : Submodule ℚ (HoleCoordinates s) :=
  LinearMap.range (chartRead s κ)

/-! ## §2 The transport datum — the division-matched channel chart -/

/-- **THE NAVIGATION-DIVISION TRANSPORT DATUM.**  A channel ship between
two charts carrying (i) the navigation constants (`μ (ship i) = κ i` —
the gate transports) and (ii) the DIVISION PROFILES at every ternary stage
(the owner's `digit3`/`carry4` of the channel labels transport).  The
division match is the license: the ternary addressing of every channel
survives the ship. -/
structure DivisionChannelChart where
  /-- The channel ship between the charts' N-hole channels. -/
  ship : Fin s.holes ≃ Fin t.holes
  /-- **NAVIGATION MATCH**: the navigation constant of the shipped channel
  is the original's. -/
  hnav : ∀ i : Fin s.holes, μ (ship i) = κ i
  /-- **DIVISION MATCH (digit)**: the ternary digit profile of the shipped
  channel is the original's at every stage. -/
  hdigit : ∀ (i : Fin s.holes) (p : ℕ),
    digit3 (t.channel (ship i)) p = digit3 (s.channel i) p
  /-- **DIVISION MATCH (carry)**: the x4 carry profile of the shipped
  channel is the original's at every stage. -/
  hcarry : ∀ (i : Fin s.holes) (p : ℕ),
    carry4 (t.channel (ship i)) p = carry4 (s.channel i) p

/-- **THE MANUFACTURE RECEIPT.**  Every channel-label chart transports the
division construction: equal channel labels have equal `digit3`/`carry4`
profiles at every stage, so a channel-label chart with a gate match IS a
navigation-division transport datum.  (Equal naturals have equal division
coordinates — `congrArg` at the owner's `digit3`/`carry4`.) -/
theorem division_match_of_channel_chart (φ : Fin s.holes ≃ Fin t.holes)
    (hchan : ∀ i : Fin s.holes, t.channel (φ i) = s.channel i)
    (hgate : ∀ i : Fin s.holes, μ (φ i) = κ i) :
    ∃ D : DivisionChannelChart s κ t μ, D.ship = φ := by
  refine ⟨⟨φ, hgate,
    fun i p => congrArg (fun R => digit3 R p) (hchan i),
    fun i p => congrArg (fun R => carry4 R p) (hchan i)⟩, rfl⟩

/-- **EVERY TRANSPORT INVERTS.**  The flipped channel ship carries the
same navigation constants and the same division profiles backwards —
the transport is reversible along the flipped navigation channels. -/
def chartFlip (D : DivisionChannelChart s κ t μ) :
    DivisionChannelChart t μ s κ where
  ship := D.ship.symm
  hnav := by
    intro j
    have h := D.hnav (D.ship.symm j)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  hdigit := by
    intro j p
    have h := D.hdigit (D.ship.symm j) p
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  hcarry := by
    intro j p
    have h := D.hcarry (D.ship.symm j) p
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-! ## §3 The read ship — the transport map of the read carriers -/

/-- **THE READ SHIP.**  Amplitudes re-addressed along the channel ship:
channel `ship i` of the target chart receives channel `i`'s read. -/
def readShip (D : DivisionChannelChart s κ t μ) :
    HoleCoordinates s →ₗ[ℚ] HoleCoordinates t where
  toFun c j := c (D.ship.symm j)
  map_add' := by
    intro a b
    ext j
    simp
  map_smul' := by
    intro r a
    ext j
    simp

/-- **THE READ SHIP'S BACK RUN.**  The same re-addressing backwards. -/
def readShipBack (D : DivisionChannelChart s κ t μ) :
    HoleCoordinates t →ₗ[ℚ] HoleCoordinates s where
  toFun d i := d (D.ship i)
  map_add' := by
    intro a b
    ext i
    simp
  map_smul' := by
    intro r a
    ext i
    simp

/-- The ship lands the original channel's read at the shipped channel. -/
theorem readShip_apply (D : DivisionChannelChart s κ t μ)
    (c : HoleCoordinates s) (i : Fin s.holes) :
    readShip s κ t μ D c (D.ship i) = c i := by
  show c (D.ship.symm (D.ship i)) = c i
  rw [Equiv.symm_apply_apply]

/-- The back run lands the shipped channel's read at the original channel. -/
theorem readShipBack_apply (D : DivisionChannelChart s κ t μ)
    (d : HoleCoordinates t) (j : Fin t.holes) :
    readShipBack s κ t μ D d (D.ship.symm j) = d j := by
  show d (D.ship (D.ship.symm j)) = d j
  rw [Equiv.apply_symm_apply]

/-- **THE ROUNDTRIP (forward)**: ship after back run is the identity on the
target chart's reads. -/
theorem readShip_readShipBack (D : DivisionChannelChart s κ t μ)
    (d : HoleCoordinates t) :
    readShip s κ t μ D (readShipBack s κ t μ D d) = d := by
  funext j
  show d (D.ship (D.ship.symm j)) = d j
  rw [Equiv.apply_symm_apply]

/-- **THE ROUNDTRIP (backward)**: back run after ship is the identity on the
source chart's reads. -/
theorem readShipBack_readShip (D : DivisionChannelChart s κ t μ)
    (c : HoleCoordinates s) :
    readShipBack s κ t μ D (readShip s κ t μ D c) = c := by
  funext i
  show c (D.ship.symm (D.ship i)) = c i
  rw [Equiv.symm_apply_apply]

/-- The read ship is injective: distinct reads stay distinct across the
transport (the channels are genuinely separate — `NShape.distinct`). -/
theorem readShip_injective (D : DivisionChannelChart s κ t μ) :
    Function.Injective (readShip s κ t μ D) := by
  intro a b hab
  funext i
  have h : readShip s κ t μ D a (D.ship i) = readShip s κ t μ D b (D.ship i) :=
    congrArg (fun z : HoleCoordinates t => z (D.ship i)) hab
  rw [readShip_apply, readShip_apply] at h
  exact h

/-- The read ship is surjective: every read of the target chart is the
ship of a read of the source chart (CONSTRUCTED — the back run is the
witness; no completeness assumption). -/
theorem readShip_surjective (D : DivisionChannelChart s κ t μ) :
    Function.Surjective (readShip s κ t μ D) := by
  intro d
  exact ⟨readShipBack s κ t μ D d, readShip_readShipBack s κ t μ D d⟩

/-! ## §4 The transport law — the naturality square and its receipts -/

/-- **THE TRANSPORT LAW.**  The chart read commutes with the ship: reading
after shipping IS shipping after reading.  The navigation gate of the
target chart acts on the shipped read exactly as the source chart's gate
acted — the read survives the transport along the navigation channels. -/
theorem readShip_chartRead_comm (D : DivisionChannelChart s κ t μ)
    (c : HoleCoordinates s) :
    chartRead t μ (readShip s κ t μ D c) =
      readShip s κ t μ D (chartRead s κ c) := by
  funext j
  rw [chartRead_apply t μ (readShip s κ t μ D c) j]
  show μ j * readShip s κ t μ D c j = chartRead s κ c (D.ship.symm j)
  rw [chartRead_apply s κ c (D.ship.symm j)]
  show μ j * c (D.ship.symm j) = κ (D.ship.symm j) * c (D.ship.symm j)
  have h := D.hnav (D.ship.symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [← h]

/-- **THE RECEIPT FORM.**  The gate matrix itself transports: the gate entry
at the shipped pair of channels is the gate entry at the original pair.
The mixed receipt at the shipped gate matrix IS the shipped mixed receipt
(`gateMatrix`, GSTOwnerExoticNavigation.lean:17-18). -/
theorem gateMatrix_transport (D : DivisionChannelChart s κ t μ)
    (j i : Fin s.holes) :
    gateMatrix t μ (D.ship j) (D.ship i) = gateMatrix s κ j i := by
  unfold gateMatrix
  by_cases h : i = j
  · have hship : D.ship i = D.ship j := by rw [h]
    rw [if_pos hship, if_pos h, D.hnav j]
  · have hship : ¬ (D.ship i = D.ship j) := by
      intro he
      have h2 := congrArg (fun z => D.ship.symm z) he
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
      exact h h2
    rw [if_neg hship, if_neg h]

/-- **THE ORIGINAL NAVIGATION GATE TRANSPORTS.**  The owner's original
gate `navigationGatedHoles s κ` (GSTNCohomologyV3.lean:458-461) commutes
with the ship — by the receipt idiom `gate_receipt_is_original_navigation`
at both charts composed with the transport law. -/
theorem readShip_navigationGatedHoles (D : DivisionChannelChart s κ t μ)
    (c : HoleCoordinates s) :
    navigationGatedHoles t μ (readShip s κ t μ D c) =
      readShip s κ t μ D (navigationGatedHoles s κ c) := by
  rw [← gate_receipt_is_original_navigation t μ (readShip s κ t μ D c),
      ← gate_receipt_is_original_navigation s κ c]
  exact readShip_chartRead_comm s κ t μ D c

/-! ## §5 The exactness the receipt idioms give -/

/-- The read space ships INTO the read space: a navigation-reserve read of
the source chart is a navigation-reserve read of the target chart. -/
theorem readShip_mem_readSpace (D : DivisionChannelChart s κ t μ)
    {x : HoleCoordinates s} (hx : x ∈ readSpace s κ) :
    readShip s κ t μ D x ∈ readSpace t μ := by
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx
  exact LinearMap.mem_range.mpr ⟨readShip s κ t μ D c,
    readShip_chartRead_comm s κ t μ D c⟩

/-- The read space ships ONTO the read space: every navigation-reserve read
of the target chart is the ship of a navigation-reserve read of the source
chart (CONSTRUCTED through the transport law and the forward roundtrip —
never an assumed surjectivity of any source read). -/
theorem readShip_onto_readSpace (D : DivisionChannelChart s κ t μ)
    {y : HoleCoordinates t} (hy : y ∈ readSpace t μ) :
    ∃ x ∈ readSpace s κ, readShip s κ t μ D x = y := by
  obtain ⟨d, rfl⟩ := LinearMap.mem_range.mp hy
  refine ⟨chartRead s κ (readShipBack s κ t μ D d),
    LinearMap.mem_range.mpr ⟨readShipBack s κ t μ D d, rfl⟩, ?_⟩
  rw [← readShip_chartRead_comm s κ t μ D (readShipBack s κ t μ D d),
      readShip_readShipBack s κ t μ D d]

/-- **THE ACTIVE-CHANNEL SHIP.**  The active channels of the two charts
transport: the navigation match `μ (ship i) = κ i` makes the ship an
equivalence of the active-channel populations `Active s κ ≃ Active t μ`
(`Active`, GSTOwnerExoticNavigation.lean:15-16). -/
def activeShip (D : DivisionChannelChart s κ t μ) :
    GSTOwnerExoticNavigation.Active s κ ≃
      GSTOwnerExoticNavigation.Active t μ where
  toFun a := ⟨D.ship a.val, by
    intro hzero
    exact a.property ((D.hnav a.val).symm.trans hzero)⟩
  invFun b := ⟨D.ship.symm b.val, by
    intro hzero
    have h := D.hnav (D.ship.symm b.val)
    rw [Equiv.apply_symm_apply] at h
    exact b.property (h.trans hzero)⟩
  left_inv a := by
    apply Subtype.ext
    exact Equiv.symm_apply_apply D.ship a.val
  right_inv b := by
    apply Subtype.ext
    exact Equiv.apply_symm_apply D.ship b.val

/-- **THE ACTIVE-CHANNEL COUNT TRANSPORTS.**  The active populations of two
navigation-division-matched charts are equipotent through the ship. -/
theorem activeShip_card (D : DivisionChannelChart s κ t μ) :
    Fintype.card (GSTOwnerExoticNavigation.Active s κ) =
      Fintype.card (GSTOwnerExoticNavigation.Active t μ) :=
  Fintype.card_congr (activeShip s κ t μ D)

/-- **THE EXACTNESS THE RECEIPT IDIOMS GIVE.**  The usable rank of the read
space transports EXACTLY between charts: `navigation_rank_exact` at the
source chart and at the target chart, bridged by the active-channel ship.
No channel is lost and none is created by the transport — the read space's
rank is a transport invariant of the navigation-division datum. -/
theorem read_rank_transport (D : DivisionChannelChart s κ t μ) :
    Module.finrank ℚ (readSpace s κ) = Module.finrank ℚ (readSpace t μ) := by
  calc Module.finrank ℚ (readSpace s κ)
      = Fintype.card (GSTOwnerExoticNavigation.Active s κ) :=
          navigation_rank_exact s κ
    _ = Fintype.card (GSTOwnerExoticNavigation.Active t μ) :=
          activeShip_card s κ t μ D
    _ = Module.finrank ℚ (readSpace t μ) :=
          (navigation_rank_exact t μ).symm

/-! ## §6 The division receipts — the ternary addressing transports -/

/-- The ternary digit profile of every channel transports at every stage
(the division match, as a receipt of the transport). -/
theorem division_digit_ship (D : DivisionChannelChart s κ t μ)
    (i : Fin s.holes) (p : ℕ) :
    digit3 (t.channel (D.ship i)) p = digit3 (s.channel i) p :=
  D.hdigit i p

/-- The x4 carry profile of every channel transports at every stage. -/
theorem division_carry_ship (D : DivisionChannelChart s κ t μ)
    (i : Fin s.holes) (p : ℕ) :
    carry4 (t.channel (D.ship i)) p = carry4 (s.channel i) p :=
  D.hcarry i p

/-- **THE STAGE-ZERO CHANNEL ADDRESS TRANSPORTS**: the division read at
stage zero (the mod-3 channel address of `GeometricTargetCore.hdiv`,
GSTGeometricTargetSpace.lean:105-107) is carried across the charts. -/
theorem division_stage_zero (D : DivisionChannelChart s κ t μ)
    (i : Fin s.holes) :
    digit3 (t.channel (D.ship i)) 0 = digit3 (s.channel i) 0 :=
  D.hdigit i 0

/-- **THE OWNER'S DIVISION CASCADE TRANSPORTS.**  The x4 carry regeneration
law `carry4_forward_exact` (GSTCanonicalSevenAxisBridge.lean:52-64) at the
shipped channel reads off the ORIGINAL chart's carry and digit — the
division construction's own recursion is carried across the transport. -/
theorem division_cascade_ship (D : DivisionChannelChart s κ t μ)
    (i : Fin s.holes) (p : ℕ) :
    carry4 (t.channel (D.ship i)) (p + 1) =
      nextCarry (carry4 (s.channel i) p) (digit3 (s.channel i) p) := by
  rw [carry4_forward_exact, D.hcarry i p, D.hdigit i p]

/-- **THE X4 SHEET TRANSPORTS.**  The fourfold digit regeneration law
`digit3_mul_four_exact` (GSTCanonicalSevenAxisBridge.lean:67-81) at the
shipped channel reads off the ORIGINAL chart's carry and digit — the
digit-shift face of the exotic defect (`GSTSevenAxisExoticComposition`
§4) re-addresses across the charts. -/
theorem division_four_sheet_ship (D : DivisionChannelChart s κ t μ)
    (i : Fin s.holes) (p : ℕ) :
    digit3 (4 * t.channel (D.ship i)) p =
      outDigit (carry4 (s.channel i) p) (digit3 (s.channel i) p) := by
  rw [digit3_mul_four_exact, D.hcarry i p, D.hdigit i p]

/-! ## §7 The headline transport law -/

/-- **THE NAVIGATION/DIVISION READ TRANSPORT, EXACT.**  For every
navigation-division-matched channel chart between two charts: (i) the read
space ships into the read space; (ii) the read space ships onto the read
space; (iii) the usable rank transports EXACTLY (the receipt idioms'
exactness); (iv) every channel's ternary digit and x4 carry profiles
transport at every stage (the division construction's addressing).
FROZEN STATEMENT — the B08 kill. -/
theorem navigationDivisionReadTransport_exact
    (D : DivisionChannelChart s κ t μ) :
    (∀ x ∈ readSpace s κ, readShip s κ t μ D x ∈ readSpace t μ) ∧
    (∀ y ∈ readSpace t μ, ∃ x ∈ readSpace s κ, readShip s κ t μ D x = y) ∧
    Module.finrank ℚ (readSpace s κ) = Module.finrank ℚ (readSpace t μ) ∧
    (∀ (i : Fin s.holes) (p : ℕ),
      digit3 (t.channel (D.ship i)) p = digit3 (s.channel i) p ∧
      carry4 (t.channel (D.ship i)) p = carry4 (s.channel i) p) :=
  -- (run 323 :447 kill) the transport-law rows carry their chart argument
  -- as an EXPLICIT `∀ x ∈ …` binder; the helper rows carry it IMPLICIT
  -- (`{x} … (hx : …)`). The strict-binder mismatch is bridged by the explicit
  -- η-expansion — `fun x hx => …` — the shipped hypothesis fed to the
  -- helper at the explicit binder, no binder-annotation unification left.
  ⟨fun x hx => readShip_mem_readSpace s κ t μ D hx,
    fun y hy => readShip_onto_readSpace s κ t μ D hy,
    read_rank_transport s κ t μ D,
    fun i p => ⟨D.hdigit i p, D.hcarry i p⟩⟩

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by
repo law)

* **P0 (upstream)** — `GSTOwnerExoticNavigation` and
  `GSTCanonicalSevenAxisBridge` are absent from the f10a30f kernel-green
  list; this module's registration rides the same incoming push as
  `GSTExoticDefectOperator` (0b7a8ab).  Nothing here re-proves their
  content; every consumed name is a citation.
* **P1** — `readShip_chartRead_comm` / `readShipBack_readShip` /
  `readShip_readShipBack`: the `show` lines delta-unfold `readShip`,
  `readShipBack` and the `LinearMap` coercion.  Fallback:
  `simp only [readShip, readShipBack, Equiv.symm_apply_apply]` (resp.
  `Equiv.apply_symm_apply`) before the `rw`/`exact`.
* **P2** — `readShip_navigationGatedHoles` / `read_rank_transport`: the
  `exact` steps unify `chartRead`/`readSpace` with
  `receipt (gateMatrix …)`/`LinearMap.range …` by delta.  Fallback:
  `unfold chartRead readSpace` (resp. `show`) before the `exact`.
* **P3** — `activeShip_card`: `Fintype.card_congr` is unwitnessed in the
  f10a30f green list; its landed twin is
  `GSTExoticDefectOperator.chart_holes` (:192, riding the same push).
  Fallback: `Fintype.equiv_card (activeShip …)` with `.symm` on one side;
  second fallback: transport `Fintype.card` through `Fintype.card_fin`
  after a `Fin`-reindex of both `Active` populations.
* **P4** — `gateMatrix_transport`: `unfold gateMatrix` then the
  `if_pos`/`if_neg` pair (green-witnessed at GSTHyperbolicPrimality.lean:108,
  :173).  Fallback: `by_cases` + `simp [D.hnav j]` (the `gate_receipt_apply`
  idiom, GSTOwnerExoticNavigation.lean:22-27).
* **P5** — `readShip`/`readShipBack` linearity fields: `intro; ext; simp`
  (the green idiom, GSTSurfaceAlgebraicProjectors.lean:422-427).
  Fallback: `intro a b; funext j; rfl` (Pi pointwise laws are defeq).
-/

/-! ## Receipts -/

#check @GSTNavigationDivisionReadTransport.chartRead
#check @GSTNavigationDivisionReadTransport.readSpace
#check @GSTNavigationDivisionReadTransport.DivisionChannelChart
#check @GSTNavigationDivisionReadTransport.division_match_of_channel_chart
#check @GSTNavigationDivisionReadTransport.chartFlip
#check @GSTNavigationDivisionReadTransport.readShip
#check @GSTNavigationDivisionReadTransport.readShipBack
#check @GSTNavigationDivisionReadTransport.readShip_chartRead_comm
#check @GSTNavigationDivisionReadTransport.gateMatrix_transport
#check @GSTNavigationDivisionReadTransport.readShip_navigationGatedHoles
#check @GSTNavigationDivisionReadTransport.readShip_mem_readSpace
#check @GSTNavigationDivisionReadTransport.readShip_onto_readSpace
#check @GSTNavigationDivisionReadTransport.readShip_injective
#check @GSTNavigationDivisionReadTransport.readShip_surjective
#check @GSTNavigationDivisionReadTransport.activeShip
#check @GSTNavigationDivisionReadTransport.activeShip_card
#check @GSTNavigationDivisionReadTransport.read_rank_transport
#check @GSTNavigationDivisionReadTransport.division_digit_ship
#check @GSTNavigationDivisionReadTransport.division_carry_ship
#check @GSTNavigationDivisionReadTransport.division_stage_zero
#check @GSTNavigationDivisionReadTransport.division_cascade_ship
#check @GSTNavigationDivisionReadTransport.division_four_sheet_ship
#check @GSTNavigationDivisionReadTransport.navigationDivisionReadTransport_exact

#print axioms GSTNavigationDivisionReadTransport.chartRead
#print axioms GSTNavigationDivisionReadTransport.division_match_of_channel_chart
#print axioms GSTNavigationDivisionReadTransport.chartFlip
#print axioms GSTNavigationDivisionReadTransport.readShip
#print axioms GSTNavigationDivisionReadTransport.readShipBack
#print axioms GSTNavigationDivisionReadTransport.readShip_chartRead_comm
#print axioms GSTNavigationDivisionReadTransport.gateMatrix_transport
#print axioms GSTNavigationDivisionReadTransport.readShip_navigationGatedHoles
#print axioms GSTNavigationDivisionReadTransport.readShip_mem_readSpace
#print axioms GSTNavigationDivisionReadTransport.readShip_onto_readSpace
#print axioms GSTNavigationDivisionReadTransport.readShip_injective
#print axioms GSTNavigationDivisionReadTransport.readShip_surjective
#print axioms GSTNavigationDivisionReadTransport.readShip_readShipBack
#print axioms GSTNavigationDivisionReadTransport.readShipBack_readShip
#print axioms GSTNavigationDivisionReadTransport.activeShip
#print axioms GSTNavigationDivisionReadTransport.activeShip_card
#print axioms GSTNavigationDivisionReadTransport.read_rank_transport
#print axioms GSTNavigationDivisionReadTransport.division_digit_ship
#print axioms GSTNavigationDivisionReadTransport.division_carry_ship
#print axioms GSTNavigationDivisionReadTransport.division_stage_zero
#print axioms GSTNavigationDivisionReadTransport.division_cascade_ship
#print axioms GSTNavigationDivisionReadTransport.division_four_sheet_ship
#print axioms GSTNavigationDivisionReadTransport.navigationDivisionReadTransport_exact

end GSTNavigationDivisionReadTransport

end -- noncomputable section
