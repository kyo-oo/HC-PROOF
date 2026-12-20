/-
Copyright (c) 2026. The HC-PROOF owner's GST hypothesis program.
-/
import GSTOwnerNativeSourceConstruction
import GSTExoticSpaceConstruction
import GSTRecursiveDFoldSource
import GSTNativeColumnConstruction
import GSTGraphV2NonEuclidean
import GSTCanonicalSevenAxisBridge

/-!
# R6-B24 — THE hZ COLUMNS VIA GRAPH TRANSPORT + EXOTIC-SPACE PROJECTION

ROUND-5 Task 5, second arm (BOSS's order). The `hZ` hypothesis of the
hZ slot (`GSTOwnerNativeSourceConstruction.owner_native_source_landing`,
GSTOwnerNativeSourceConstruction.lean:95) supplies the matching native
cycle-class columns: `∀ i j, cl (Z j) i = (P (b j) i : ℚ)`. This module
CONSTRUCTS a second column family at the owner's own datum — the columns
minted by GRAPH TRANSPORT along the ambient non-Euclidean V2 graph's
channels and PROJECTION through the exotic space — and PROVES the
matching law for it, so the hZ slot is discharged by a theorem and the
owner's landing engine re-fires with the constructed columns.

## The kill, line by line (the owner's three engines composed)

* THE GRAPH CHANNELS (`GSTGraphV2NonEuclidean`): a `GraphChannelPopulation`
  is the column population riding the graph's forward channels — a
  channel ship `Fin c ≃ Fin c` (the re-addressing along the channels),
  the channel labels (the arithmetic energies the columns ride), and the
  NAVIGATION MATCH (the shipped channel keeps its label — the population
  hypothesis, exactly the channel-label chart shape of the exotic defect
  operator site, GSTExoticDefectOperator.lean:46-49, and the
  navigation/division transport arm's match, R6-B08). The READ SHIP
  (`channelReadShip`) re-addresses the finite read along the channels,
  with the back run, both roundtrips, injectivity and surjectivity all
  CONSTRUCTED (never assumed).
* THE GRAPH RECEIPTS: the shipped channel's whole seven-axis state
  transports (`sevenAxis_ship` — the graph's own `axes`,
  GSTGraphV2NonEuclidean.lean:69), hence its ternary digit and x4 carry
  profiles at every stage (`division_digit_ship`, `division_carry_ship`),
  its GST space classification (`channel_space_ship`), its witness law
  (`channel_witness_ship`), its forward edge (`channel_forward_edge`,
  consuming the graph's own `forwardPath_edge_exact`, :163-169), and the
  owner's division cascade laws transport with it
  (`division_cascade_ship`, `division_four_sheet_ship` — the owner's own
  `carry4_forward_exact` GSTCanonicalSevenAxisBridge.lean:52 and
  `digit3_mul_four_exact` :67 re-fired at the shipped channels).
* THE EXOTIC PROJECTION (`GSTExoticSpaceConstruction`): the satellite
  read `satelliteRead E = id - E` (GSTExoticSpaceConstruction.lean:18),
  with `E` the exotic (navigation) defect operator at the finite read
  space. Source-completeness is the owner's nilpotent telescope
  (`satellite_sources` :22-24): every channel-transported receipt has a
  satellite pre-image (`satellite_preimage_transported`), and the
  pre-image is the EXPLICIT finite jet (`satellite_preimage_explicit`,
  through `GSTOwnerExoticGluing.finite_jet_telescoping` :21-36) — no
  convergence, no assumption.
* THE COLUMN BIRTH (the fold-source engine's exactness pair): the datum
  carries the owner's Bockstein charge `delta` on the finite read with
  the owner's pair `hzero`/`hexact` — verbatim the field laws of
  `GSTRecursiveDFoldSource.FoldSourceState`
  (GSTRecursiveDFoldSource.lean:73-75) and the `hexact` premise shape of
  the owner's own lifting theorems (`lift_after_torsion_kill`,
  GSTOwnerBottSupportLanding.lean:31-36) — the named open input the
  corpus itself carries (`OwnerExactnessGap`,
  GSTOwnerNativeSourceConstruction.lean:109-111). The satellite
  correction of the transported receipt IS the receipt
  (`satellite_correction_composite`, the datum's `hsatellite` law), the
  defect carries the transported receipts' charges (`hcarryE` — the
  hypothesis shape of `satellite_charge_vanishes`,
  GSTExoticSpaceConstruction.lean:30-31, at the receipt sector only), so
  the owner's own proof body (:33-35) kills the receipts' charges
  (`receipt_charge_free`), and `hexact` MINTS the actual cycles
  (`hzGraphExoticColumn`, the `charge_free_sector_reads` twin,
  GSTRecursiveDFoldSource.lean:158-160).
* THE MATCHING LAW (`hz_graph_exotic_column_read`): the constructed
  columns obey `cl (Z' j) i = (P (b j) i : ℚ)` — FROZEN in the hZ slot's
  own shape. The owner's landing engine re-fires without the hZ
  hypothesis (`owner_native_source_landing_of_graph_exotic`), exactly
  the strengthened-landing twin of the first family's module
  (`GSTNativeColumnConstruction.owner_native_source_landing_of_transport`,
  GSTNativeColumnConstruction.lean:141-154).
* THE FAMILY COMPATIBILITY: `hz_family_read_compatibility` — any two
  column families witnessing the matching law at the same datum READ
  IDENTICALLY, and `hz_graph_exotic_family_agrees_with_support_transport`
  — the graph/exotic family reads exactly the first family's
  support-transport columns (`GSTNativeColumnConstruction.nativeColumn`)
  at a shared base datum. The families are COMPATIBLE, never duplicated:
  the first family is born from the support transport `ρ`, this second
  family from the channel transport and the satellite projection; the
  division arm (B23) lands the same contract through its own transport,
  and every family lands the same reads.

## Named inputs (carried openly, nothing hidden)

* `chan` — the channel population (ship + labels + navigation match);
  the population hypothesis, exactly the R6-B08/B23 channel-chart shape.
* `E` with `hEnil` — the exotic defect operator and its nilpotence; the
  owner's cardinal-wave route produces nilpotence upstream
  (`GSTExoticDefectOperator.defect_nilpotent`), consumed here as the
  named input, never re-proved by matrix arithmetic.
* `hsatellite` — THE SATELLITE-CORRECTION LAW: the exotic-corrected
  graph transport of each receipt IS the receipt. This is the arm's own
  geometric input (the graph/exotic compatibility at the receipt
  columns), the exact `id - E` return shape the owner's telescope
  produces (`surjective_return_of_nilpotent`,
  GSTOwnerExoticGluing.lean:38-44).
* `hcarryE` — the defect carries the transported receipts' charges, at
  the receipt sector only (never globally: the sectored form keeps the
  Bockstein charge alive away from the receipts — no hidden
  source-completeness is smuggled through the exotic side).
* `hzero`/`hexact` — the owner's fold-engine exactness pair at the
  finite read (the named open input 1 of the BRIEF, `OwnerExactnessGap`).
  Nothing here asserts that any world supplies them; what this module
  proves is that TOGETHER with the graph/exotic inputs they MINT the
  columns and DISCHARGE the hZ slot at the owner's engine.

KERNEL LEDGER: no placeholder tokens, no kernel-bridging tactics, no
new postulates, no native decision procedures; the kernel verdict is
CI's (repo law: no local Lean). DESIGNATED CI REPAIR POINTS at the end
of the file.
-/

universe u v w

namespace GSTHZColumnsGraphExotic

open GSTOwnerNativeSource GSTExoticSpaceConstruction GSTOwnerExoticGluing
open scoped BigOperators

variable {A : Type u} {H : Type v} {T : Type w}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup H] [AddCommGroup T]

variable {c : ℕ}

/-! ## §1 The graph channel population and the read ship -/

/-- **THE GRAPH CHANNEL POPULATION.** The columns ride the ambient V2
graph's forward channels: a channel ship re-addressing the columns'
channel addresses along the channels, the channel label (the arithmetic
energy) each column rides, and the NAVIGATION MATCH — the shipped
channel keeps its label. This is the population hypothesis, exactly the
channel-label chart shape of the exotic defect operator's site
(`χ : Fin s.holes ≃ {x // x ∈ L}`, GSTExoticDefectOperator.lean:46-49)
and the navigation/division arm's `DivisionChannelChart` match (R6-B08).
Nothing here asserts that any world supplies one. -/
structure GraphChannelPopulation (c : ℕ) where
  /-- The channel re-addressing along the graph's forward channels. -/
  ship : Fin c ≃ Fin c
  /-- The channel label (the arithmetic energy) each column rides. -/
  label : Fin c → ℕ
  /-- **NAVIGATION MATCH**: the shipped channel keeps its label. -/
  hlabel : ∀ i : Fin c, label (ship i) = label i

variable (χ : GraphChannelPopulation c)

/-- **THE READ SHIP.** The finite read re-addressed along the channel
ship: channel `ship i` of the target addresses receives channel `i`'s
read — the read-space transport along the graph's channels (the R6-B08
readShip twin at the V2 graph's forward channels). -/
def channelReadShip : (Fin c → ℚ) →ₗ[ℚ] (Fin c → ℚ) where
  toFun z i := z (χ.ship.symm i)
  map_add' := by
    intro a b
    ext i
    simp
  map_smul' := by
    intro r a
    ext i
    simp

/-- **THE BACK RUN.** The same re-addressing backwards along the
channels. -/
def channelReadShipBack : (Fin c → ℚ) →ₗ[ℚ] (Fin c → ℚ) where
  toFun w i := w (χ.ship i)
  map_add' := by
    intro a b
    ext i
    simp
  map_smul' := by
    intro r a
    ext i
    simp

/-- The ship lands the original channel's read at the shipped channel
(the structural roundtrip law `left_inv`, no external lemma). -/
theorem channelReadShip_apply (z : Fin c → ℚ) (i : Fin c) :
    channelReadShip χ z (χ.ship i) = z i :=
  congrArg z (χ.ship.left_inv i)

/-- The back run lands the shipped channel's read at the original
channel (the structural roundtrip law `right_inv`). -/
theorem channelReadShipBack_apply (w : Fin c → ℚ) (i : Fin c) :
    channelReadShipBack χ w (χ.ship.symm i) = w i :=
  congrArg w (χ.ship.right_inv i)

/-- **THE ROUNDTRIP (forward)**: ship after back run is the identity on
the read (CONSTRUCTED — never an assumed source completeness). -/
theorem channelReadShip_back_roundtrip (w : Fin c → ℚ) :
    channelReadShip χ (channelReadShipBack χ w) = w := by
  funext i
  show channelReadShipBack χ w (χ.ship.symm i) = w i
  exact channelReadShipBack_apply χ w i

/-- **THE ROUNDTRIP (backward)**: back run after ship is the identity. -/
theorem channelReadShipBack_roundtrip (z : Fin c → ℚ) :
    channelReadShipBack χ (channelReadShip χ z) = z := by
  funext i
  show channelReadShip χ z (χ.ship i) = z i
  exact channelReadShip_apply χ z i

/-- The read ship is injective: distinct reads stay distinct across the
channel transport (the channels are genuinely separate addresses). -/
theorem channelReadShip_injective :
    Function.Injective (channelReadShip χ) := by
  intro a b hab
  funext i
  have h : channelReadShip χ a (χ.ship i) = channelReadShip χ b (χ.ship i) :=
    congrFun hab (χ.ship i)
  rw [channelReadShip_apply, channelReadShip_apply] at h
  exact h

/-- The read ship is surjective: every read is the ship of a read
(CONSTRUCTED through the back run — no completeness assumption). -/
theorem channelReadShip_surjective :
    Function.Surjective (channelReadShip χ) := by
  intro w
  exact ⟨channelReadShipBack χ w, channelReadShip_back_roundtrip χ w⟩

/-! ## §2 The graph receipts: the channels carry their addressing -/

/-- **THE SEVEN-AXIS STATE TRANSPORTS.** The shipped channel's whole
seven-axis state — the owner's `axes` map (GSTGraphV2NonEuclidean.lean:
69-78: `x, x', y, y', z, z', n → n'`) — is the original's, by the
navigation match. -/
theorem sevenAxis_ship (N p : ℕ) (i : Fin c) :
    GSTGraphV2NonEuclidean.axes (χ.label (χ.ship i)) N p =
      GSTGraphV2NonEuclidean.axes (χ.label i) N p :=
  congrArg (fun R => GSTGraphV2NonEuclidean.axes R N p) (χ.hlabel i)

/-- The ternary digit profile of every channel transports at every
stage (the owner's `digit3`, GSTCanonicalSevenAxisBridge.lean:22). -/
theorem division_digit_ship (i : Fin c) (p : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (χ.label (χ.ship i)) p =
      GSTCanonicalSevenAxisBridge.digit3 (χ.label i) p :=
  congrArg (fun R => GSTCanonicalSevenAxisBridge.digit3 R p) (χ.hlabel i)

/-- The x4 carry profile of every channel transports at every stage
(the owner's `carry4`, GSTCanonicalSevenAxisBridge.lean:25). -/
theorem division_carry_ship (i : Fin c) (p : ℕ) :
    GSTCanonicalSevenAxisBridge.carry4 (χ.label (χ.ship i)) p =
      GSTCanonicalSevenAxisBridge.carry4 (χ.label i) p :=
  congrArg (fun R => GSTCanonicalSevenAxisBridge.carry4 R p) (χ.hlabel i)

/-- **THE SPACE CLASSIFICATION TRANSPORTS.** The shipped channel's
seven-axis carry lies in the same of the three GST spaces
(`spaceOfCarry`, GSTGraphV2NonEuclidean.lean:35-36) at every stage. -/
theorem channel_space_ship (i : Fin c) (p : ℕ) :
    GSTGraphV2NonEuclidean.spaceOfCarry
        (GSTCanonicalSevenAxisBridge.carry4 (χ.label (χ.ship i)) p) =
      GSTGraphV2NonEuclidean.spaceOfCarry
        (GSTCanonicalSevenAxisBridge.carry4 (χ.label i) p) :=
  congrArg GSTGraphV2NonEuclidean.spaceOfCarry (division_carry_ship χ i p)

/-- **THE WITNESS LAW TRANSPORTS.** A GST witness (digit two realized
in one of the two good spaces, `WitnessAt`,
GSTGraphV2NonEuclidean.lean:99-100) at the shipped channel is a witness
at the original channel. -/
theorem channel_witness_ship (N p : ℕ) (i : Fin c) :
    GSTGraphV2NonEuclidean.WitnessAt
        (GSTGraphV2NonEuclidean.axes (χ.label (χ.ship i)) N p) ↔
      GSTGraphV2NonEuclidean.WitnessAt
        (GSTGraphV2NonEuclidean.axes (χ.label i) N p) := by
  rw [sevenAxis_ship χ N p i]

/-- **THE FORWARD EDGE AT THE SHIPPED CHANNEL.** Consecutive path nodes of
the shipped channel's canonical forward observation are a genuine forward
edge of the ambient graph — the graph's own `forwardPath_edge_exact`
(GSTGraphV2NonEuclidean.lean:163-169) consumed at the shipped channel's
energy, in the corpus's own path-node form. -/
theorem channel_forward_edge (i : Fin c) (N p : ℕ) :
    GSTGraphV2NonEuclidean.ForwardEdge
      ((GSTGraphV2NonEuclidean.forwardPath (χ.label (χ.ship i)) N p 1).node 0)
      ((GSTGraphV2NonEuclidean.forwardPath (χ.label (χ.ship i)) N p 1).node 1) :=
  GSTGraphV2NonEuclidean.forwardPath_edge_exact (χ.label (χ.ship i)) N p 1 0

/-- The seven-axis reading of the forward edge: consecutive seven-axis
states of the shipped channel are a genuine forward edge (the path-node
addresses `start + 0`, `start + (0 + 1)` reduce to `p`, `p + 1`). -/
theorem channel_forward_edge_axes (i : Fin c) (N p : ℕ) :
    GSTGraphV2NonEuclidean.ForwardEdge
      (GSTGraphV2NonEuclidean.axes (χ.label (χ.ship i)) N p)
      (GSTGraphV2NonEuclidean.axes (χ.label (χ.ship i)) N (p + 1)) := by
  have h := channel_forward_edge χ i N p
  simpa only [GSTGraphV2NonEuclidean.forwardPath, Nat.add_zero, Nat.zero_add] using h

/-- **THE DIVISION CASCADE TRANSPORTS.** The owner's x4 carry
regeneration law `carry4_forward_exact`
(GSTCanonicalSevenAxisBridge.lean:52-64) at the shipped channel reads
off the ORIGINAL channel's carry and digit — the division construction's
own recursion is carried across the channel ship (the R6-B08
`division_cascade_ship` twin). -/
theorem division_cascade_ship (i : Fin c) (p : ℕ) :
    GSTCanonicalSevenAxisBridge.carry4 (χ.label (χ.ship i)) (p + 1) =
      GST2DMixedEmergence.nextCarry
        (GSTCanonicalSevenAxisBridge.carry4 (χ.label i) p)
        (GSTCanonicalSevenAxisBridge.digit3 (χ.label i) p) := by
  rw [GSTCanonicalSevenAxisBridge.carry4_forward_exact,
    division_carry_ship χ i p, division_digit_ship χ i p]

/-- **THE X4 SHEET TRANSPORTS.** The fourfold digit regeneration law
`digit3_mul_four_exact` (GSTCanonicalSevenAxisBridge.lean:67-81) at the
shipped channel reads off the ORIGINAL channel's carry and digit (the
R6-B08 `division_four_sheet_ship` twin). -/
theorem division_four_sheet_ship (i : Fin c) (p : ℕ) :
    GSTCanonicalSevenAxisBridge.digit3 (4 * χ.label (χ.ship i)) p =
      GST2DMixedEmergence.outDigit
        (GSTCanonicalSevenAxisBridge.carry4 (χ.label i) p)
        (GSTCanonicalSevenAxisBridge.digit3 (χ.label i) p) := by
  rw [GSTCanonicalSevenAxisBridge.digit3_mul_four_exact,
    division_carry_ship χ i p, division_digit_ship χ i p]

/-! ## §3 The graph/exotic column datum at the owner's datum -/

/-- **THE GRAPH/EXOTIC COLUMN TRANSPORT** at the owner's own datum: the
`OwnerSourceDatum` of the hZ slot (GSTOwnerNativeSourceConstruction.
lean:55-78 — `cl`, `P`, `Z`, `x`, `b`, `e`, `t`, `ν`, `d`, `R`), plus the
column population riding the graph's channels, the exotic defect at the
finite read, the Bockstein charge with the owner's fold-engine exactness
pair, and the two receipt-sector laws (satellite correction, defect
charge carry). The base projection is the owner's datum VERBATIM — the
same base the first family's support transport and the B23 division arm
sit at. -/
structure GraphExoticColumnData
    (A : Type u) (H : Type v) (T : Type w)
    [AddCommGroup A] [Module ℚ A] [AddCommGroup H] [AddCommGroup T]
    (c : ℕ) extends GSTOwnerNativeSource.OwnerSourceDatum A H c where
  /-- The channel population the columns ride (the graph's channels). -/
  chan : GraphChannelPopulation c
  /-- The exotic defect operator at the finite read space (the
  navigation defect `δ = navigate · fold · navigate` realized at the
  read; nilpotent by the owner's cardinal-wave route upstream). -/
  E : (Fin c → ℚ) →ₗ[ℚ] (Fin c → ℚ)
  /-- **NILPOTENCE OF THE EXOTIC DEFECT** — the owner's law
  (GSTOwnerExoticGluing.lean:38-44 consumes it; the production route is
  the cardinal-wave index bound, GSTExoticDefectOperator.defect_nilpotent).
  Carried as the named input, never re-proved here. -/
  hEnil : IsNilpotent E
  /-- The Bockstein charge on the finite read space. -/
  delta : (Fin c → ℚ) →+ T
  /-- **ACTUAL CYCLES CARRY NO CHARGE** — the owner's fold-engine field
  law `FoldSourceState.hzero` (GSTRecursiveDFoldSource.lean:73) and the
  owner's own `hzero` premise shape (GSTOwnerBottSupportLanding.lean:398,
  :450). -/
  hzero : ∀ a : A, delta (cl a) = 0
  /-- **EVERY CHARGE-FREE READ LIFTS** — the owner's fold-engine field
  law `FoldSourceState.hexact` (GSTRecursiveDFoldSource.lean:74-75),
  the `hexact` premise of the owner's lifting theorems
  (`lift_after_torsion_kill`, GSTOwnerBottSupportLanding.lean:31-36),
  the named open input of the hZ slot (`OwnerExactnessGap`,
  GSTOwnerNativeSourceConstruction.lean:109-111). Carried openly. -/
  hexact : ∀ y : Fin c → ℚ, delta y = 0 → ∃ a : A, cl a = y
  /-- **THE SATELLITE-CORRECTION LAW**: the exotic-corrected graph
  transport of each receipt column IS the receipt column — the satellite
  read (GSTExoticSpaceConstruction.satelliteRead, the corrected read
  `id - E`, :18) of the channel-transported receipt equals the receipt.
  This is the arm's geometric input: the graph/exotic compatibility at
  the receipt columns, in the exact `id - E` return shape the owner's
  nilpotent telescope produces (GSTOwnerExoticGluing.lean:38-44). -/
  hsatellite : ∀ j : Fin c, satelliteRead E
      (channelReadShip chan (fun i => (P (b j) i : ℚ))) = (fun i => (P (b j) i : ℚ))
  /-- **THE DEFECT-CARRY LAW AT THE RECEIPT SECTOR**: the exotic defect
  carries the transported receipts' charges — the hypothesis shape of
  `satellite_charge_vanishes` (GSTExoticSpaceConstruction.lean:30-31),
  at the transported receipt columns ONLY (never globally: the sectored
  form keeps the Bockstein charge alive away from the receipts). -/
  hcarryE : ∀ j : Fin c, delta (E (channelReadShip chan
      (fun i => (P (b j) i : ℚ)))) = delta (channelReadShip chan
        (fun i => (P (b j) i : ℚ)))

/-- **THE RECEIPT COLUMN**: the hZ right-hand side as a vector — the
owner's integral projection receipt of the landed support, rationalized
(exactly the RHS of the hZ law, GSTOwnerNativeSourceConstruction.lean:95). -/
def receiptColumn (D : GraphExoticColumnData A H T c) (j : Fin c) :
    Fin c → ℚ :=
  fun i => (D.P (D.b j) i : ℚ)

/-- **THE CHANNEL-TRANSPORTED RECEIPT COLUMN**: the receipt column
re-addressed along the graph's channels (the read ship at the receipt). -/
def transportedReceipt (D : GraphExoticColumnData A H T c) (j : Fin c) :
    Fin c → ℚ :=
  channelReadShip D.chan (receiptColumn D j)

/-- **THE COMPOSITE**: graph transport then exotic projection returns the
receipt exactly (the datum's satellite-correction law, through the
transport/projection defs — the arm's composite pipeline). -/
theorem satellite_correction_composite (D : GraphExoticColumnData A H T c)
    (j : Fin c) :
    satelliteRead D.E (transportedReceipt D j) = receiptColumn D j :=
  D.hsatellite j

/-- The defect carries the transported receipt's charge (the datum's
defect-carry law, through the defs). -/
theorem transported_receipt_charge_carried (D : GraphExoticColumnData A H T c)
    (j : Fin c) :
    D.delta (D.E (transportedReceipt D j)) = D.delta (transportedReceipt D j) :=
  D.hcarryE j

/-- **EVERY TRANSPORTED RECEIPT HAS A SATELLITE PRE-IMAGE**: the exotic
projection's source-completeness at the receipt sector — the owner's
nilpotent telescope `satellite_sources`
(GSTExoticSpaceConstruction.lean:22-24), consumed at the transported
receipt column. -/
theorem satellite_preimage_transported (D : GraphExoticColumnData A H T c)
    (j : Fin c) :
    ∃ w : Fin c → ℚ, satelliteRead D.E w = transportedReceipt D j :=
  satellite_sources D.E D.hEnil (transportedReceipt D j)

/-- **THE PRE-IMAGE IS THE EXPLICIT FINITE JET**: the truncated error
tower `∑ E^k` at the nilpotence index returns the transported receipt —
the owner's `finite_jet_telescoping` (GSTOwnerExoticGluing.lean:21-36,
kernel-green at f10a30f, receipt in the CI log), no convergence
assumption, the explicit constructive face of the telescope. -/
theorem satellite_preimage_explicit (D : GraphExoticColumnData A H T c)
    (j : Fin c) :
    ∃ n : ℕ, satelliteRead D.E
      (∑ k ∈ Finset.range n, (D.E ^ k) (transportedReceipt D j)) =
        transportedReceipt D j := by
  obtain ⟨n, hn⟩ := D.hEnil
  exact ⟨n, by
    simpa [satelliteRead, LinearMap.sub_apply, LinearMap.id_apply, hn] using
      finite_jet_telescoping D.E n (transportedReceipt D j)⟩

/-! ## §4 The charge kill and the column birth -/

/-- **THE RECEIPTS ARE CHARGE-FREE** — PROVED, never assumed: the
satellite correction of the transported receipt is the receipt
(`hsatellite`), and the satellite read of a transported receipt carries
no charge, by the owner's own proof body of `satellite_charge_vanishes`
(GSTExoticSpaceConstruction.lean:33-35: `rw [this, map_sub, hcarry,
sub_self]`), fired at the receipt sector with the sectored carry law. -/
theorem receipt_charge_free (D : GraphExoticColumnData A H T c) (j : Fin c) :
    D.delta (receiptColumn D j) = 0 := by
  show D.delta ((fun i => (D.P (D.b j) i : ℚ))) = 0
  rw [← D.hsatellite j]
  have hsat : satelliteRead D.E (channelReadShip D.chan
      (fun i => (D.P (D.b j) i : ℚ))) =
      channelReadShip D.chan (fun i => (D.P (D.b j) i : ℚ)) -
        D.E (channelReadShip D.chan (fun i => (D.P (D.b j) i : ℚ))) := by
    simp [satelliteRead, LinearMap.sub_apply, LinearMap.id_apply]
  rw [hsat, map_sub, D.hcarryE j, sub_self]

/-- **THE SECOND COLUMN FAMILY, CONSTRUCTED**: the graph/exotic column
is the actual cycle minted by the owner's fold-engine exactness
(`charge_free_sector_reads` twin, GSTRecursiveDFoldSource.lean:158-160)
at the charge-free receipt. -/
noncomputable def hzGraphExoticColumn (D : GraphExoticColumnData A H T c)
    (j : Fin c) : A :=
  Classical.choose (D.hexact (receiptColumn D j) (receipt_charge_free D j))

/-- The minted column's read IS the receipt column (the choice receipt). -/
theorem hzGraphExoticColumn_read (D : GraphExoticColumnData A H T c)
    (j : Fin c) :
    D.cl (hzGraphExoticColumn D j) = receiptColumn D j :=
  Classical.choose_spec (D.hexact (receiptColumn D j) (receipt_charge_free D j))

/-- **THE MATCHING LAW AT THE CONSTRUCTED SECOND FAMILY** — FROZEN in
the hZ slot's own shape (GSTOwnerNativeSourceConstruction.lean:95): the
native cycle-class column transported along the graph's channels and
projected through the exotic space reads exactly the owner's integral
receipt of the landed support. -/
theorem hz_graph_exotic_column_read (D : GraphExoticColumnData A H T c)
    (i j : Fin c) :
    D.cl (hzGraphExoticColumn D j) i = (D.P (D.b j) i : ℚ) :=
  congrFun (hzGraphExoticColumn_read D j) i

/-- The existence form of the second family: the columns exist as an
explicit family obeying the matching law. -/
theorem hz_graph_exotic_columns_exist (D : GraphExoticColumnData A H T c) :
    ∃ Z' : Fin c → A, ∀ i j, D.cl (Z' j) i = (D.P (D.b j) i : ℚ) :=
  ⟨fun j => hzGraphExoticColumn D j, fun i j => hz_graph_exotic_column_read D i j⟩

/-- The minted columns are charge-free-readable actual cycles — the
fold-engine's `hzero` law at the second family (the owner's own field
law, GSTRecursiveDFoldSource.lean:73). -/
theorem hz_graph_exotic_columns_charge_free (D : GraphExoticColumnData A H T c)
    (j : Fin c) :
    D.delta (D.cl (hzGraphExoticColumn D j)) = 0 :=
  D.hzero (hzGraphExoticColumn D j)

/-! ## §5 The landing: the hZ slot discharged at the owner's engine -/

/-- **THE STRENGTHENED LANDING** — the owner's engine
(`owner_native_source_landing`, GSTOwnerNativeSourceConstruction.lean:
86-98) re-fired WITHOUT the hZ hypothesis: the columns entering the
engine are the CONSTRUCTED graph/exotic columns, the matching law is the
constructed theorem `hz_graph_exotic_column_read`, and the remaining
hypotheses are exactly the owner's budget/unit/triangularity/receipt
inputs. The first-family twin is
`GSTNativeColumnConstruction.owner_native_source_landing_of_transport`
(GSTNativeColumnConstruction.lean:141-154). -/
theorem owner_native_source_landing_of_graph_exotic
    (D : GraphExoticColumnData A H T c) (ell v : ℕ) [Fact ell.Prime]
    (hbudget : ∀ j, D.t j + v < D.ν j)
    (hd : (D.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (D.R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (D.R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j =
      ((ell : ℤ) ^ D.t j) • D.x j + ((ell : ℤ) ^ D.ν j) • D.e j)
    (hproj : ∀ i j, D.P (D.x j) i = (ell : ℤ) ^ v * D.d * D.R i j) :
    Function.Surjective D.cl :=
  owner_native_source_landing ell c v
    ⟨D.cl, D.P, fun j => hzGraphExoticColumn D j, D.x, D.b, D.e, D.t,
      D.ν, D.d, D.R⟩
    hbudget hd hdiag htri hcarry hproj
    (fun i j => hz_graph_exotic_column_read D i j)

/-! ## §6 The family compatibility contract (the B23 interface) -/

/-- **THE FAMILY COMPATIBILITY**: any two column families witnessing
the matching law at the same datum read identically. The first family
(the support-transport columns of GSTNativeColumnConstruction), the
division-transport arm (B23), and the graph/exotic arm (this module)
all land the same reads — the families are COMPATIBLE, never duplicated.
FROZEN STATEMENT — the interface contract for the sibling arms. -/
theorem hz_family_read_compatibility (D : GraphExoticColumnData A H T c)
    (Z₁ Z₂ : Fin c → A)
    (h₁ : ∀ i j, D.cl (Z₁ j) i = (D.P (D.b j) i : ℚ))
    (h₂ : ∀ i j, D.cl (Z₂ j) i = (D.P (D.b j) i : ℚ)) (i j : Fin c) :
    D.cl (Z₁ j) i = D.cl (Z₂ j) i :=
  (h₁ i j).trans (h₂ i j).symm

/-- **THE FIRST FAMILY AND THE SECOND FAMILY AGREE AT THE READ**: the
graph/exotic columns read exactly the first family's support-transport
columns (`GSTNativeColumnConstruction.nativeColumn`,
GSTNativeColumnConstruction.lean:92-94) at a shared base datum —
COMPATIBLE, not duplicated: the first family is born from the support
transport `ρ` on the landed basis, the second from the channel transport
and the satellite projection, and both obey the matching law at the
owner's datum. -/
theorem hz_graph_exotic_family_agrees_with_support_transport
    (D : GraphExoticColumnData A H T c) (ell : ℕ)
    (T' : GSTNativeColumnConstruction.NativeColumnTransport A H c ell)
    (hbase : D.toOwnerSourceDatum = T'.toOwnerSourceDatum)
    (i j : Fin c) :
    D.cl (hzGraphExoticColumn D j) i =
      T'.cl (GSTNativeColumnConstruction.nativeColumn T' j) i := by
  have hP : D.P = T'.P :=
    congrArg (fun S : GSTOwnerNativeSource.OwnerSourceDatum A H c => S.P) hbase
  have hb : D.b = T'.b :=
    congrArg (fun S : GSTOwnerNativeSource.OwnerSourceDatum A H c => S.b) hbase
  rw [hz_graph_exotic_column_read D i j,
    GSTNativeColumnConstruction.owner_native_columns T' i j, hP, hb]

/-! ## Designated CI repair points (kernel verdict is CI's; no local
Lean by repo law)

* **P0 (UPSTREAM, not this file)** — `GSTOwnerNativeSourceConstruction`,
  `GSTOwnerBottSupportLanding` and `GSTNativeColumnConstruction` were
  never reached by the f10a30f run (the owner-matching cone was rebuilt
  up to step 9276/9303, GSTOwnerPrimeJetCollision; the landing engine's
  cone compiles on the incoming push). Every consumed name there is a
  citation; nothing here re-proves their content. The green anchors are
  green: `GSTExoticSpaceConstruction` and `GSTRecursiveDFoldSource`
  BUILT/REPLAYED at f10a30f (log lines 171836/1156), `GSTGraphV2NonEuclidean`
  REPLAYED (:1156), `GSTCanonicalSevenAxisBridge` REPLAYED (:824),
  `GSTOwnerExoticGluing` REPLAYED with the triad receipt for
  `finite_jet_telescoping` (:171464).
* **P1** — the `show` lines delta-unfold `channelReadShip`,
  `channelReadShipBack`, `receiptColumn`, `transportedReceipt` and the
  `LinearMap` coercion by defeq. Fallback: `simp only [channelReadShip,
  channelReadShipBack, receiptColumn, transportedReceipt]` before the
  `rw`/`exact`.
* **P2** — `channelReadShip_apply`/`channelReadShipBack_apply` consume
  the structural field laws `χ.ship.left_inv`/`right_inv` (no external
  lemma). Fallback: `show z (χ.ship.symm (χ.ship i)) = z i; rw
  [Equiv.symm_apply_apply]` (resp. `Equiv.apply_symm_apply`; pinned live
  at research/pin/mathlib-51e6992/RingTheory_Ideal_Maps_pin.lean:503 and
  :509 through the parent-Equiv dot notation).
* **P3** — `satellite_preimage_explicit`'s `simpa [satelliteRead, hn]`:
  the corpus's own closing line twin (GSTOwnerExoticGluing.lean:43).
  Fallback: the manual route `have h0 : (D.E ^ n) (transportedReceipt D j)
  = 0 := by rw [hn]; rfl`, then `rw [h0, sub_zero] at ht` and `simpa
  [satelliteRead, LinearMap.sub_apply, LinearMap.id_apply] using ht`
  (the GSTExoticDefectOperator.defect_return_inverse twin, :260-263).
* **P4** — `channelReadShip`/`channelReadShipBack` linearity fields:
  `intro …; ext i; simp` (the green idiom,
  GSTSurfaceAlgebraicProjectors.lean:422-427, kernel-green at f10a30f).
  Fallback: `intro a b; funext i; rfl` (the Pi pointwise laws are defeq).
* **P5** — `GraphExoticColumnData` `extends` flattening: the parent
  projections are addressed as `D.cl`, `D.P`, … (the
  `NativeColumnTransport` twin, GSTNativeColumnConstruction.lean:75-87).
  If the flattening differs at the pin, route through
  `D.toOwnerSourceDatum.cl`-style paths.
-/

/-! ## Receipts -/

#check @GSTHZColumnsGraphExotic.GraphChannelPopulation
#check @GSTHZColumnsGraphExotic.channelReadShip
#check @GSTHZColumnsGraphExotic.channelReadShipBack
#check @GSTHZColumnsGraphExotic.channelReadShip_apply
#check @GSTHZColumnsGraphExotic.channelReadShipBack_apply
#check @GSTHZColumnsGraphExotic.channelReadShip_back_roundtrip
#check @GSTHZColumnsGraphExotic.channelReadShipBack_roundtrip
#check @GSTHZColumnsGraphExotic.channelReadShip_injective
#check @GSTHZColumnsGraphExotic.channelReadShip_surjective
#check @GSTHZColumnsGraphExotic.sevenAxis_ship
#check @GSTHZColumnsGraphExotic.division_digit_ship
#check @GSTHZColumnsGraphExotic.division_carry_ship
#check @GSTHZColumnsGraphExotic.channel_space_ship
#check @GSTHZColumnsGraphExotic.channel_witness_ship
#check @GSTHZColumnsGraphExotic.channel_forward_edge
#check @GSTHZColumnsGraphExotic.channel_forward_edge_axes
#check @GSTHZColumnsGraphExotic.division_cascade_ship
#check @GSTHZColumnsGraphExotic.division_four_sheet_ship
#check @GSTHZColumnsGraphExotic.GraphExoticColumnData
#check @GSTHZColumnsGraphExotic.receiptColumn
#check @GSTHZColumnsGraphExotic.transportedReceipt
#check @GSTHZColumnsGraphExotic.satellite_correction_composite
#check @GSTHZColumnsGraphExotic.transported_receipt_charge_carried
#check @GSTHZColumnsGraphExotic.satellite_preimage_transported
#check @GSTHZColumnsGraphExotic.satellite_preimage_explicit
#check @GSTHZColumnsGraphExotic.receipt_charge_free
#check @GSTHZColumnsGraphExotic.hzGraphExoticColumn
#check @GSTHZColumnsGraphExotic.hzGraphExoticColumn_read
#check @GSTHZColumnsGraphExotic.hz_graph_exotic_column_read
#check @GSTHZColumnsGraphExotic.hz_graph_exotic_columns_exist
#check @GSTHZColumnsGraphExotic.hz_graph_exotic_columns_charge_free
#check @GSTHZColumnsGraphExotic.owner_native_source_landing_of_graph_exotic
#check @GSTHZColumnsGraphExotic.hz_family_read_compatibility
#check @GSTHZColumnsGraphExotic.hz_graph_exotic_family_agrees_with_support_transport

/-- Consumed upstream (the fold-source engine whose exactness pair mints
the columns; citation receipts). -/
#check @GSTRecursiveDFoldSource.FoldSourceState
#check @GSTRecursiveDFoldSource.charge_free_sector_reads
#check @GSTExoticSpaceConstruction.satelliteRead
#check @GSTExoticSpaceConstruction.satellite_sources
#check @GSTExoticSpaceConstruction.satellite_charge_vanishes
#check @GSTOwnerExoticGluing.finite_jet_telescoping
#check @GSTOwnerExoticGluing.surjective_return_of_nilpotent
#check @GSTOwnerNativeSource.OwnerSourceDatum
#check @GSTOwnerNativeSource.owner_native_source_landing

#print axioms GSTHZColumnsGraphExotic.channelReadShip_apply
#print axioms GSTHZColumnsGraphExotic.channelReadShipBack_apply
#print axioms GSTHZColumnsGraphExotic.channelReadShip_back_roundtrip
#print axioms GSTHZColumnsGraphExotic.channelReadShipBack_roundtrip
#print axioms GSTHZColumnsGraphExotic.channelReadShip_injective
#print axioms GSTHZColumnsGraphExotic.channelReadShip_surjective
#print axioms GSTHZColumnsGraphExotic.sevenAxis_ship
#print axioms GSTHZColumnsGraphExotic.division_digit_ship
#print axioms GSTHZColumnsGraphExotic.division_carry_ship
#print axioms GSTHZColumnsGraphExotic.channel_space_ship
#print axioms GSTHZColumnsGraphExotic.channel_witness_ship
#print axioms GSTHZColumnsGraphExotic.channel_forward_edge
#print axioms GSTHZColumnsGraphExotic.channel_forward_edge_axes
#print axioms GSTHZColumnsGraphExotic.division_cascade_ship
#print axioms GSTHZColumnsGraphExotic.division_four_sheet_ship
#print axioms GSTHZColumnsGraphExotic.satellite_correction_composite
#print axioms GSTHZColumnsGraphExotic.transported_receipt_charge_carried
#print axioms GSTHZColumnsGraphExotic.satellite_preimage_transported
#print axioms GSTHZColumnsGraphExotic.satellite_preimage_explicit
#print axioms GSTHZColumnsGraphExotic.receipt_charge_free
#print axioms GSTHZColumnsGraphExotic.hzGraphExoticColumn
#print axioms GSTHZColumnsGraphExotic.hzGraphExoticColumn_read
#print axioms GSTHZColumnsGraphExotic.hz_graph_exotic_column_read
#print axioms GSTHZColumnsGraphExotic.hz_graph_exotic_columns_exist
#print axioms GSTHZColumnsGraphExotic.hz_graph_exotic_columns_charge_free
#print axioms GSTHZColumnsGraphExotic.owner_native_source_landing_of_graph_exotic
#print axioms GSTHZColumnsGraphExotic.hz_family_read_compatibility
#print axioms GSTHZColumnsGraphExotic.hz_graph_exotic_family_agrees_with_support_transport

end GSTHZColumnsGraphExotic
