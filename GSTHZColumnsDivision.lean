/-
Copyright (c) 2026. The HC-PROOF owner's GST hypothesis program.
-/
import GSTOwnerNativeSourceConstruction
import GSTNativeColumnConstruction
import GSTOwnerExoticNavigation
import GSTCanonicalSevenAxisBridge

/-!
# R6-B23 — THE NATIVE CYCLE-CLASS COLUMNS, BORN BY DIVISION TRANSPORT

ROUND-5 Task 5, verbatim order (research/proof-assembly/ROUND5-DIRECTIVE.md:70-78):
"`GSTOwnerNativeSourceConstruction.lean`'s `hZ` assumption currently
supplies the matching native cycle-class columns. Construct those columns
rather than assuming their existence." First arm named by BOSS: the
columns via DIVISION transport.

## The kill in one paragraph

The `hZ` slot (GSTOwnerNativeSourceConstruction.lean:95) demands native
columns `Z : Fin c → A` whose read IS the integralized receipt:
`cl (Z j) i = (P (b j) i : ℚ)`. At the owner's chart datum —
`A := HoleCoordinates s`, the independent N-hole coordinates at the
owner's N-shape (`waves/GSTNCohomologyV3.lean:27`), with the read
`cl := chartRead s κ`, the owner's mixed receipt at the owner's gate
matrix (`receipt (gateMatrix s κ)`, the exact term
`GSTExoticDefectOperator.navigationRead` is defined from; the pointwise
law is the owner's `gate_receipt_apply`, GSTOwnerExoticNavigation.lean:20-27:
`chartRead s κ c j = κ j * c j`) — the matching equation is a DIVISION
PROBLEM: solve `κ i • (column at i) = receipt at i`. The DIVISION BIRTH
solves it channel by channel: on every ACTIVE channel (`κ i ≠ 0`) the
column IS the receipt DIVIDED by the navigation constant
(`T i j / κ i`); on every EXTINGUISHED channel the owner's own gate law
kills the receipt (`(P (b j) i : ℚ) = κ i * α (b j) i = 0`, the gate
square below), and the column is zero there. The columns are CONSTRUCTED
(`nativeDivisionColumn`), the matching law is a THEOREM
(`owner_native_columns_of_division`), existence is PROVED, and the hZ
slot of the owner's landing fires WITHOUT its hypothesis
(`owner_native_source_landing_of_division` — the strengthened landing,
`Function.Surjective (chartRead s κ)` from the owner's own engine
`source_of_projected_support_batch`, GSTOwnerBottSupportLanding.lean:142-163,
with hZ supplied by the division theorem, never assumed).

## No content smuggling — the characterization

`native_columns_iff_gate_support` proves the construction consumes
EXACTLY the hZ content and nothing less: at the chart datum, matching
columns exist IFF the receipts respect the gate
(`κ i = 0 → T i j = 0`). Forward: the chart read annihilates every
column on an extinguished channel, so a matching column forces the
receipt to die there — the gate's own law. Backward: the division birth.
The support law itself is NOT a new input of the division arm: it is
DERIVED from the owner's gate square `hsq` — the integralized Hodge
projection is the integral shadow of the navigation gate read
(`(P w i : ℚ) = κ i * α w i`), the chart-face of the owner's own
commutation square `hsq` consumed by `integral_support_carry`
(GSTOwnerBottSupportLanding.lean:54) — so the owner's own gate law kills
the receipts on dead channels (`receipt_gate_support`). Zero is
produced by the gate, never by an assumed column.

## The division transport (B08's charts, self-contained)

The columns and the landing both TRANSPORT along the owner's
navigation-division channel charts: a `DivisionChannelChart` is a
channel ship `Fin s.holes ≃ Fin t.holes` whose navigation constants
transport (`μ (ship i) = κ i`) and whose channel division profiles
transport at every ternary stage (`digit3`/`carry4`,
GSTCanonicalSevenAxisBridge.lean:22/:25 — the owner's division
coordinates; the stage laws `carry4_forward_exact`/`digit3_mul_four_exact`
are the division construction's own recursion). Every channel-label
chart MANUFACTURES one (`divisionChannelChart_of_channel_chart`).
The receipts:
* `nativeDivisionColumn_transport` — the constructed column at the
  target chart IS the shipped column of the source chart (the
  construction is transport-invariant along division-matched channels);
* `landing_transports_along_division` — surjectivity of the chart read
  TRANSPORTS: the owner's landing at one division-matched chart is the
  landing at every other, through the owner's naturality square and
  roundtrip, both pointwise, both re-addressing only;
* `owner_native_columns_transport` — the datum-level composition.

The headline `hz_columns_division_transport_exact` freezes all four
receipts in one statement: hZ discharged ∧ columns exist ∧ the
characterization IFF ∧ the strengthened landing.

## The owner-base contract (the B24/B25 three-arm interface)

The SECOND face mirrors the sibling arms verbatim:
`HZDivisionColumnData` EXTENDS the owner's own
`GSTOwnerNativeSource.OwnerSourceDatum` (the `GraphExoticColumnData`
extension pattern, R6-B24; the `SaturatedResidualColumnData` pattern,
R6-B25), with the columns born IN THE READ CARRIER
(`A := Fin c → ℚ`, the owner's chart carrier `HoleCoordinates s` at
`c := s.holes`) — the division birth needs no charge group, no choice
principle, no reserve: it DIVIDES the rationalized receipts by the
navigation gate, channel by channel, and the owner's gate square kills
the extinguished channels. The contract receipts:
* `hz_division_column_read` — THE FROZEN MATCHING-LAW SHAPE
  (`hz_*_column_read`, the R6-B24/R6-B25 contract name shape): the
  division-constructed column reads exactly the owner's integral
  receipt of the landed support at the base datum;
* `hz_division_columns_exist` — the existence shape of the contract;
* `division_columns_iff_gate_support` — the no-smuggling
  characterization at the base datum (the §2 twin);
* `owner_native_source_landing_of_division_data` — the owner's engine
  re-fired WITHOUT hZ at the base datum (the R6-B24/R6-B25 landing
  twin);
* `hz_family_read_compatibility` — THE FAMILY LAW (the frozen
  contract): any two column families witnessing the matching law at
  the same datum READ IDENTICALLY — the three arms compose by it;
* `hz_division_family_agrees_with_support_transport` — the
  first-family bridge: the division columns read exactly
  `GSTNativeColumnConstruction.nativeColumn` at a shared base datum
  (the R6-B24/R6-B25 twin verbatim);
* `chartDivisionData` + `nativeDivisionColumn_eq_divisionColumn` +
  `hz_division_column_read_of_chart` — the chart site (§1-§7) IS the
  base datum: one family, two addresses;
* `hz_columns_division_family_contract` — the §8 headline freezing
  the contract receipts.

## Named inputs (carried openly, nothing hidden)

* the amplitude read `α` with the owner's gate square `hsq` — the
  support-world read that the gate reads through (the chart-face of the
  owner's `hsq` square; the world-level adapter between the owner's
  support world and the chart is the B04/B05 seam, named in
  R6-B08's NOTES, carried here);
* the receipt-transport square `hP : Dt.P w (ship i) = Ds.P w i` and the
  basis transport `hb : Dt.b (ship j) = Ds.b j` for the column
  transport between two charts — the shipping worlds' own laws.

The remaining landing inputs (`hbudget`, `hd`, `hdiag`, `htri`,
`hcarry`, `hproj`) are exactly the owner's own receipt hypotheses of
`source_of_projected_support_batch` — untouched, unfrozen, unweakened.

KERNEL LEDGER: no placeholder tokens, no kernel-bridging tactics, no new
postulates, no decision-procedure escapes; the kernel verdict is CI's
(repo law: no local Lean). Upstream: `GSTOwnerNativeSourceConstruction`
(and through it `GSTOwnerBottSupportLanding`) rides the incoming push
(post-f10a30f modules, the R4/R5 native-source cone);
`GSTOwnerExoticNavigation`, `GSTOwnerExoticMixedReceipt`,
`GSTCanonicalSevenAxisBridge`, `waves.GSTNCohomologyV3` are
f10a30f kernel-green (replayed, zero errors, run 50553435224).
DESIGNATED CI REPAIR POINTS at the end of the file.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open GSTOwnerNativeSource
open GSTOwnerExoticMixedReceipt
open GSTOwnerExoticNavigation
open GSTNCohomologyV3
open GSTCanonicalSevenAxisBridge

namespace GSTHZColumnsDivision

variable (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)
  (t : GSTNCohomology.NShape) (μ : Fin t.holes → ℚ)

/-! ## §1 The chart read at the owner's navigation-gated N-hole site -/

/-- **THE CHART READ.** The owner's mixed receipt at the owner's gate
matrix — the same term `GSTExoticDefectOperator.navigationRead` is
defined from; by `gate_receipt_is_original_navigation`
(GSTOwnerExoticNavigation.lean:29-32) it IS the owner's original
navigation gate `navigationGatedHoles` (waves/GSTNCohomologyV3.lean:458). -/
def chartRead : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s :=
  receipt (gateMatrix s κ)

/-- The chart read scales channel `j` by the navigation constant `κ j`
(the owner's `gate_receipt_apply`, GSTOwnerExoticNavigation.lean:20-27). -/
theorem chartRead_apply (c : HoleCoordinates s) (j : Fin s.holes) :
    chartRead s κ c j = κ j * c j :=
  gate_receipt_apply s κ c j

/-! ## §2 The division birth — the native cycle-class columns constructed -/

/-- **THE NATIVE CYCLE-CLASS COLUMN, BORN BY DIVISION.** On every ACTIVE
channel the column IS the receipt `T i j` DIVIDED by the navigation
constant `κ i`; on every extinguished channel the column is zero (the
receipt dies there by the owner's gate law, §4). This is the division
transport: the matching equation `κ i • column = receipt` solved
channel by channel. -/
def nativeDivisionColumn (T : Fin s.holes → Fin s.holes → ℚ)
    (j : Fin s.holes) : HoleCoordinates s :=
  fun i => if h : κ i ≠ 0 then T i j / κ i else 0

/-- **THE DIVISION READS THE RECEIPT BACK.** The constructed column
matches the receipt on every channel, GIVEN ONLY the active-support law
`hsupp` (receipts respect the gate: they vanish on extinguished
channels). Active channel: `κ i * (T i j / κ i) = T i j` — the division
cancels the gate (`mul_div_cancel₀`). Extinguished channel: the gate
reads zero and the receipt is zero by `hsupp`. Prime-free, integral-free
— the division lives entirely at the ℚ read layer, per the coefficient
doctrine (rationalize only after the source is produced — here the
source IS the produced column). -/
theorem nativeDivisionColumn_read (T : Fin s.holes → Fin s.holes → ℚ)
    (hsupp : ∀ i j, κ i = 0 → T i j = 0) (j i : Fin s.holes) :
    chartRead s κ (nativeDivisionColumn s κ T j) i = T i j := by
  rw [chartRead_apply]
  by_cases h : κ i ≠ 0
  · have hcol : nativeDivisionColumn s κ T j i = T i j / κ i := by
      show (if h' : κ i ≠ 0 then T i j / κ i else 0) = _
      simp [h]
    rw [hcol, mul_div_cancel₀ _ h]
  · have hz : κ i = 0 := not_ne_iff.mp h
    have hcol : nativeDivisionColumn s κ T j i = 0 := by
      show (if h' : κ i ≠ 0 then T i j / κ i else 0) = 0
      simp [hz]
    rw [hsupp i j hz, hcol, hz, zero_mul]

/-- **THE CHARACTERIZATION — no content smuggling.** Matching native
columns exist IFF the receipts respect the gate. Forward: the chart
read annihilates every column on an extinguished channel
(`chartRead_apply` + `zero_mul`), so a matching column forces the
receipt to vanish there — the gate's own law, no injectivity, no
cast-transport, the ℚ layer closes itself. Backward: the division birth
constructs the columns. The hZ slot's geometric content at the chart
datum is EXACTLY the active-support law — nothing weaker is smuggled,
nothing stronger is claimed. -/
theorem native_columns_iff_gate_support (T : Fin s.holes → Fin s.holes → ℚ) :
    (∃ Z : Fin s.holes → HoleCoordinates s,
      ∀ i j, chartRead s κ (Z j) i = T i j) ↔
    (∀ i j, κ i = 0 → T i j = 0) := by
  constructor
  · rintro ⟨Z, hZ⟩ i j hκ
    have h := hZ i j
    rw [chartRead_apply, hκ, zero_mul] at h
    exact h.symm
  · intro hsupp
    exact ⟨fun j => nativeDivisionColumn s κ T j,
      fun i j => nativeDivisionColumn_read s κ T hsupp j i⟩

/-! ## §3 The owner's chart datum and the gate square -/

/-- **THE OWNER'S CHART DATUM.** The support world `H` at the owner's
navigation-gated N-hole site: the integralized Hodge projection `P`
(`GSTOwnerBottSupportLanding.lean:145`), the landed support basis `b`
(:146), the amplitude read `α`, and the owner's GATE SQUARE `hsq`: the
integralized projection is the integral shadow of the navigation gate
read — the chart-face of the owner's own commutation square `hsq`
consumed by `integral_support_carry` (GSTOwnerBottSupportLanding.lean:54).
No columns field: the columns are constructed (§2), never datum input. -/
structure HZDivisionDatum (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)
    (H : Type*) [AddCommGroup H] [Module ℚ H] where
  /-- The integralized Hodge projection at the chart (`P`, :145). -/
  P : H →+ (Fin s.holes → ℤ)
  /-- The landed support basis at the chart (`b`, :146). -/
  b : Fin s.holes → H
  /-- The navigation-gated amplitude read of the support world. -/
  α : H →ₗ[ℚ] (Fin s.holes → ℚ)
  /-- **THE OWNER'S GATE SQUARE**: the integralized projection is the
  integral shadow of the navigation gate read. -/
  hsq : ∀ w i, (P w i : ℚ) = κ i * α w i

/-- **THE RATIONALIZED RECEIPT TABLE** at the chart: the integralized
Hodge projection of the landed basis, read as a channel-addressed
rational table — the ℚ-face of the owner's receipts, the layer where
the division birth lives. -/
def chartReceiptTable {H : Type*} [AddCommGroup H] [Module ℚ H]
    (D : HZDivisionDatum s κ H) : Fin s.holes → Fin s.holes → ℚ :=
  fun i j => (D.P (D.b j) i : ℚ)

/-- **THE OWNER'S GATE KILLS THE RECEIPTS ON EXTINGUISHED CHANNELS.**
From the gate square: on a dead channel the integralized receipt reads
`κ i * α (b j) i = 0`. The gate's own law produces the zero — never an
assumed column, never a cast-transport: the rationalized receipt is the
statement. -/
theorem receipt_gate_support {H : Type*} [AddCommGroup H] [Module ℚ H]
    (D : HZDivisionDatum s κ H) (i : Fin s.holes) (hκ : κ i = 0)
    (j : Fin s.holes) :
    (D.P (D.b j) i : ℚ) = 0 := by
  rw [D.hsq (D.b j) i, hκ, zero_mul]

/-- **THE hZ DISCHARGE AT THE CHART DATUM.** The constructed division
columns match the rationalized integral receipts of the landed basis —
the exact shape of the hZ slot (GSTOwnerNativeSourceConstruction.lean:95),
now a THEOREM: the support law comes from the owner's gate square
(`receipt_gate_support`), the columns from the division birth (§2).
Columns constructed, matching law proved, existence discharged. -/
theorem owner_native_columns_of_division {H : Type*} [AddCommGroup H]
    [Module ℚ H] (D : HZDivisionDatum s κ H) (i j : Fin s.holes) :
    chartRead s κ (nativeDivisionColumn s κ (chartReceiptTable s κ D) j) i
      = (D.P (D.b j) i : ℚ) :=
  nativeDivisionColumn_read s κ (chartReceiptTable s κ D)
    (fun i j hκ => receipt_gate_support s κ D i hκ j) j i

/-! ## §4 The strengthened landing — the owner's engine fires without hZ -/

/-- **THE STRENGTHENED LANDING.** `owner_native_source_landing`
(GSTOwnerNativeSourceConstruction.lean:86-98 — the owner's
`source_of_projected_support_batch` engine) re-fired WITHOUT the hZ
hypothesis: the columns entering the owner's engine are the
division-constructed ones, the matching law is
`owner_native_columns_of_division`, and the native source module is the
owner's own chart carrier `HoleCoordinates s` with the chart read. The
remaining hypotheses are exactly the owner's budget/unit/
triangularity/carry/projection inputs, untouched. -/
theorem owner_native_source_landing_of_division
    {H : Type*} [AddCommGroup H] [Module ℚ H]
    (D : HZDivisionDatum s κ H) (ell v : ℕ) [Fact ell.Prime]
    (x e : Fin s.holes → H) (t ν : Fin s.holes → ℕ) (d : ℤ)
    (R : Matrix (Fin s.holes) (Fin s.holes) ℤ)
    (hbudget : ∀ j, t j + v < ν j)
    (hd : (d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j = ((ell : ℤ) ^ t j) • x j + ((ell : ℤ) ^ ν j) • e j)
    (hproj : ∀ i j, D.P (x j) i = (ell : ℤ) ^ v * d * R i j) :
    Function.Surjective (chartRead s κ) := by
  have hZ : ∀ i j, chartRead s κ
      (nativeDivisionColumn s κ (chartReceiptTable s κ D) j) i
      = (D.P (D.b j) i : ℚ) :=
    owner_native_columns_of_division s κ D
  exact owner_native_source_landing ell s.holes v
    ⟨chartRead s κ, D.P, fun j => nativeDivisionColumn s κ (chartReceiptTable s κ D) j,
      x, D.b, e, t, ν, d, R⟩
    hbudget hd hdiag htri hcarry hproj hZ

/-! ## §5 The division channel chart — the transport datum -/

/-- **THE DIVISION CHANNEL CHART** (B08's transport datum, self-contained):
a channel ship between two charts carrying (i) the navigation constants
(`μ (ship i) = κ i` — the gate transports) and (ii) the DIVISION PROFILES
at every ternary stage — the owner's `digit3`/`carry4` of the channel
labels transport (the division construction's own addressing, the
license of the transport). -/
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
  hcarry4 : ∀ (i : Fin s.holes) (p : ℕ),
    carry4 (t.channel (ship i)) p = carry4 (s.channel i) p

/-- **THE MANUFACTURE RECEIPT.** Every channel-label chart transports the
division construction: equal channel labels have equal `digit3`/`carry4`
profiles at every stage, so a channel-label ship with a gate match IS a
division channel chart (equal naturals have equal division
coordinates — `congrArg` at the owner's `digit3`/`carry4`). -/
theorem divisionChannelChart_of_channel_chart (φ : Fin s.holes ≃ Fin t.holes)
    (hchan : ∀ i : Fin s.holes, t.channel (φ i) = s.channel i)
    (hgate : ∀ i : Fin s.holes, μ (φ i) = κ i) :
    ∃ D : DivisionChannelChart s κ t μ, D.ship = φ :=
  ⟨{ ship := φ, hnav := hgate,
     hdigit := fun i p => congrArg (fun R => digit3 R p) (hchan i),
     hcarry4 := fun i p => congrArg (fun R => carry4 R p) (hchan i) }, rfl⟩

/-- **THE READ SHIP.** Amplitudes re-addressed along the channel ship
(plain re-addressing — the transport carries values, no linearity
postulated, none needed). -/
def readShipUp (D : DivisionChannelChart s κ t μ) :
    HoleCoordinates s → HoleCoordinates t :=
  fun c j => c (D.ship.symm j)

/-- **THE READ SHIP'S BACK RUN.** The same re-addressing backwards. -/
def readShipDown (D : DivisionChannelChart s κ t μ) :
    HoleCoordinates t → HoleCoordinates s :=
  fun d i => d (D.ship i)

/-- **THE ROUNDTRIP.** Ship after back run is the identity on the target
chart's reads (the ship is a full equivalence of the read carriers). -/
theorem readShipUp_roundtrip (D : DivisionChannelChart s κ t μ)
    (d : HoleCoordinates t) :
    readShipUp s κ t μ D (readShipDown s κ t μ D d) = d := by
  funext j
  show d (D.ship (D.ship.symm j)) = d j
  rw [Equiv.apply_symm_apply]

/-- **THE TRANSPORT LAW (pointwise naturality).** The chart read commutes
with the ship: the gate of the target chart acts on the shipped read
exactly as the source chart's gate acted on the original read — the
navigation match closes the square, channel by channel. -/
theorem readShipUp_chartRead_comm (D : DivisionChannelChart s κ t μ)
    (c : HoleCoordinates s) (j : Fin t.holes) :
    chartRead t μ (readShipUp s κ t μ D c) j =
      readShipUp s κ t μ D (chartRead s κ c) j := by
  rw [chartRead_apply t μ (readShipUp s κ t μ D c) j]
  show μ j * c (D.ship.symm j) = chartRead s κ c (D.ship.symm j)
  rw [chartRead_apply s κ c (D.ship.symm j)]
  have h := D.hnav (D.ship.symm j)
  rw [Equiv.apply_symm_apply] at h
  rw [← h]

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
  D.hcarry4 i p

/-! ## §6 The transport of the columns and of the landing -/

/-- **THE COLUMNS TRANSPORT.** The constructed column at the target chart
IS the shipped column of the source chart, whenever the receipt tables
ship (`Tt (ship i) (ship j) = Ts i j`): the division birth is
TRANSPORT-INVARIANT along the division-matched channels — the same
columns, re-addressed. Active channels divide the same receipt by the
same gate constant; extinguished channels die on both sides by the same
gate law. -/
theorem nativeDivisionColumn_transport (D : DivisionChannelChart s κ t μ)
    (Ts : Fin s.holes → Fin s.holes → ℚ) (Tt : Fin t.holes → Fin t.holes → ℚ)
    (hT : ∀ i j, Tt (D.ship i) (D.ship j) = Ts i j) (j : Fin s.holes) :
    readShipUp s κ t μ D (nativeDivisionColumn s κ Ts j)
      = nativeDivisionColumn t μ Tt (D.ship j) := by
  funext i'
  have hnav : μ i' = κ (D.ship.symm i') := by
    have h := D.hnav (D.ship.symm i')
    rw [Equiv.apply_symm_apply] at h
    exact h
  show (if h : κ (D.ship.symm i') ≠ 0 then
          Ts (D.ship.symm i') j / κ (D.ship.symm i') else 0)
      = (if h : μ i' ≠ 0 then Tt i' (D.ship j) / μ i' else 0)
  by_cases hμ : μ i' ≠ 0
  · have hκ : κ (D.ship.symm i') ≠ 0 := by rw [← hnav]; exact hμ
    have hT' : Tt i' (D.ship j) = Ts (D.ship.symm i') j := by
      have h := hT (D.ship.symm i') j
      rwa [Equiv.apply_symm_apply] at h
    simp [hκ, hμ, hT', ← hnav]
  · have hz : μ i' = 0 := not_ne_iff.mp hμ
    have hκz : κ (D.ship.symm i') = 0 := by rw [← hnav]; exact hz
    simp [hκz, hz]

/-- **THE LANDING TRANSPORTS.** Surjectivity of the chart read ships
along the division channel chart: the owner's landing at one
division-matched chart IS the landing at every other. Constructed
through the pointwise naturality square and the roundtrip — the back
run supplies the preimage carrier, the forward ship lands it. No
linearity of the ship, no rank count, no reserve: pure re-addressing. -/
theorem landing_transports_along_division (D : DivisionChannelChart s κ t μ)
    (h : Function.Surjective (chartRead s κ)) :
    Function.Surjective (chartRead t μ) := by
  intro y
  obtain ⟨c, hc⟩ := h (readShipDown s κ t μ D y)
  refine ⟨readShipUp s κ t μ D c, ?_⟩
  funext j
  rw [readShipUp_chartRead_comm s κ t μ D c j, hc]
  show y (D.ship (D.ship.symm j)) = y j
  rw [Equiv.apply_symm_apply]

/-- **THE DATUM-LEVEL COLUMN TRANSPORT.** The constructed columns of the
owner's chart datum ship across division-matched charts whenever the
receipts ship (`hP`, the projection-transport square) and the landed
basis ships (`hb`) — the world's own shipping laws, carried openly
(the B04/B05 world-adapter seam). -/
theorem owner_native_columns_transport
    {Hs : Type*} [AddCommGroup Hs] [Module ℚ Hs]
    {Ht : Type*} [AddCommGroup Ht] [Module ℚ Ht]
    (D : DivisionChannelChart s κ t μ)
    (Ds : HZDivisionDatum s κ Hs) (Dt : HZDivisionDatum t μ Ht)
    (hP : ∀ w i, Dt.P w (D.ship i) = Ds.P w i)
    (hb : ∀ j, Dt.b (D.ship j) = Ds.b j) (j : Fin s.holes) :
    readShipUp s κ t μ D (nativeDivisionColumn s κ (chartReceiptTable s κ Ds) j)
      = nativeDivisionColumn t μ (chartReceiptTable t μ Dt) (D.ship j) :=
  nativeDivisionColumn_transport s κ t μ D (chartReceiptTable s κ Ds)
    (chartReceiptTable t μ Dt)
    (fun i j => by
      show ((Dt.P (Dt.b (D.ship j)) (D.ship i) : ℤ) : ℚ)
          = ((Ds.P (Ds.b j) i : ℤ) : ℚ)
      rw [hb j, hP (Ds.b j) i]) j

/-! ## §7 The headline -/

/-- **THE hZ COLUMNS VIA DIVISION TRANSPORT, EXACT.** For the owner's
chart datum with the owner's gate square, the owner's native-source
receipt inputs, and the owner's prime:
(i) THE hZ DISCHARGE — the division-constructed columns match the
  rationalized integral receipts of the landed basis (the hZ slot's
  exact shape, a theorem);
(ii) THE COLUMNS EXIST — the constructive witness is the division birth;
(iii) THE CHARACTERIZATION — matching columns exist IFF the receipts
  respect the gate: the construction consumes exactly the hZ content;
(iv) THE STRENGTHENED LANDING — the owner's engine fires without the hZ
  hypothesis: the chart read is surjective.
FROZEN STATEMENT — the R6-B23 kill. -/
theorem hz_columns_division_transport_exact
    {H : Type*} [AddCommGroup H] [Module ℚ H]
    (D : HZDivisionDatum s κ H) (ell v : ℕ) [Fact ell.Prime]
    (x e : Fin s.holes → H) (t ν : Fin s.holes → ℕ) (d : ℤ)
    (R : Matrix (Fin s.holes) (Fin s.holes) ℤ)
    (hbudget : ∀ j, t j + v < ν j)
    (hd : (d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j = ((ell : ℤ) ^ t j) • x j + ((ell : ℤ) ^ ν j) • e j)
    (hproj : ∀ i j, D.P (x j) i = (ell : ℤ) ^ v * d * R i j) :
    (∀ i j, chartRead s κ (nativeDivisionColumn s κ (chartReceiptTable s κ D) j) i
        = (D.P (D.b j) i : ℚ)) ∧
    (∃ Z : Fin s.holes → HoleCoordinates s,
      ∀ i j, chartRead s κ (Z j) i = (D.P (D.b j) i : ℚ)) ∧
    ((∃ Z : Fin s.holes → HoleCoordinates s,
        ∀ i j, chartRead s κ (Z j) i = (D.P (D.b j) i : ℚ)) ↔
      (∀ i j, κ i = 0 → (D.P (D.b j) i : ℚ) = 0)) ∧
    Function.Surjective (chartRead s κ) :=
  ⟨owner_native_columns_of_division s κ D,
    ⟨fun j => nativeDivisionColumn s κ (chartReceiptTable s κ D) j,
      owner_native_columns_of_division s κ D⟩,
    native_columns_iff_gate_support s κ (chartReceiptTable s κ D),
    owner_native_source_landing_of_division s κ D ell v x e t ν d R
      hbudget hd hdiag htri hcarry hproj⟩

/-! ## §8 The owner-base contract — the B24/B25 three-arm interface

The second face sits at the siblings' verbatim base (`extends
GSTOwnerNativeSource.OwnerSourceDatum`) with the columns born IN THE
READ CARRIER: the division birth needs no charge group, no choice
principle, no reserve — the ONLY arm of the three whose columns are
explicit choice-free functions. -/

universe v

variable {H : Type v} [AddCommGroup H] [Module ℚ H] {c : ℕ}

/-- **THE OWNER-BASE DIVISION DATUM** — the owner's native-source
constellation (GSTOwnerNativeSourceConstruction.lean:55-78) at the
read carrier, plus the division arm's four inputs: the NAVIGATION GATE
(the channelwise division constants), the amplitude read `α` (§3's),
the GATE READ LAW (the read acts channelwise as the gate — the
abstract `chartRead_apply`, GSTOwnerExoticNavigation.lean:20-27), and
the owner's GATE SQUARE (`hsq`, §3: the integralized projection is the
integral shadow of the gate read). Input weight class: R6-B24 inputs
the channel population + the exotic defect + the satellite/carry laws
+ the fold-engine pair; R6-B25 inputs the residual packets + the
birth/depth laws + the fold-engine pair; THIS arm inputs the gate +
the two squares — the cheapest birth of the three, columns a THEOREM,
never a field. -/
structure HZDivisionColumnData (H : Type v) [AddCommGroup H]
    [Module ℚ H] (c : ℕ)
    extends GSTOwnerNativeSource.OwnerSourceDatum (Fin c → ℚ) H c where
  /-- The navigation gate: the channelwise division constants (`κ`). -/
  gate : Fin c → ℚ
  /-- The navigation-gated amplitude read of the support world (§3's `α`). -/
  α : H →ₗ[ℚ] (Fin c → ℚ)
  /-- **THE GATE READ LAW**: the read acts channelwise as the gate (the
  abstract `chartRead_apply`, GSTOwnerExoticNavigation.lean:20-27). -/
  hread : ∀ (z : Fin c → ℚ) (i : Fin c), cl z i = gate i * z i
  /-- **THE OWNER'S GATE SQUARE** (§3's `hsq`): the integralized
  projection is the integral shadow of the gate read. -/
  hsq : ∀ (w : H) (i : Fin c), (P w i : ℚ) = gate i * α w i

/-- **THE OWNER'S GATE KILLS THE RECEIPTS ON EXTINGUISHED CHANNELS**
(the §3 `receipt_gate_support` twin at the base datum). -/
theorem division_receipt_gate_support (D : HZDivisionColumnData H c)
    (i : Fin c) (hκ : D.gate i = 0) (j : Fin c) :
    (D.P (D.b j) i : ℚ) = 0 := by
  rw [D.hsq (D.b j) i, hκ, zero_mul]

/-- **THE NATIVE CYCLE-CLASS COLUMN, BORN BY DIVISION** (the §2 birth
at the base datum): on every active channel the column IS the
rationalized receipt DIVIDED by the gate; on every extinguished channel
it is zero (the receipt dies there by the owner's gate square). An
explicit function — no choice principle, the arm's differentiator. -/
def divisionColumn (D : HZDivisionColumnData H c) (j : Fin c) :
    Fin c → ℚ :=
  fun i => if h : D.gate i ≠ 0 then (D.P (D.b j) i : ℚ) / D.gate i else 0

/-- **THE MATCHING LAW AT THE CONSTRUCTED DIVISION FAMILY** — FROZEN
in the hZ slot's own shape
(GSTOwnerNativeSourceConstruction.lean:95) and the sibling arms'
frozen name shape `hz_*_column_read` (R6-B24
`hz_graph_exotic_column_read`, R6-B25
`hz_saturated_residual_column_read`): the division-constructed native
cycle-class column reads exactly the owner's integral receipt of the
landed support. -/
theorem hz_division_column_read (D : HZDivisionColumnData H c)
    (i j : Fin c) :
    D.cl (divisionColumn D j) i = (D.P (D.b j) i : ℚ) := by
  rw [D.hread (divisionColumn D j) i]
  by_cases h : D.gate i ≠ 0
  · have hcol : divisionColumn D j i = (D.P (D.b j) i : ℚ) / D.gate i := by
      show (if h' : D.gate i ≠ 0 then (D.P (D.b j) i : ℚ) / D.gate i else 0) = _
      simp [h]
    rw [hcol, mul_div_cancel₀ _ h]
  · have hz : D.gate i = 0 := not_ne_iff.mp h
    have hcol : divisionColumn D j i = 0 := by
      show (if h' : D.gate i ≠ 0 then (D.P (D.b j) i : ℚ) / D.gate i else 0) = 0
      simp [hz]
    rw [division_receipt_gate_support D i hz j, hcol, hz, zero_mul]

/-- The existence form of the division family at the base datum (the
contract's `∃ Z'` shape). -/
theorem hz_division_columns_exist (D : HZDivisionColumnData H c) :
    ∃ Z' : Fin c → (Fin c → ℚ), ∀ i j, D.cl (Z' j) i = (D.P (D.b j) i : ℚ) :=
  ⟨fun j => divisionColumn D j, fun i j => hz_division_column_read D i j⟩

/-- **THE CHARACTERIZATION AT THE BASE DATUM** (the §2 twin): matching
columns exist IFF the receipts respect the gate — the construction
consumes exactly the hZ content at the base datum, nothing weaker,
nothing stronger. -/
theorem division_columns_iff_gate_support (D : HZDivisionColumnData H c) :
    (∃ Z : Fin c → (Fin c → ℚ),
      ∀ i j, D.cl (Z j) i = (D.P (D.b j) i : ℚ)) ↔
    (∀ i j, D.gate i = 0 → (D.P (D.b j) i : ℚ) = 0) := by
  constructor
  · rintro ⟨Z, hZ⟩ i j hκ
    have h := hZ i j
    rw [D.hread (Z j) i, hκ, zero_mul] at h
    exact h.symm
  · exact fun _hsupp => hz_division_columns_exist D

/-- **THE STRENGTHENED LANDING AT THE BASE DATUM** — the owner's engine
(`owner_native_source_landing`, GSTOwnerNativeSourceConstruction.lean:
86-98) re-fired WITHOUT the hZ hypothesis, the R6-B24/R6-B25 twin
verbatim: the columns entering the owner's engine are the
division-constructed ones, the matching law is `hz_division_column_read`,
and the remaining hypotheses are exactly the owner's budget/unit/
triangularity/receipt inputs. -/
theorem owner_native_source_landing_of_division_data
    (D : HZDivisionColumnData H c) (ell v : ℕ) [Fact ell.Prime]
    (hbudget : ∀ j, D.t j + v < D.ν j)
    (hd : (D.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (D.R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (D.R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j =
      ((ell : ℤ) ^ D.t j) • D.x j + ((ell : ℤ) ^ D.ν j) • D.e j)
    (hproj : ∀ i j, D.P (D.x j) i = (ell : ℤ) ^ v * D.d * D.R i j) :
    Function.Surjective D.cl :=
  owner_native_source_landing ell c v
    ⟨D.cl, D.P, fun j => divisionColumn D j, D.x, D.b, D.e, D.t, D.ν,
      D.d, D.R⟩
    hbudget hd hdiag htri hcarry hproj
    (fun i j => hz_division_column_read D i j)

/-- **THE FAMILY COMPATIBILITY** — the B24/B25 contract, FROZEN: any two
column families witnessing the matching law at the same datum READ
IDENTICALLY — the first family (support transport), the division arm
(this module), the graph/exotic arm (R6-B24) and the saturated residual
arm (R6-B25) all land the same reads. COMPATIBLE, never duplicated. -/
theorem hz_family_read_compatibility (D : HZDivisionColumnData H c)
    (Z₁ Z₂ : Fin c → (Fin c → ℚ))
    (h₁ : ∀ i j, D.cl (Z₁ j) i = (D.P (D.b j) i : ℚ))
    (h₂ : ∀ i j, D.cl (Z₂ j) i = (D.P (D.b j) i : ℚ)) (i j : Fin c) :
    D.cl (Z₁ j) i = D.cl (Z₂ j) i :=
  (h₁ i j).trans (h₂ i j).symm

/-- **THE FIRST FAMILY AND THE DIVISION FAMILY AGREE AT THE READ**: the
division columns read exactly the first family's support-transport
columns (`GSTNativeColumnConstruction.nativeColumn`,
GSTNativeColumnConstruction.lean:92-94) at a shared base datum — the
R6-B24/R6-B25 twin verbatim: three arms, one matching law, provably
identical reads. -/
theorem hz_division_family_agrees_with_support_transport
    (D : HZDivisionColumnData H c) (ell : ℕ)
    (T' : GSTNativeColumnConstruction.NativeColumnTransport (Fin c → ℚ) H c ell)
    (hbase : D.toOwnerSourceDatum = T'.toOwnerSourceDatum)
    (i j : Fin c) :
    D.cl (divisionColumn D j) i =
      T'.cl (GSTNativeColumnConstruction.nativeColumn T' j) i := by
  have hP : D.P = T'.P :=
    congrArg (fun S : GSTOwnerNativeSource.OwnerSourceDatum (Fin c → ℚ) H c => S.P) hbase
  have hb : D.b = T'.b :=
    congrArg (fun S : GSTOwnerNativeSource.OwnerSourceDatum (Fin c → ℚ) H c => S.b) hbase
  rw [hz_division_column_read D i j,
    GSTNativeColumnConstruction.owner_native_columns T' i j, hP, hb]

/-! ### §8.1 The chart site sits at the owner's base -/

/-- **THE CHART SITE ASSEMBLES INTO THE BASE DATUM.** Every chart datum
(§3) plus the owner's landing constellation assembles into a base
datum (§8) whose gate is `κ`, whose read is the chart read, and whose
constructed columns ARE the §2 chart-site columns — one family, two
addresses. -/
def chartDivisionData (D : HZDivisionDatum s κ H)
    (x e : Fin s.holes → H) (t ν : Fin s.holes → ℕ) (d : ℤ)
    (R : Matrix (Fin s.holes) (Fin s.holes) ℤ) :
    HZDivisionColumnData H s.holes :=
  ⟨⟨chartRead s κ, D.P,
      fun j => nativeDivisionColumn s κ (chartReceiptTable s κ D) j,
      x, D.b, e, t, ν, d, R⟩,
    κ, D.α, fun z i => chartRead_apply s κ z i, fun w i => D.hsq w i⟩

/-- **THE TWO ADDRESSES ARE ONE COLUMN** (the defeq receipt): the §2
chart-site column IS the §8 base-datum column. Deletable receipt —
the compatibility law carries the read equality regardless. -/
theorem nativeDivisionColumn_eq_divisionColumn
    (D : HZDivisionDatum s κ H)
    (x e : Fin s.holes → H) (t ν : Fin s.holes → ℕ) (d : ℤ)
    (R : Matrix (Fin s.holes) (Fin s.holes) ℤ) (j : Fin s.holes) :
    nativeDivisionColumn s κ (chartReceiptTable s κ D) j
      = divisionColumn (chartDivisionData s κ D x e t ν d R) j := by
  rfl

/-- **THE §3 CHART-FACE LAW IS THE §8 BASE LAW** at the assembled datum —
the chart site and the owner's base are ONE family. -/
theorem hz_division_column_read_of_chart
    (D : HZDivisionDatum s κ H)
    (x e : Fin s.holes → H) (t ν : Fin s.holes → ℕ) (d : ℤ)
    (R : Matrix (Fin s.holes) (Fin s.holes) ℤ) (i j : Fin s.holes) :
    chartRead s κ (nativeDivisionColumn s κ (chartReceiptTable s κ D) j) i
      = (D.P (D.b j) i : ℚ) :=
  hz_division_column_read (chartDivisionData s κ D x e t ν d R) i j

/-- **THE DIVISION FAMILY CONTRACT, EXACT.** At the owner's base datum
the division arm delivers the B24/B25 contract in full: (i) the
matching law at the frozen name shape; (ii) the existence; (iii) the
characterization (the construction consumes exactly the hZ content);
(iv) the family read-compatibility (any two matching families read
identically — the three arms compose by it); (v) the first-family
agreement at a shared base datum. FROZEN STATEMENT — the three-arm
contract, division arm. -/
theorem hz_columns_division_family_contract
    (D : HZDivisionColumnData H c) (ell : ℕ)
    (T' : GSTNativeColumnConstruction.NativeColumnTransport (Fin c → ℚ) H c ell)
    (hbase : D.toOwnerSourceDatum = T'.toOwnerSourceDatum) :
    (∀ i j, D.cl (divisionColumn D j) i = (D.P (D.b j) i : ℚ)) ∧
    (∃ Z' : Fin c → (Fin c → ℚ),
      ∀ i j, D.cl (Z' j) i = (D.P (D.b j) i : ℚ)) ∧
    ((∃ Z : Fin c → (Fin c → ℚ),
        ∀ i j, D.cl (Z j) i = (D.P (D.b j) i : ℚ)) ↔
      (∀ i j, D.gate i = 0 → (D.P (D.b j) i : ℚ) = 0)) ∧
    (∀ (Z₁ Z₂ : Fin c → (Fin c → ℚ)),
        (∀ i j, D.cl (Z₁ j) i = (D.P (D.b j) i : ℚ)) →
        (∀ i j, D.cl (Z₂ j) i = (D.P (D.b j) i : ℚ)) →
        ∀ i j, D.cl (Z₁ j) i = D.cl (Z₂ j) i) ∧
    (∀ i j, D.cl (divisionColumn D j) i =
      T'.cl (GSTNativeColumnConstruction.nativeColumn T' j) i) :=
  ⟨fun i j => hz_division_column_read D i j, hz_division_columns_exist D,
    division_columns_iff_gate_support D,
    fun Z₁ Z₂ h₁ h₂ i j => hz_family_read_compatibility D Z₁ Z₂ h₁ h₂ i j,
    fun i j => hz_division_family_agrees_with_support_transport D ell T' hbase i j⟩

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean
by repo law)

* **P0 (upstream)** — `GSTOwnerNativeSourceConstruction` (and through it
  `GSTOwnerBottSupportLanding`) is a post-f10a30f module riding the
  incoming push, the same cone as the landed R4 sibling
  `GSTNativeColumnConstruction`.  `GSTOwnerExoticNavigation`,
  `GSTOwnerExoticMixedReceipt`, `GSTCanonicalSevenAxisBridge`,
  `waves.GSTNCohomologyV3` are f10a30f kernel-green (replayed, zero
  errors).  Nothing here re-proves their content; every consumed name is
  a citation.
* **P1** — `nativeDivisionColumn_read`/`nativeDivisionColumn_transport`:
  the `show` lines delta-unfold `nativeDivisionColumn`/`readShipUp` and
  beta-reduce.  Fallback: `simp only [nativeDivisionColumn, readShipUp]`
  (resp. `dsimp only [...]`) before the `by_cases`.
* **P2** — the dite reductions use `simp [h]`/`simp [hz]` (the green
  `activeDeposit` idiom, GSTOwnerExoticNavigation.lean:38-46).  Fallback
  for the active channel: `rw [dif_pos h]`; for the extinguished
  channel: `rw [dif_neg h]` with `hz : κ i = 0` produced by
  `not_ne_iff.mp`.  `dif_pos`/`dif_neg` are rc2's dite-closers (Mathlib
  core `ite`/`dite` lemmas) — grep the Mathlib source for the exact
  rc2 signature before the repair push.
* **P3** — `mul_div_cancel₀ _ h` (green call shape,
  GSTProjectiveLineSphereBridge.lean:219-220).  Fallback:
  `field_simp [h]` then `ring`; second fallback: rewrite the goal through
  `inv_mul_cancel₀ h` on the `κ i⁻¹`-shaped product.
* **P4** — `receipt_gate_support`: the `rw` chain
  `[D.hsq (D.b j) i, hκ, zero_mul]` closes by auto-`rfl`
  (`(0:ℚ) = (0:ℚ)`).  If the chain instead leaves the literal-cast goal,
  append `simp` (the `Int.cast_zero` normalizer closes it — the green
  `simp` idiom, not a name invocation).
* **P5** — `nativeDivisionColumn_transport`'s active branch closes by
  `simp [hκ, hμ, hT', ← hnav]`.  If simp normalizes the divisions
  asymmetrically, pre-`rw [← hnav]` the goal first, or close with
  `rw [if_pos hκ, if_pos hμ, hT', ← hnav]` (rc2 `if_pos`).
* **P6** — `hz_columns_division_transport_exact`: clause (iii) is
  supplied by `native_columns_iff_gate_support s κ (chartReceiptTable s κ D)`
  against the cast-form statement — defeq via `chartReceiptTable`'s
  delta+beta.  Fallback: `show`-rewrite the clause with the table form,
  or state clause (iii) with `(chartReceiptTable s κ D) i j` literally.
* **P7** — `Matrix` in the two landing binders resolves through the
  imported cone (`GSTOwnerBottSupportLanding.lean:78/:149` uses the same
  type through `open scoped Matrix`).  Fallback: pass the receipts
  inside an `OwnerSourceDatum (HoleCoordinates s) H s.holes`
  projection-style (the R4 `T.R` idiom, GSTNativeColumnConstruction.lean:148)
  so the name never appears in a binder.
* **P8** — §8's `hz_division_column_read` is §2's route verbatim at the
  base datum: P1/P2 fallbacks apply (`simp only [divisionColumn]`
  then `dif_pos h`/`dif_neg h`); the `rw [D.hread …]` step is
  `chartRead_apply`'s abstract form — if the projection-applications
  refuse the `rw`, `have h := D.hread (divisionColumn D j) i` first.
* **P9** — `owner_native_source_landing_of_division_data`'s anonymous
datum + projections (P7's twin, the R6-B24
  `owner_native_source_landing_of_graph_exotic` shape verbatim).
  Fallback: `have hZ : ∀ i j, D.cl (divisionColumn D j) i =
  (D.P (D.b j) i : ℚ) := hz_division_column_read D` then rebuild the
  engine call with the fields extracted
  (GSTNativeColumnConstruction.lean:152-154 pattern).
* **P10** — `chartDivisionData`'s fully anonymous constructor: the
  dependent field elaboration checks the `⟨…⟩` projections of the
  inner `OwnerSourceDatum` anonymous.  Fallback: the `where
  toOwnerSourceDatum := ⟨…⟩` form, or a `let D₀ :
  GSTOwnerNativeSource.OwnerSourceDatum _ _ _ := ⟨…⟩` ascription
  first (the §4 anonymous idiom, this file's own precedent).
* **P11** — `nativeDivisionColumn_eq_divisionColumn`'s `rfl` is a
  DELETABLE receipt (not load-bearing — the compatibility law carries
  the read equality).  If the kernel wants the defeq made explicit:
  `funext i` + both `show` forms of the dite, then `rfl`.
* **P12** — `hz_division_column_read_of_chart`'s application closes by
  the projection defeqs of `chartDivisionData`.  Fallback (identical
  statement, already a theorem): `owner_native_columns_of_division s κ D i j`.
* **P13** — §8's `variable {H : Type v} … {c : ℕ}` block and
  `universe v`: if the universe wiring of the parent
  `OwnerSourceDatum (Fin c → ℚ) H c` demands an explicit `universe u`
  too at the pin (Pi type at `Type 0` vs the parent's `Type u`),
  replace `Type v` by `Type*` throughout §8 (the parent's `A := Fin c → ℚ`
  unifies at `Type 0`; the structure generalizes). -/

/-! ## Receipts -/

#check @GSTHZColumnsDivision.chartRead
#check @GSTHZColumnsDivision.chartRead_apply
#check @GSTHZColumnsDivision.nativeDivisionColumn
#check @GSTHZColumnsDivision.nativeDivisionColumn_read
#check @GSTHZColumnsDivision.native_columns_iff_gate_support
#check @GSTHZColumnsDivision.HZDivisionDatum
#check @GSTHZColumnsDivision.chartReceiptTable
#check @GSTHZColumnsDivision.receipt_gate_support
#check @GSTHZColumnsDivision.owner_native_columns_of_division
#check @GSTHZColumnsDivision.owner_native_source_landing_of_division
#check @GSTHZColumnsDivision.DivisionChannelChart
#check @GSTHZColumnsDivision.divisionChannelChart_of_channel_chart
#check @GSTHZColumnsDivision.readShipUp
#check @GSTHZColumnsDivision.readShipDown
#check @GSTHZColumnsDivision.readShipUp_roundtrip
#check @GSTHZColumnsDivision.readShipUp_chartRead_comm
#check @GSTHZColumnsDivision.division_digit_ship
#check @GSTHZColumnsDivision.division_carry_ship
#check @GSTHZColumnsDivision.nativeDivisionColumn_transport
#check @GSTHZColumnsDivision.landing_transports_along_division
#check @GSTHZColumnsDivision.owner_native_columns_transport
#check @GSTHZColumnsDivision.hz_columns_division_transport_exact
#check @GSTHZColumnsDivision.HZDivisionColumnData
#check @GSTHZColumnsDivision.divisionColumn
#check @GSTHZColumnsDivision.division_receipt_gate_support
#check @GSTHZColumnsDivision.hz_division_column_read
#check @GSTHZColumnsDivision.hz_division_columns_exist
#check @GSTHZColumnsDivision.division_columns_iff_gate_support
#check @GSTHZColumnsDivision.owner_native_source_landing_of_division_data
#check @GSTHZColumnsDivision.hz_family_read_compatibility
#check @GSTHZColumnsDivision.hz_division_family_agrees_with_support_transport
#check @GSTHZColumnsDivision.chartDivisionData
#check @GSTHZColumnsDivision.nativeDivisionColumn_eq_divisionColumn
#check @GSTHZColumnsDivision.hz_division_column_read_of_chart
#check @GSTHZColumnsDivision.hz_columns_division_family_contract

#print axioms GSTHZColumnsDivision.chartRead
#print axioms GSTHZColumnsDivision.nativeDivisionColumn
#print axioms GSTHZColumnsDivision.chartReceiptTable
#print axioms GSTHZColumnsDivision.nativeDivisionColumn_read
#print axioms GSTHZColumnsDivision.native_columns_iff_gate_support
#print axioms GSTHZColumnsDivision.receipt_gate_support
#print axioms GSTHZColumnsDivision.owner_native_columns_of_division
#print axioms GSTHZColumnsDivision.owner_native_source_landing_of_division
#print axioms GSTHZColumnsDivision.divisionChannelChart_of_channel_chart
#print axioms GSTHZColumnsDivision.readShipUp
#print axioms GSTHZColumnsDivision.readShipDown
#print axioms GSTHZColumnsDivision.readShipUp_roundtrip
#print axioms GSTHZColumnsDivision.readShipUp_chartRead_comm
#print axioms GSTHZColumnsDivision.division_digit_ship
#print axioms GSTHZColumnsDivision.division_carry_ship
#print axioms GSTHZColumnsDivision.nativeDivisionColumn_transport
#print axioms GSTHZColumnsDivision.landing_transports_along_division
#print axioms GSTHZColumnsDivision.owner_native_columns_transport
#print axioms GSTHZColumnsDivision.hz_columns_division_transport_exact
#print axioms GSTHZColumnsDivision.division_receipt_gate_support
#print axioms GSTHZColumnsDivision.hz_division_column_read
#print axioms GSTHZColumnsDivision.hz_division_columns_exist
#print axioms GSTHZColumnsDivision.division_columns_iff_gate_support
#print axioms GSTHZColumnsDivision.owner_native_source_landing_of_division_data
#print axioms GSTHZColumnsDivision.hz_family_read_compatibility
#print axioms GSTHZColumnsDivision.hz_division_family_agrees_with_support_transport
#print axioms GSTHZColumnsDivision.nativeDivisionColumn_eq_divisionColumn
#print axioms GSTHZColumnsDivision.hz_division_column_read_of_chart
#print axioms GSTHZColumnsDivision.hz_columns_division_family_contract

end GSTHZColumnsDivision

end -- noncomputable section
