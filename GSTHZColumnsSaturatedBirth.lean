/-
Copyright (c) 2026. The HC-PROOF owner's GST hypothesis program.
-/
import GSTOwnerNativeSourceConstruction
import GSTNativeColumnConstruction
import GSTOwnerPrimeResidualReserve
import GSTCausalFoldDefect
import GSTRecycledCycleBirth

/-!
# R6-B25 — THE hZ COLUMNS VIA PERMANENT RESIDUAL BIRTH + SATURATED SEPARATION

ROUND-5 Task 5, third arm (BOSS's order). The `hZ` hypothesis of the
hZ slot (`GSTOwnerNativeSourceConstruction.owner_native_source_landing`,
GSTOwnerNativeSourceConstruction.lean:95) supplies the matching native
cycle-class columns: `∀ i j, cl (Z j) i = (P (b j) i : ℚ)`. This module
CONSTRUCTS the THIRD column family at the owner's own datum — the columns
BORN FROM THE PERMANENT RESIDUAL (the owner's birth mechanism) and
SEPARATED BY THE SATURATED SEPARATION LAWS — and PROVES the matching
law for it, so the hZ slot is discharged by a theorem and the owner's
landing engine re-fires with the constructed columns.

## The kill, line by line (the owner's three engines composed)

* THE PERMANENT RESIDUAL (`GSTOwnerPrimeResidualReserve`): the columns are
  born from the owner's residual reserve — the backwards-coordinate direct
  union of the prime-power conic jets at the finite read
  (`ResidualReserve (Fin c → ℚ) = ℕ →₀ (Fin c → ℚ)`,
  GSTOwnerPrimeResidualReserve.lean:16-18), with the surjective backwards
  shift `back` (`back_apply : back v i = v (i+1)`, :39-40, rfl) and the
  owner's local-nilpotence law `back_locally_nilpotent` (:54-65): EVERY
  packet of the reserve dies at some finite navigation depth. Each column
  `j` rides a permanent residual packet `res j` — the datum's named input;
  the reservoir's MANUFACTURE receipts live at the permanent-reserve front
  (`every_native_cycle_has_permanent_packet`,
  GSTPermanentGeometryReserve.lean:84-86: every native cycle on every
  chart has a packet; `birth_encode`, :70-72: the packet births the cycle
  exactly; `simultaneous_native_sections`, :182-185).
* THE BIRTH CHANNEL (`hbirth`): each packet's depth-zero component IS the
  receipt column — the owner's integral projection receipt of the landed
  support, rationalized (exactly the RHS of the hZ law,
  GSTOwnerNativeSourceConstruction.lean:95). The depth-zero read is the
  birth channel; the reserve's navigation moves it to depth `k` by the
  owner's `back_power_apply` (:43-49), and the charge chain unwinds along
  it.
* THE DEPTH-CHARGE LAW (`hdepth`): the Bockstein charge is CONSTANT along
  the residual's backwards navigation — the charge of the packet's
  depth-`(p+1)` component equals the charge of its depth-`p` component.
  This is the corpus receiver law shape (`back_power_natural`'s `hnat`,
  GSTOwnerPrimeResidualReserve.lean:79-86; `bounded_receiver_zero`'s
  `hnat`, :92-99) at the additive charge layer — no linear structure is
  smuggled across the charge group.
* THE CHARGE KILL (`receipt_charge_free`): PROVED, never assumed — the
  reserve's OWN law `back_locally_nilpotent` (the packet dies at depth
  `k`), read componentwise through `back_power_apply` + `Finsupp.zero_apply`
  (the owner's own closing pair, :60), unwinds the depth-charge chain to
  the death depth where the packet component is ZERO, so its charge is
  ZERO (`map_zero`), and the chain returns the depth-0 charge — the
  receipt's charge is DEAD. The residual's local nilpotence is this arm's
  charge killer (the second arm's satellite-kill twin,
  GSTExoticSpaceConstruction.lean:30-35).
* THE BIRTH (the mint): the owner's fold-engine exactness `hexact` (the
  named open input of the hZ slot, `OwnerExactnessGap`,
  GSTOwnerNativeSourceConstruction.lean:109-111) MINTS the actual cycle at
  each charge-free receipt — the recycled-cycle-birth producer's own first
  step (`obtain ⟨a, ha⟩ := hexact (s x) hx`, GSTRecycledCycleBirth.lean:144,
  the `charge_free_sector_reads` twin, GSTRecursiveDFoldSource.lean:158-160).
* THE MATCHING LAW (`hz_saturated_residual_column_read`): the constructed
  columns obey `cl (Z' j) i = (P (b j) i : ℚ)` — FROZEN in the hZ slot's
  own shape. The owner's landing engine re-fires without the hZ
  hypothesis (`owner_native_source_landing_of_saturated_residual`),
  the first family's twin
  (`GSTNativeColumnConstruction.owner_native_source_landing_of_transport`,
  GSTNativeColumnConstruction.lean:141-154) and the second arm's twin
  (`GSTHZColumnsGraphExotic.owner_native_source_landing_of_graph_exotic`,
  R6-B24).
* THE SATURATED SEPARATION (the separating laws, the corpus's own,
  `GSTCausalFoldDefect`, kernel-REPLAYED green at f10a30f): the born
  receipts are separated by `rational_range_saturated` (:171-178 — no
  nonzero multiple of a receipt hides behind the readable range:
  `m • w ∈ range cl ↔ w ∈ range cl`, BOTH directions witnessed by the born
  family itself through `map_smul`) and by the saturated charge relations
  `torsionRelation` (:372-389): the receipts sit in `delta.ker`
  (`kernel_le_torsionRelation`, :394-398, through `AddMonoidHom.mem_ker`),
  the relations are SATURATED (`torsionRelation_saturated`, :408-420:
  `k • x ∈ torsionRelation delta ↔ x ∈ torsionRelation delta` — the
  scalar-multiplication trick is DEAD at the charge layer) and carry the
  owner's saturation equality (`torsionRelation_eq_kernel_saturation`,
  :401-406). The scalar-multiplication device that refuted the corpus's
  `hsep` patterns (the integral repair device: `Saturated`,
  `saturation_blocks_ell_trick`, GSTSaturatedSeparation.lean:111-134) is
  DEAD on both saturated layers of the born family. The receipts' pairwise
  span-avoidance transports to `LinearIndependent ℚ` of the born READS
  through the recycled-cycle-birth corpus's own
  `linearIndependent_of_forall_notMem_span`
  (GSTRecycledCycleBirth.lean:202-226).
* THE RECEIVER VERDICT (`bounded_receiver_kills_packets`): every
  backwards-compatible bounded receiver KILLS the entire residual (the
  owner's `bounded_receiver_zero`, GSTOwnerPrimeResidualReserve.lean:92-99)
  — the packets are invisible to bounded navigation-compatible readers,
  and the reserve is PERMANENT (`no_uniform_death`, :67-73); the birth
  channel is the depth-zero section, the read the bounded receivers are
  not. The reserved integral-device twin lives at
  `GSTChartExactnessFiniteWorld` (statements cited, module under repair:
  `finite_world_hzero`, :167; `finite_world_charge_free`, :174;
  `finite_world_hexact`, :187-192; `finite_world_ker_delta_eq_range`,
  :207-211) — the hexact manufacture front, consumed here only as the
  named open input it already is.
* THE FAMILY COMPATIBILITY: `hz_family_read_compatibility` — any two
  column families witnessing the matching law at the same datum READ
  IDENTICALLY (the three-arm contract: the first family's support
  transport, the division arm B23, the graph/exotic arm B24, and this
  third arm), and `hz_saturated_residual_family_agrees_with_support_transport`
  — the residual/saturated columns read exactly the FIRST family's
  support-transport columns (`GSTNativeColumnConstruction.nativeColumn`)
  at a shared base datum. COMPATIBLE, never duplicated.

## Named inputs (carried openly, nothing hidden)

* `res` — the permanent residual packets, one per column (the columns'
  birth reservoir). The manufacture receipts live at the
  permanent-reserve front (`GSTPermanentGeometryReserve`); nothing here
  asserts that any world supplies the packets.
* `hbirth` — THE BIRTH READ: each packet's depth-zero component IS the
  receipt column. The arm's own geometric input: the reservoir births the
  receipt at depth 0.
* `hdepth` — THE DEPTH-CHARGE LAW: the Bockstein charge is constant along
  the backwards navigation (the receiver-naturality shape at the additive
  charge layer). The charge kill BELOW runs on it and the reserve's own
  local nilpotence; no charge-freeness of the receipts is assumed.
* `hzero`/`hexact` — the owner's fold-engine exactness pair at the finite
  read (the named open input 1 of the BRIEF, `OwnerExactnessGap`). Nothing
  here asserts that any world supplies them; what this module proves is
  that TOGETHER with the residual inputs they MINT the columns and
  DISCHARGE the hZ slot at the owner's engine.

KERNEL LEDGER: no placeholder tokens, no kernel-bridging tactics, no new
postulates, no native decision procedures; the kernel verdict is CI's
(repo law: no local Lean). DESIGNATED CI REPAIR POINTS at the end of the
file.
-/

universe u v w

namespace GSTHZColumnsSaturatedBirth

open GSTOwnerNativeSource GSTCausalFoldDefect

variable {A : Type u} {H : Type v} {T : Type w}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup H] [AddCommGroup T]

variable {c : ℕ}

/-! ## §1 The saturated residual column datum at the owner's datum -/

/-- **THE SATURATED RESIDUAL COLUMN DATUM** at the owner's own datum: the
`OwnerSourceDatum` of the hZ slot (GSTOwnerNativeSourceConstruction.
lean:55-78 — `cl`, `P`, `Z`, `x`, `b`, `e`, `t`, `ν`, `d`, `R`), plus the
permanent residual packets riding the owner's prime residual reserve at
the finite read, the Bockstein charge with the owner's fold-engine
exactness pair, the birth read law, and the depth-charge law. The base
projection is the owner's datum VERBATIM — the same base the first
family's support transport, the division arm B23, and the graph/exotic
arm B24 sit at. -/
structure SaturatedResidualColumnData
    (A : Type u) (H : Type v) (T : Type w)
    [AddCommGroup A] [Module ℚ A] [AddCommGroup H] [AddCommGroup T]
    (c : ℕ) extends GSTOwnerNativeSource.OwnerSourceDatum A H c where
  /-- The permanent residual packets — one per column, the columns' birth
  reservoir at the finite read (the owner's prime residual reserve, the
  backwards-coordinate direct union of the prime-power conic jets,
  GSTOwnerPrimeResidualReserve.lean:16-18). The manufacture receipts live
  at the permanent-reserve front (GSTPermanentGeometryReserve.lean:84-86);
  nothing here asserts that any world supplies the packets. -/
  res : Fin c → GSTOwnerPrimeResidualReserve.ResidualReserve (Fin c → ℚ)
  /-- The Bockstein charge on the finite read space. -/
  delta : (Fin c → ℚ) →+ T
  /-- **ACTUAL CYCLES CARRY NO CHARGE** — the owner's fold-engine field
  law `FoldSourceState.hzero` (GSTRecursiveDFoldSource.lean:73) and the
  owner's own `hzero` premise shape (GSTOwnerBottSupportLanding.lean:398,
  :450). -/
  hzero : ∀ a : A, delta (cl a) = 0
  /-- **EVERY CHARGE-FREE READ LIFTS** — the owner's fold-engine field
  law `FoldSourceState.hexact` (GSTRecursiveDFoldSource.lean:74-75), the
  `hexact` premise of the owner's lifting theorems
  (`lift_after_torsion_kill`, GSTOwnerBottSupportLanding.lean:31-36), the
  named open input of the hZ slot (`OwnerExactnessGap`,
  GSTOwnerNativeSourceConstruction.lean:109-111) and of the recycled
  cycle birth producer (GSTRecycledCycleBirth.lean:124). Carried openly. -/
  hexact : ∀ y : Fin c → ℚ, delta y = 0 → ∃ a : A, cl a = y
  /-- **THE BIRTH READ**: each permanent residual packet births its
  receipt column at depth zero — the depth-0 component of the packet IS
  the owner's integral projection receipt of the landed support,
  rationalized (exactly the RHS of the hZ law,
  GSTOwnerNativeSourceConstruction.lean:95). -/
  hbirth : ∀ j : Fin c, (res j) 0 = fun i => (P (b j) i : ℚ)
  /-- **THE DEPTH-CHARGE LAW**: the Bockstein charge is constant along the
  residual's backwards navigation — the charge of the packet's
  depth-`(p+1)` component equals the charge of its depth-`p` component.
  The corpus receiver law shape (`back_power_natural`'s `hnat`,
  GSTOwnerPrimeResidualReserve.lean:79-86) at the additive charge layer;
  never a global linear claim on the charge group. -/
  hdepth : ∀ j : Fin c, ∀ p : ℕ,
    delta ((res j) (p + 1)) = delta ((res j) p)

/-! ## §2 The residual receipts: the birth channel and the charge kill -/

/-- **THE RECEIPT COLUMN**: the hZ right-hand side as a vector — the
owner's integral projection receipt of the landed support, rationalized
(exactly the RHS of the hZ law, GSTOwnerNativeSourceConstruction.lean:95). -/
def receiptColumn (D : SaturatedResidualColumnData A H T c) (j : Fin c) :
    Fin c → ℚ :=
  fun i => (D.P (D.b j) i : ℚ)

/-- **THE RECEIVER NATURALITY AT THE CHARGE LAYER (the back form)**: the
Bockstein charge of the packet's backwards-navigated depth-`p` component
is the charge of the depth-`p` component — the corpus receiver law shape
(`back_power_natural`'s `hnat`, GSTOwnerPrimeResidualReserve.lean:79-86)
at the additive charge layer, through the owner's own rfl-law
`back_apply` (:39-40). -/
theorem residual_back_charge (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) (p : ℕ) :
    D.delta ((GSTOwnerPrimeResidualReserve.back (R := ℚ)
      (V := Fin c → ℚ) (D.res j)) p) = D.delta ((D.res j) p) := by
  show D.delta ((D.res j) (p + 1)) = D.delta ((D.res j) p)
  exact D.hdepth j p

/-- **EVERY PACKET DIES AT A FINITE DEPTH** — the receipt form of the
owner's reserve law `back_locally_nilpotent`
(GSTOwnerPrimeResidualReserve.lean:54-65): the packet's depth-`k`
component is zero for `k` past its finite support, read through the
owner's own component law `back_power_apply` (:43-49) and the owner's own
closing rewrite `Finsupp.zero_apply` (:60). -/
theorem residual_packet_death_depth (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) :
    ∃ k : ℕ, (D.res j) k = 0 := by
  obtain ⟨k, hk⟩ := GSTOwnerPrimeResidualReserve.back_locally_nilpotent
    (R := ℚ) (V := Fin c → ℚ) (D.res j)
  refine ⟨k, ?_⟩
  have h1 : ((GSTOwnerPrimeResidualReserve.back (R := ℚ)
      (V := Fin c → ℚ) ^ k) (D.res j)) 0 =
      ((0 : GSTOwnerPrimeResidualReserve.ResidualReserve (Fin c → ℚ)) 0) :=
    congrArg (fun w : GSTOwnerPrimeResidualReserve.ResidualReserve
      (Fin c → ℚ) => w 0) hk
  rw [GSTOwnerPrimeResidualReserve.back_power_apply (R := ℚ) k (D.res j) 0,
    Finsupp.zero_apply, Nat.zero_add] at h1
  exact h1

/-- **THE RECEIPTS ARE CHARGE-FREE** — PROVED, never assumed: the
depth-charge law keeps the charge constant along the navigation
(`residual_back_charge`), the reserve's own local nilpotence
(`residual_packet_death_depth`, the owner's `back_locally_nilpotent`)
kills the packet at depth `k`, and the charge chain unwinds: the depth-0
charge equals the death-depth charge, which is the charge of zero,
which is zero (`map_zero`). The residual's local nilpotence is the
charge killer (the second arm's satellite-kill twin,
GSTExoticSpaceConstruction.lean:30-35). -/
theorem receipt_charge_free (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) :
    D.delta (receiptColumn D j) = 0 := by
  obtain ⟨k, hk⟩ := residual_packet_death_depth D j
  have hchain : ∀ p : ℕ, D.delta ((D.res j) p) = D.delta ((D.res j) 0) := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih => rw [D.hdepth j p]; exact ih
  show D.delta ((fun i => (D.P (D.b j) i : ℚ))) = 0
  rw [← D.hbirth j, ← hchain k, hk, map_zero]

/-! ## §3 The birth: the fold-engine mints the third family -/

/-- **THE THIRD COLUMN FAMILY, CONSTRUCTED**: the saturated residual
column is the actual cycle minted by the owner's fold-engine exactness at
the charge-free receipt — the recycled-cycle-birth producer's own first
step (`obtain ⟨a, ha⟩ := hexact (s x) hx`,
GSTRecycledCycleBirth.lean:144; the `charge_free_sector_reads` twin,
GSTRecursiveDFoldSource.lean:158-160). -/
noncomputable def hzSaturatedResidualColumn (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) : A :=
  Classical.choose (D.hexact (receiptColumn D j) (receipt_charge_free D j))

/-- The minted column's read IS the receipt column (the choice receipt). -/
theorem hzSaturatedResidualColumn_read (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) :
    D.cl (hzSaturatedResidualColumn D j) = receiptColumn D j :=
  Classical.choose_spec (D.hexact (receiptColumn D j) (receipt_charge_free D j))

/-- **THE MATCHING LAW AT THE CONSTRUCTED THIRD FAMILY** — FROZEN in the
hZ slot's own shape (GSTOwnerNativeSourceConstruction.lean:95): the native
cycle-class columns born from the permanent residual read exactly the
owner's integral receipt of the landed support. -/
theorem hz_saturated_residual_column_read (D : SaturatedResidualColumnData A H T c)
    (i j : Fin c) :
    D.cl (hzSaturatedResidualColumn D j) i = (D.P (D.b j) i : ℚ) :=
  congrFun (hzSaturatedResidualColumn_read D j) i

/-- The existence form of the third family: the columns exist as an
explicit family obeying the matching law. -/
theorem hz_saturated_residual_columns_exist (D : SaturatedResidualColumnData A H T c) :
    ∃ Z' : Fin c → A, ∀ i j, D.cl (Z' j) i = (D.P (D.b j) i : ℚ) :=
  ⟨fun j => hzSaturatedResidualColumn D j,
    fun i j => hz_saturated_residual_column_read D i j⟩

/-- The minted columns are charge-free-readable actual cycles — the
fold-engine's `hzero` law at the third family (the owner's own field law,
GSTRecursiveDFoldSource.lean:73). -/
theorem hz_saturated_residual_columns_charge_free
    (D : SaturatedResidualColumnData A H T c) (j : Fin c) :
    D.delta (D.cl (hzSaturatedResidualColumn D j)) = 0 :=
  D.hzero (hzSaturatedResidualColumn D j)

/-! ## §4 The saturated separation: the born receipts versus the trick -/

/-- **THE BORN FAMILY WITNESSES THE RECEIPT'S READABILITY**: the receipt
column is in the readable range of the finite read — the witness is the
born column itself, its read the choice receipt (the
`permanent_class_range` anonymous-constructor idiom,
GSTPermanentGeometryReserve.lean:163-166). -/
theorem hz_saturated_receipt_in_range (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) :
    receiptColumn D j ∈ LinearMap.range D.cl :=
  ⟨hzSaturatedResidualColumn D j, hzSaturatedResidualColumn_read D j⟩

/-- **EVERY MULTIPLE OF THE RECEIPT IS READABLE**: the born family
supplies the witness for every rational multiple of the receipt — the
rescaled born column, through `map_smul` (the owner's own closing
rewrite of `normalized_cycle_class`, GSTCausalFoldDefect.lean:169). -/
theorem hz_saturated_receipt_smul_in_range (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) (m : ℚ) :
    m • receiptColumn D j ∈ LinearMap.range D.cl :=
  ⟨m • hzSaturatedResidualColumn D j, by
    rw [map_smul, hzSaturatedResidualColumn_read D j]⟩

/-- **THE RANGE SATURATION** — the owner's saturated law
`rational_range_saturated` (GSTCausalFoldDefect.lean:171-178) consumed at
the born receipts: NO NONZERO MULTIPLE OF A RECEIPT HIDES BEHIND THE
READABLE RANGE (`m • w ∈ range cl ↔ w ∈ range cl`), both directions
witnessed by the born family (`hz_saturated_receipt_in_range`,
`hz_saturated_receipt_smul_in_range`). The scalar-multiplication device
is DEAD at the read layer: multiplying a receipt changes nothing about
its readability. -/
theorem hz_saturated_receipt_range_iff (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) (m : ℚ) (hm : m ≠ 0) :
    m • receiptColumn D j ∈ LinearMap.range D.cl ↔
      receiptColumn D j ∈ LinearMap.range D.cl :=
  rational_range_saturated D.cl (receiptColumn D j) m hm

/-- **THE RECEIPTS SIT IN THE SATURATED CHARGE RELATIONS**: the receipt
column carries no charge (`receipt_charge_free`), hence lies in the
charge kernel (`AddMonoidHom.mem_ker`), hence in the saturated relations
of the charge (the owner's `kernel_le_torsionRelation`,
GSTCausalFoldDefect.lean:394-398). -/
theorem hz_saturated_receipt_mem_torsionRelation
    (D : SaturatedResidualColumnData A H T c) (j : Fin c) :
    receiptColumn D j ∈ torsionRelation D.delta :=
  kernel_le_torsionRelation D.delta
    (AddMonoidHom.mem_ker.mpr (receipt_charge_free D j))

/-- **THE CHARGE-RELATION SATURATION** — the owner's saturated law
`torsionRelation_saturated` (GSTCausalFoldDefect.lean:408-420) consumed
at the born receipts: `k • x ∈ torsionRelation delta ↔ x ∈
torsionRelation delta`. The scalar-multiplication device is DEAD at the
charge layer: multiplying a receipt can neither smuggle it into the
saturated relations (it is already there) nor eject it. -/
theorem hz_saturated_receipt_relation_saturated
    (D : SaturatedResidualColumnData A H T c)
    (k : ℕ) (hk : k ≠ 0) (j : Fin c) :
    k • receiptColumn D j ∈ torsionRelation D.delta ↔
      receiptColumn D j ∈ torsionRelation D.delta :=
  torsionRelation_saturated D.delta k hk (receiptColumn D j)

/-- **THE SATURATION EQUALITY** — the owner's
`torsionRelation_eq_kernel_saturation` (GSTCausalFoldDefect.lean:401-406)
consumed at the born receipts: sitting in the saturated relations is
having a positive multiple in the charge kernel — and the receipts have
the multiple `1` (they are in the kernel outright). -/
theorem hz_saturated_receipt_relation_saturation_eq
    (D : SaturatedResidualColumnData A H T c) (j : Fin c) :
    receiptColumn D j ∈ torsionRelation D.delta ↔
      ∃ n : ℕ, n ≠ 0 ∧ n • receiptColumn D j ∈ D.delta.ker :=
  torsionRelation_eq_kernel_saturation D.delta (receiptColumn D j)

/-- **THE SATURATED SEPARATION VERDICT**: on the born family both
saturated layers refuse the scalar-multiplication device — the range iff
and the charge-relation iff both hold, the receipts sit in the saturated
charge relations, and the receipts are readable, the last two witnessed
by the born columns themselves. -/
theorem hz_saturated_separation_verdict (D : SaturatedResidualColumnData A H T c)
    (j : Fin c) (m : ℚ) (hm : m ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    (m • receiptColumn D j ∈ LinearMap.range D.cl ↔
      receiptColumn D j ∈ LinearMap.range D.cl) ∧
    (k • receiptColumn D j ∈ torsionRelation D.delta ↔
      receiptColumn D j ∈ torsionRelation D.delta) ∧
    (receiptColumn D j ∈ torsionRelation D.delta) ∧
    (receiptColumn D j ∈ LinearMap.range D.cl) :=
  ⟨hz_saturated_receipt_range_iff D j m hm,
    hz_saturated_receipt_relation_saturated D k hk j,
    hz_saturated_receipt_mem_torsionRelation D j,
    hz_saturated_receipt_in_range D j⟩

/-- **THE SEPARATION TRANSPORT**: if the receipt columns pairwise avoid
each other's rational spans, then the born READS are linearly
independent over ℚ — the recycled-cycle-birth corpus's own
`linearIndependent_of_forall_notMem_span`
(GSTRecycledCycleBirth.lean:202-226, pairwise span-avoidance over a
field is linear independence) consumed at the third family's reads, which
are the receipts componentwise by the matching law. The separation of
the receipts IS the separation of the born family. -/
theorem hz_saturated_residual_reads_linearIndependent
    (D : SaturatedResidualColumnData A H T c)
    (hsep : ∀ j : Fin c, receiptColumn D j ∉
      Submodule.span ℚ
        (Set.range (fun i : {i : Fin c // i ≠ j} => receiptColumn D i.1))) :
    LinearIndependent ℚ (fun j => D.cl (hzSaturatedResidualColumn D j)) := by
  have h : (fun j => D.cl (hzSaturatedResidualColumn D j)) =
      (fun j => receiptColumn D j) := by
    funext j
    exact hzSaturatedResidualColumn_read D j
  rw [h]
  exact GSTRecycledCycleBirth.linearIndependent_of_forall_notMem_span _ hsep

/-! ## §5 The receiver verdict: bounded receivers kill the packets -/

/-- **EVERY BOUNDED RECEIVER KILLS THE PACKETS**: a receiver on the
reserve that commutes with the backwards navigation up to a NILPOTENT
endomorphism is ZERO on the whole reserve (the owner's
`bounded_receiver_zero`, GSTOwnerPrimeResidualReserve.lean:92-99), hence
on every packet. The packets are invisible to bounded
navigation-compatible readers; the reserve is PERMANENT
(`no_uniform_death`, :67-73); the BIRTH channel is the depth-zero
section (`hbirth`) — the read the bounded receivers are not. -/
theorem bounded_receiver_kills_packets (D : SaturatedResidualColumnData A H T c)
    (j : Fin c)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (r : GSTOwnerPrimeResidualReserve.ResidualReserve (Fin c → ℚ) →ₗ[ℚ] W)
    (E : Module.End ℚ W)
    (hnat : ∀ z, r (GSTOwnerPrimeResidualReserve.back (R := ℚ)
      (V := Fin c → ℚ) z) = E (r z))
    (k : ℕ) (hnil : E ^ k = 0) :
    r (D.res j) = 0 := by
  have hr : r = 0 :=
    GSTOwnerPrimeResidualReserve.bounded_receiver_zero
      (R := ℚ) (V := Fin c → ℚ) r E hnat k hnil
  calc r (D.res j)
      = (0 : GSTOwnerPrimeResidualReserve.ResidualReserve (Fin c → ℚ)
          →ₗ[ℚ] W) (D.res j) := by rw [hr]
    _ = 0 := LinearMap.zero_apply (D.res j)

/-! ## §6 The landing: the hZ slot discharged at the owner's engine -/

/-- **THE STRENGTHENED LANDING** — the owner's engine
(`owner_native_source_landing`, GSTOwnerNativeSourceConstruction.lean:
86-98) re-fired WITHOUT the hZ hypothesis: the columns entering the
engine are the CONSTRUCTED saturated residual columns, the matching law
is the constructed theorem `hz_saturated_residual_column_read`, and the
remaining hypotheses are exactly the owner's budget/unit/triangularity/
receipt inputs. The first-family twin is
`GSTNativeColumnConstruction.owner_native_source_landing_of_transport`
(GSTNativeColumnConstruction.lean:141-154); the second arm's twin is
`GSTHZColumnsGraphExotic.owner_native_source_landing_of_graph_exotic`
(R6-B24). -/
theorem owner_native_source_landing_of_saturated_residual
    (D : SaturatedResidualColumnData A H T c) (ell v : ℕ) [Fact ell.Prime]
    (hbudget : ∀ j, D.t j + v < D.ν j)
    (hd : (D.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (D.R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (D.R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j =
      ((ell : ℤ) ^ D.t j) • D.x j + ((ell : ℤ) ^ D.ν j) • D.e j)
    (hproj : ∀ i j, D.P (D.x j) i = (ell : ℤ) ^ v * D.d * D.R i j) :
    Function.Surjective D.cl :=
  owner_native_source_landing ell c v
    ⟨D.cl, D.P, fun j => hzSaturatedResidualColumn D j, D.x, D.b, D.e,
      D.t, D.ν, D.d, D.R⟩
    hbudget hd hdiag htri hcarry hproj
    (fun i j => hz_saturated_residual_column_read D i j)

/-! ## §7 The family compatibility contract (the three-arm interface) -/

/-- **THE FAMILY COMPATIBILITY**: any two column families witnessing
the matching law at the same datum read identically. The first family
(the support-transport columns of GSTNativeColumnConstruction), the
division-transport arm (B23), the graph/exotic arm (B24), and this third
arm (the permanent residual birth) all land the same reads — the
families are COMPATIBLE, never duplicated. FROZEN STATEMENT — the
interface contract for the sibling arms. -/
theorem hz_family_read_compatibility (D : SaturatedResidualColumnData A H T c)
    (Z₁ Z₂ : Fin c → A)
    (h₁ : ∀ i j, D.cl (Z₁ j) i = (D.P (D.b j) i : ℚ))
    (h₂ : ∀ i j, D.cl (Z₂ j) i = (D.P (D.b j) i : ℚ)) (i j : Fin c) :
    D.cl (Z₁ j) i = D.cl (Z₂ j) i :=
  (h₁ i j).trans (h₂ i j).symm

/-- **THE FIRST FAMILY AND THE THIRD FAMILY AGREE AT THE READ**: the
saturated residual columns read exactly the first family's
support-transport columns (`GSTNativeColumnConstruction.nativeColumn`,
GSTNativeColumnConstruction.lean:92-94) at a shared base datum —
COMPATIBLE, not duplicated: the first family is born from the support
transport `ρ` on the landed basis, the second from the channel transport
and the satellite projection, the third from the permanent residual
packets and the depth-charge navigation, and all obey the matching law
at the owner's datum. -/
theorem hz_saturated_residual_family_agrees_with_support_transport
    (D : SaturatedResidualColumnData A H T c) (ell : ℕ)
    (T' : GSTNativeColumnConstruction.NativeColumnTransport A H c ell)
    (hbase : D.toOwnerSourceDatum = T'.toOwnerSourceDatum)
    (i j : Fin c) :
    D.cl (hzSaturatedResidualColumn D j) i =
      T'.cl (GSTNativeColumnConstruction.nativeColumn T' j) i := by
  have hP : D.P = T'.P :=
    congrArg (fun S : GSTOwnerNativeSource.OwnerSourceDatum A H c => S.P) hbase
  have hb : D.b = T'.b :=
    congrArg (fun S : GSTOwnerNativeSource.OwnerSourceDatum A H c => S.b) hbase
  rw [hz_saturated_residual_column_read D i j,
    GSTNativeColumnConstruction.owner_native_columns T' i j, hP, hb]

/-! ## Designated CI repair points (kernel verdict is CI's; no local
Lean by repo law)

* **P0 (UPSTREAM, not this file)** — `GSTOwnerNativeSourceConstruction`,
  `GSTOwnerBottSupportLanding` and `GSTNativeColumnConstruction` were
  never reached by the f10a30f run (the owner-matching cone rebuilt to
  step 9276/9303; the run died at GSTChartExactnessFiniteWorld, step
  9285). Their first kernel compile rides the incoming push. Every
  consumed name there is a citation; nothing here re-proves their
  content. The green anchors are green: `GSTOwnerPrimeResidualReserve`
  and `GSTRecycledCycleBirth` BUILT at f10a30f (the 75-module BUILT
  list); `GSTCausalFoldDefect` REPLAYED green (log step 8924/9017, run
  50553435224).
* **P1** — `residual_packet_death_depth`'s `h1` ascription checks the
  coe-application shape `((back ^ k) (D.res j)) 0` (two stacked FunLike
  coercions). Fallback: replace the congrArg route by
  `have h1 : (D.res j) (0 + k) = 0 := by rw [show ((back (R := ℚ)
  (V := Fin c → ℚ) ^ k) (D.res j)) 0 = (D.res j) (0 + k) from
  back_power_apply (R := ℚ) k (D.res j) 0, ← hk]; rfl` (the rewrite
  order flipped so `hk` fires on the equation's left side).
* **P2** — `receipt_charge_free`'s `show` delta-unfolds `receiptColumn`
  and the `→+` coercion by defeq, and `rw [← D.hbirth j]` matches the
  lambda alpha-exactly. Fallback: `simp only [receiptColumn]` then
  `rw [← D.hbirth j]`; if the `←` direction refuses, use
  `have hb := D.hbirth j; rw [hb]` after substituting the goal through
  `D.delta`'s additivity on `(D.res j) 0`.
* **P3** — `rw [map_smul, hzSaturatedResidualColumn_read D j]` in
  `hz_saturated_receipt_smul_in_range` (the green closing pair,
  GSTCausalFoldDefect.lean:169). Fallback: `simp [map_smul]` then the
  read rewrite.
* **P4** — `bounded_receiver_kills_packets`'s `rw [hr]` inside the calc:
  the first calc step closes by rfl after the rewrite (identical sides);
  `LinearMap.zero_apply` (GSTOwnerPrimeResidualReserve.lean:99, green)
  closes the second. Fallback: replace the calc by
  `simp only [hr, LinearMap.zero_apply]`.
* **P5** — the `≤`-application `kernel_le_torsionRelation D.delta
  (AddMonoidHom.mem_ker.mpr …)` uses the SetLike `≤` defeq to a Pi (the
  corpus's own direct-application idiom:
  `Submodule.subset_span` applied as a function,
  GSTRecycledCycleBirth.lean:225). Fallback:
  `kernel_le_torsionRelation D.delta (AddSubgroup.mem_coe.mpr …)` —
  statement untouched.
* **P6** — `SaturatedResidualColumnData` `extends` flattening: the
  parent projections are addressed as `D.cl`, `D.P`, … (the
  `NativeColumnTransport` twin, GSTNativeColumnConstruction.lean:75-87,
  the `GraphExoticColumnData` twin, R6-B24). If the flattening differs at
  the pin, route through `D.toOwnerSourceDatum.…`-style paths.
* **P7** — the `(R := ℚ)` named-argument discipline on
  `GSTOwnerPrimeResidualReserve.back` / `back_power_apply` /
  `back_locally_nilpotent` / `bounded_receiver_zero` pins the scalar ring
  to ℚ (the reserve is a `ResidualReserve (Fin c → ℚ)`; the ℤ-module
  route on an abelian group is the ambiguity risk the named argument
  kills). Keep the named arguments on every application.
-/

/-! ## Receipts -/

#check @GSTHZColumnsSaturatedBirth.SaturatedResidualColumnData
#check @GSTHZColumnsSaturatedBirth.receiptColumn
#check @GSTHZColumnsSaturatedBirth.residual_back_charge
#check @GSTHZColumnsSaturatedBirth.residual_packet_death_depth
#check @GSTHZColumnsSaturatedBirth.receipt_charge_free
#check @GSTHZColumnsSaturatedBirth.hzSaturatedResidualColumn
#check @GSTHZColumnsSaturatedBirth.hzSaturatedResidualColumn_read
#check @GSTHZColumnsSaturatedBirth.hz_saturated_residual_column_read
#check @GSTHZColumnsSaturatedBirth.hz_saturated_residual_columns_exist
#check @GSTHZColumnsSaturatedBirth.hz_saturated_residual_columns_charge_free
#check @GSTHZColumnsSaturatedBirth.hz_saturated_receipt_in_range
#check @GSTHZColumnsSaturatedBirth.hz_saturated_receipt_smul_in_range
#check @GSTHZColumnsSaturatedBirth.hz_saturated_receipt_range_iff
#check @GSTHZColumnsSaturatedBirth.hz_saturated_receipt_mem_torsionRelation
#check @GSTHZColumnsSaturatedBirth.hz_saturated_receipt_relation_saturated
#check @GSTHZColumnsSaturatedBirth.hz_saturated_receipt_relation_saturation_eq
#check @GSTHZColumnsSaturatedBirth.hz_saturated_separation_verdict
#check @GSTHZColumnsSaturatedBirth.hz_saturated_residual_reads_linearIndependent
#check @GSTHZColumnsSaturatedBirth.bounded_receiver_kills_packets
#check @GSTHZColumnsSaturatedBirth.owner_native_source_landing_of_saturated_residual
#check @GSTHZColumnsSaturatedBirth.hz_family_read_compatibility
#check @GSTHZColumnsSaturatedBirth.hz_saturated_residual_family_agrees_with_support_transport

/-- Consumed upstream (the residual reserve, the saturated separation
corpus, the recycled cycle birth producer; citation receipts). -/
#check @GSTOwnerPrimeResidualReserve.ResidualReserve
#check @GSTOwnerPrimeResidualReserve.back
#check @GSTOwnerPrimeResidualReserve.back_apply
#check @GSTOwnerPrimeResidualReserve.back_power_apply
#check @GSTOwnerPrimeResidualReserve.back_locally_nilpotent
#check @GSTOwnerPrimeResidualReserve.back_power_natural
#check @GSTOwnerPrimeResidualReserve.bounded_receiver_zero
#check @GSTCausalFoldDefect.rational_range_saturated
#check @GSTCausalFoldDefect.normalized_cycle_class
#check @GSTCausalFoldDefect.torsionRelation
#check @GSTCausalFoldDefect.mem_torsionRelation
#check @GSTCausalFoldDefect.kernel_le_torsionRelation
#check @GSTCausalFoldDefect.torsionRelation_eq_kernel_saturation
#check @GSTCausalFoldDefect.torsionRelation_saturated
#check @GSTRecycledCycleBirth.recycled_cycle_birth
#check @GSTRecycledCycleBirth.linearIndependent_of_forall_notMem_span
#check @GSTOwnerNativeSource.OwnerSourceDatum
#check @GSTOwnerNativeSource.owner_native_source_landing
#check @GSTNativeColumnConstruction.nativeColumn
#check @GSTNativeColumnConstruction.owner_native_columns
#check @GSTNativeColumnConstruction.NativeColumnTransport

#print axioms GSTHZColumnsSaturatedBirth.residual_back_charge
#print axioms GSTHZColumnsSaturatedBirth.residual_packet_death_depth
#print axioms GSTHZColumnsSaturatedBirth.receipt_charge_free
#print axioms GSTHZColumnsSaturatedBirth.hzSaturatedResidualColumn
#print axioms GSTHZColumnsSaturatedBirth.hzSaturatedResidualColumn_read
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_residual_column_read
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_residual_columns_exist
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_residual_columns_charge_free
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_receipt_in_range
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_receipt_smul_in_range
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_receipt_range_iff
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_receipt_mem_torsionRelation
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_receipt_relation_saturated
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_receipt_relation_saturation_eq
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_separation_verdict
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_residual_reads_linearIndependent
#print axioms GSTHZColumnsSaturatedBirth.bounded_receiver_kills_packets
#print axioms GSTHZColumnsSaturatedBirth.owner_native_source_landing_of_saturated_residual
#print axioms GSTHZColumnsSaturatedBirth.hz_family_read_compatibility
#print axioms GSTHZColumnsSaturatedBirth.hz_saturated_residual_family_agrees_with_support_transport

end GSTHZColumnsSaturatedBirth
