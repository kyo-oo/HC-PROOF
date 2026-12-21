import GSTPersistentDFoldCore
import GSTNativeColumnConstruction
import Mathlib

/-!
# R6-B26 — THE D-FOLD BIRTH MECHANISM AS THE COLUMN FACTORY

Alien arm of ROUND-5 Task 5.  The three sibling transports of the hZ
matching columns — B23 division transport
(`GSTNativeColumnConstruction.lean`, kernel-green), B24 graph transport +
exotic-space projection (R6-B24), B25 saturated separation + permanent
residual birth (R6-B25) — are killed here by ONE mechanism: the columns
are the MINTED OUTPUTS of one D-fold birth schedule, and the matching law
is the birth's own grading law.

## The factory

`DFoldColumnFactory H c Pp` bundles the owner's integral receipt layer
(`proj : H →+ (Fin c → ℤ)` — the fixed integralized Hodge projection,
`basis : Fin c → H` — the landed support basis) with the D-fold engine
(`GSTPersistentDFold.Program`, the kernel-green core) and a hole-graded
carrier law:

* `shape`/`label` — the N-hole packet of the shape IS the permanent
  packet (`hpacket`, unit hole grading), the owner's
  `Program.holePacket`;
* `carriers`/`hcarry` — the graded carry: the landed basis is the
  sum over the shape's holes of the hole-labeled carriers
  (the owner's `b j = ℓ^(t j) • x j + ℓ^(ν j) • e j` shape,
  generalized to `shape.holes` carriers);
* `hread` — the arm-neutral letter-read law: every scheduled source
  letter reads the integral receipt of its carrier.

`factoryColumn Pp F j := Pp.birth (F.addr j) F.packet` — the column IS
the birth minted by the `j`-th scheduled fold from the permanent
packet.  `factory_column_graded_birth` is the birth's own grading law
(the owner's `Program.birth_of_holePacket`): the minted column is the
sum of the scheduled source letters.  `factory_columns_match` is THE
hZ DISCHARGE — the matching law
`cl (factoryColumn Pp F j) i = ((F.proj (F.basis j)) i : ℚ)` is
derived from the birth's grading law, the letter-read law and the
graded carry — never assumed.

## The wave and the terminal grades

`factoryWave` is the wave state on the permanent packet;
`wave_mints_from_permanent_packet` (the twin of the landed
`GSTGeometricTargetSpaceExtension.wave_mints_from_permanent_packet`)
records the owner's fold-stability: every scheduled mint of every run
reads the SAME permanent packet.  `terminal_run_mints_columns`: the
terminal run's mint at the column's address IS the column —
the columns are what the terminal birth grades produce.
`factoryGradedSpan` (the twin of the landed `birthFiltration`, graded
by the factory's own column schedule) carries `factoryGradedSpan_mono`,
`mint_mem_factoryGradedSpan`, `columns_mem_terminal_span` and
`run_terminal_birth_graded_columns` (the twin of the landed
`run_terminal_birth_graded`).

## One factory, three arms

* ARM 1 — DIVISION (B23's transport, consumed kernel-green):
  `divisionFactory T` schedules one fold per column over the one-hole
  shape; its letters are the B23 transported landed basis vectors
  `T.ρ (T.b j)`, whose read law is B23's OWN theorem
  `owner_native_columns` (kernel-green).  The minted columns ARE the
  B23 columns (`division_arm_minted_is_transport`), and
  `division_factory_discharges_owner_landing` re-fires the owner's
  landing engine `owner_native_source_landing` with the MINTED
  columns as `Z` — the D-fold birth supplies the native source
  columns that discharge the landing.
* ARM 2 — GRAPH/EXOTIC (B24's socket): `GraphExoticLetterSupply`
  carries the route-landed letters and the canonical-square read;
  `graph_exotic_arm_minted` mints the matching columns through the
  SAME factory and the SAME `factory_columns_match`.
* ARM 3 — SATURATED/BIRTH (B25's socket):
  `SaturatedBirthLetterSupply` carries the reserve-born letters with
  their mint receipts (`hborn`: every letter is a birth of the arm's
  own program from its permanent packet) and the saturated separation
  read; `saturated_double_birth` concludes the columns are
  SECOND-ORDER BIRTHS — births whose letters are births.

## The compatibility contract (§9)

`factory_family_read_compatibility` is the factory's twin of the
sisters' frozen contract `hz_family_read_compatibility`
(R6-B24/GSTHZColumnsGraphExotic.lean:525-530,
R6-B25/GSTHZColumnsSaturatedBirth.lean:487): any external column
family witnessing the matching law at the factory's datum reads
identically to the MINTED columns.  `division_minted_reads_like_any_family`
plugs ANY witnessing family into the division arm — B24's
graph/exotic family and B25's saturated family both witness the same
matching law at the shared datum, so every landed arm's columns read
identically to the factory's minted outputs.  The families are
COMPATIBLE, never duplicated: one factory mints, every arm reads.

## Honesty ledger

The sockets are interfaces, not B24/B25's internals: whatever the
graph/exotic or saturated/birth transport produces, if it produces
letters reading the receipts (the canonical-square / separation read),
the factory mints the matching columns.  The division arm's graded
carry is the one-hole carry — the ell-power carry structure lives
inside B23's kernel-green `owner_native_columns`, consumed whole; the
multi-hole graded carry is exercised by the two sockets.  The factory
never assumes surjectivity, exactness or primality; the landing bridge
takes the owner's own budget/unit/triangularity inputs verbatim.

Every theorem is proved from the hypotheses stated; no placeholders,
no new axioms, no kernel-bridging tactics.
-/

noncomputable section

namespace GSTDFoldBirthColumnFactory

open GSTPersistentDFold

open scoped BigOperators

/-! ## §1 The integral-to-rational cast sum (the receipt aggregation) -/

/-- The integral-to-rational cast as an additive hom, hand-rolled in the
green corpus idiom of `GSTIntegralCycleGroup.singleCarrierHom`
(GSTIntegralCycleGroup.lean:149-154: `toFun n := (n : ℚ) • …`,
`map_zero' := by simp`, `map_add' n m := by rw [Int.cast_add, …]`). -/
def intCastHom : ℤ →+ ℚ where
  toFun z := (z : ℚ)
  map_zero' := by simp
  map_add' a b := by rw [Int.cast_add]

/-- The cast of a sum is the sum of the casts — the receipt aggregation
law, through `map_sum` (the green anchor's own rw,
GSTPermanentGeometryReserve.lean:597). -/
theorem int_cast_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ((∑ k ∈ s, f k : ℤ) : ℚ) = ∑ k ∈ s, ((f k : ℤ) : ℚ) :=
  map_sum intCastHom f s

/-! ## §2 The factory -/

variable {I D A H : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]

/-- **THE D-FOLD BIRTH COLUMN FACTORY.**  The owner's integral receipt
layer (the fixed integralized Hodge projection `proj`, the landed
support basis `basis`) bundled with the kernel-green D-fold engine
(`Pp : Program I D A (Fin c → ℚ) cl`), the permanent packet (the
N-hole packet of the factory's shape, unit graded), the column
schedule `addr` (one fold address per column), the hole-graded
carriers and the arm-neutral letter-read law `hread`.  The columns are
minted by `factoryColumn`; the matching law is a THEOREM of this
datum (`factory_columns_match`), never a field. -/
structure DFoldColumnFactory (H : Type*) [AddCommGroup H] (c : ℕ)
    {cl : A →ₗ[ℚ] (Fin c → ℚ)}
    (Pp : GSTPersistentDFold.Program I D A (Fin c → ℚ) cl) where
  /-- INTEGRAL LAYER: the fixed integralized Hodge projection
  (`P`, GSTOwnerBottSupportLanding.lean:145, field of the owner's
  `OwnerSourceDatum`, GSTOwnerNativeSourceConstruction.lean:62). -/
  proj : H →+ (Fin c → ℤ)
  /-- INTEGRAL LAYER: the landed support basis (`b`, :68). -/
  basis : Fin c → H
  /-- N-COHOMOLOGY: the factory's shape — the packet is its hole packet. -/
  shape : GSTNCohomology.NShape
  /-- N-COHOMOLOGY: the channel-to-source labeling. -/
  label : Fin shape.holes → I
  /-- D-FOLD: the permanent source packet (the reserve slot). -/
  packet : GSTPersistentDFold.Sigma I
  /-- **THE PACKET LAW**: the permanent packet IS the N-hole packet of
  the shape, unit graded (the owner's `Program.holePacket`). -/
  hpacket : packet = Program.holePacket shape label (fun _ => 1)
  /-- D-FOLD: the column schedule — one fold address per column. -/
  addr : Fin c → D
  /-- The hole-labeled carriers of the graded carry. -/
  carriers : Fin c → Fin shape.holes → H
  /-- **THE GRADED CARRY**: the landed basis is the sum of the
  hole-labeled carriers (the owner's carry law shape). -/
  hcarry : ∀ j, basis j = ∑ k, carriers j k
  /-- **THE ARM-NEUTRAL LETTER-READ LAW**: every scheduled source
  letter reads the integral receipt of its carrier. -/
  hread : ∀ i j k, cl (Pp.source (addr j) (label k)) i = ((proj (carriers j k)) i : ℚ)

variable {c : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)}

variable (Pp : GSTPersistentDFold.Program I D A (Fin c → ℚ) cl)

/-- **THE MINTED COLUMN**: the birth minted by the `j`-th scheduled
fold from the permanent packet.  The columns are the factory's
outputs. -/
def factoryColumn (F : DFoldColumnFactory H c Pp) (j : Fin c) : A :=
  Pp.birth (F.addr j) F.packet

/-- **THE WAVE STATE** on the permanent packet — the reserve is never
consumed (the owner's `State` with zero memory). -/
def factoryWave (F : DFoldColumnFactory H c Pp) : Program.State I A :=
  (F.packet, 0, 0)

/-! ## §3 The birth's own grading law — the matching law -/

/-- **THE COLUMNS ARE THE GRADED BIRTHS**: the minted column is the sum
of the scheduled source letters — the birth's own grading law (the
owner's `Program.birth_of_holePacket`, through `hpacket`; the landed
extension's `packet_birth` twin, GSTGeometricTargetSpaceExtension.
lean:504-512). -/
theorem factory_column_graded_birth (F : DFoldColumnFactory H c Pp) (j : Fin c) :
    factoryColumn Pp F j = ∑ k, Pp.source (F.addr j) (F.label k) := by
  show Pp.birth (F.addr j) F.packet = _
  rw [F.hpacket, Pp.birth_of_holePacket (F.addr j) F.shape F.label (fun _ => 1)]
  simp

/-- **THE hZ DISCHARGE — THE MATCHING LAW IS THE BIRTH'S OWN GRADING
LAW.**  The read of the minted column is the rationalized integral
receipt of the landed basis: the birth's grading law
(`factory_column_graded_birth`) reads the letters, the arm-neutral
letter-read law (`hread`) turns them into receipts, the receipt
aggregation (`int_cast_sum`) sums the casts, and the graded carry
(`hcarry`) lands the sum on the basis receipt.  One factory, three
arms: every arm that supplies letters reading its carriers gets its
matching columns minted. -/
theorem factory_columns_match (F : DFoldColumnFactory H c Pp) :
    ∀ i j, cl (factoryColumn Pp F j) i = ((F.proj (F.basis j)) i : ℚ) := by
  intro i j
  rw [factory_column_graded_birth Pp F j, map_sum, Finset.sum_apply,
    Finset.sum_congr rfl (fun k _ => F.hread i j k), ← int_cast_sum]
  have h3 : (∑ k, F.proj (F.carriers j k) i : ℤ) = F.proj (F.basis j) i := by
    rw [F.hcarry j, map_sum, Finset.sum_apply]
  rw [h3]

/-! ## §4 The wave permanence and the terminal birth grades -/

/-- **THE WAVE-RESERVE PERMANENCE, FACTORY FORM** (the twin of the
landed `wave_mints_from_permanent_packet`,
GSTGeometricTargetSpaceExtension.lean:578-585): every scheduled mint of
every finite run reads the SAME permanent packet — the owner's
`run_permanent` fold-stability. -/
theorem wave_mints_from_permanent_packet (F : DFoldColumnFactory H c Pp)
    (schedule : ℕ → D) (N : ℕ) (d : D) :
    Pp.birth d (Pp.nativeRun schedule (factoryWave Pp F) N).1
      = Pp.birth d F.packet := by
  show Pp.birth d (Pp.nativeRun schedule (F.packet, 0, 0) N).1 = Pp.birth d F.packet
  rw [Pp.run_permanent schedule (F.packet, 0, 0) N]

/-- **THE TERMINAL RUN MINTS THE COLUMNS**: the terminal run's mint at
the column's address IS the minted column — the columns are what the
terminal birth grades produce, whatever schedule the wave runs. -/
theorem terminal_run_mints_columns (F : DFoldColumnFactory H c Pp)
    (schedule : ℕ → D) (N : ℕ) (j : Fin c) (hj : (j : ℕ) < N) :
    Pp.birth (F.addr j) (Pp.nativeRun schedule (factoryWave Pp F) N).1
      = factoryColumn Pp F j := by
  rw [wave_mints_from_permanent_packet Pp F schedule N (F.addr j)]
  rfl

/-- **THE BIRTH-GRADED COLUMN SPAN** (the twin of the landed
`birthFiltration`, GSTGeometricTargetSpaceExtension.lean:541-548,
graded by the factory's own column schedule): the span of the mints of
the first `n` column addresses from the permanent packet. -/
def factoryGradedSpan (F : DFoldColumnFactory H c Pp) (n : ℕ) : Submodule ℚ A :=
  Submodule.span ℚ
    {y : A | ∃ k : ℕ, k < n ∧ ∃ hk : k < c, y = Pp.birth (F.addr ⟨k, hk⟩) F.packet}

/-- **THE SPAN IS MONOTONE**: more scheduled columns never shrink the
graded mint span. -/
theorem factoryGradedSpan_mono (F : DFoldColumnFactory H c Pp) (n : ℕ) :
    factoryGradedSpan Pp F n ≤ factoryGradedSpan Pp F (n + 1) := by
  apply Submodule.span_mono
  rintro y ⟨k, hk1, hk2, rfl⟩
  exact ⟨k, by omega, hk2, rfl⟩

/-- **EVERY SCHEDULED MINT IS GRADED**: the mint of the `k`-th column
address before depth `n` lies in the depth-`n` graded span. -/
theorem mint_mem_factoryGradedSpan (F : DFoldColumnFactory H c Pp)
    (k n : ℕ) (hk1 : k < n) (hk2 : k < c) :
    Pp.birth (F.addr ⟨k, hk2⟩) F.packet ∈ factoryGradedSpan Pp F n := by
  apply Submodule.subset_span
  exact ⟨k, hk1, hk2, rfl⟩

/-- **ALL COLUMNS LIE IN THE TERMINAL SPAN**: at terminal depth `N ≥ c`
the whole column batch is graded. -/
theorem columns_mem_terminal_span (F : DFoldColumnFactory H c Pp)
    (N : ℕ) (hN : c ≤ N) (j : Fin c) :
    factoryColumn Pp F j ∈ factoryGradedSpan Pp F N := by
  have hjc : (j : ℕ) < c := j.isLt
  exact mint_mem_factoryGradedSpan Pp F (j : ℕ) N (by omega) hjc

/-- **THE RUN IS GRADED BY THE SPAN** (the twin of the landed
`run_terminal_birth_graded`): the terminal run's mint at the column's
address lands in the depth-`N` birth-graded span. -/
theorem run_terminal_birth_graded_columns (F : DFoldColumnFactory H c Pp)
    (schedule : ℕ → D) (N : ℕ) (j : Fin c) (hj : (j : ℕ) < N) :
    Pp.birth (F.addr j) (Pp.nativeRun schedule (factoryWave Pp F) N).1
      ∈ factoryGradedSpan Pp F N := by
  rw [terminal_run_mints_columns Pp F schedule N j hj]
  have hjc : (j : ℕ) < c := j.isLt
  exact mint_mem_factoryGradedSpan Pp F (j : ℕ) N (by omega) hjc

/-! ## §5 The factory's free N-shape (the graded carrier schedule) -/

/-- The free `s`-hole N-shape: `s` holes on the val-channels, genuinely
distinct — the twin of the owner's `canonicalNShape`
(GSTPermanentGeometryReserve.lean:346-353, `Fin.ext` + `omega`
idiom, kernel-green at f10a30f, log :8955). -/
abbrev freeShape (s : ℕ) : GSTNCohomology.NShape where
  holes := s
  channel := fun k => (k : ℕ)
  distinct := by
    intro i j hne heq
    exact hne (Fin.ext heq)

/-! ## §6 ARM 1 — THE DIVISION TRANSPORT (B23, consumed kernel-green) -/

/-- The division arm's factory program: one fold per column, zero fold
operators, the letters are the B23 transported landed basis vectors
`T.ρ (T.b j)` whose read law is B23's kernel-green
`owner_native_columns`.  The zero-fold naturality is the owner's own
green idiom (`finiteWorldProgram`, GSTResidualProducerComposition.
lean:227-234, kernel-green at f10a30f). -/
def divisionProgram {A H : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    {c ell : ℕ} (T : GSTNativeColumnConstruction.NativeColumnTransport A H c ell) :
    GSTPersistentDFold.Program (Fin ((freeShape 1).holes)) (Fin c) A (Fin c → ℚ) T.cl where
  nativeFold := fun _ => 0
  bettiFold := fun _ => 0
  source := fun d _ => T.ρ (T.b d)
  naturality := by
    intro d z
    simp

/-- **ARM 1 — THE DIVISION FACTORY**: B23's transport enters the
factory as the one-hole letter supply.  The graded carry is the
one-hole carry (the ell-power carry structure lives inside B23's
kernel-green discharge, consumed whole). -/
def divisionFactory {A H : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    {c ell : ℕ} (T : GSTNativeColumnConstruction.NativeColumnTransport A H c ell) :
    DFoldColumnFactory H c (divisionProgram T) where
  proj := T.P
  basis := T.b
  shape := freeShape 1
  label := fun k => k
  packet := Program.holePacket (freeShape 1) (fun k => k) (fun _ => 1)
  hpacket := rfl
  addr := fun j => j
  carriers := fun j _ => T.b j
  hcarry := by
    intro j
    rw [Fin.sum_univ_one]
  hread := fun i j _ => GSTNativeColumnConstruction.owner_native_columns T i j

/-- **THE MINTED DIVISION COLUMNS ARE THE B23 COLUMNS**: the factory's
one-fold mint at the column's address IS `nativeColumn T j` — the
division arm's transport columns are re-born as D-fold mints. -/
theorem division_arm_minted_is_transport {A H : Type*} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup H] {c ell : ℕ}
    (T : GSTNativeColumnConstruction.NativeColumnTransport A H c ell) (j : Fin c) :
    factoryColumn (divisionProgram T) (divisionFactory T) j
      = GSTNativeColumnConstruction.nativeColumn T j := by
  have h : factoryColumn (divisionProgram T) (divisionFactory T) j
      = ∑ k : Fin 1, (divisionProgram T).source
          ((divisionFactory T).addr j) ((divisionFactory T).label k) :=
    factory_column_graded_birth (divisionProgram T) (divisionFactory T) j
  rw [h, Fin.sum_univ_one]
  rfl

/-- **ARM 1's hZ DISCHARGE**: the minted division columns obey the
matching law. -/
theorem division_arm_columns_match {A H : Type*} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup H] {c ell : ℕ}
    (T : GSTNativeColumnConstruction.NativeColumnTransport A H c ell) :
    ∀ i j, T.cl (factoryColumn (divisionProgram T) (divisionFactory T) j) i
      = ((T.P (T.b j)) i : ℚ) :=
  factory_columns_match (divisionProgram T) (divisionFactory T)

/-- **ARM 1's WEAPON BRIDGE — THE MINTED COLUMNS DISCHARGE THE OWNER'S
LANDING.**  The owner's landing engine
(`GSTOwnerNativeSource.owner_native_source_landing`,
GSTOwnerNativeSourceConstruction.lean:86-98, the corpus's
`source_of_projected_support_batch` re-indexed) re-fired with
`Z :=` the MINTED division columns: the D-fold birth mechanism
supplies the native source columns whose matching law the landing
consumes, under the owner's own budget/unit/triangularity inputs
verbatim (the strengthened-landing twin,
`owner_native_source_landing_of_transport`,
GSTNativeColumnConstruction.lean:141-154). -/
theorem division_factory_discharges_owner_landing {A H : Type*} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup H] (ell c v : ℕ) [Fact ell.Prime]
    (T : GSTNativeColumnConstruction.NativeColumnTransport A H c ell)
    (hbudget : ∀ j, T.t j + v < T.ν j)
    (hd : (T.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (T.R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (T.R i j : ZMod ell) = 0)
    (hproj : ∀ i j, T.P (T.x j) i = (ell : ℤ) ^ v * T.d * T.R i j) :
    Function.Surjective T.cl := by
  have hZ : ∀ i j, T.cl (factoryColumn (divisionProgram T) (divisionFactory T) j) i
      = (T.P (T.b j) i : ℚ) :=
    division_arm_columns_match T
  exact GSTOwnerNativeSource.owner_native_source_landing ell c v
    ⟨T.cl, T.P, fun j => factoryColumn (divisionProgram T) (divisionFactory T) j,
      T.x, T.b, T.e, T.t, T.ν, T.d, T.R⟩
    hbudget hd hdiag htri T.hcarry hproj hZ

/-! ## §7 ARM 2 — THE GRAPH/EXOTIC SOCKET (B24) -/

/-- **THE GRAPH/EXOTIC ARM SOCKET**: the route-landed letters of the
graph transport with the canonical-square read — every landed letter
reads the integral receipt of its carried seed.  Whatever B24's
graph transport and exotic-space projection produce, if they produce
letters reading the receipts, the factory mints the matching
columns. -/
structure GraphExoticLetterSupply (c s : ℕ) {A : Type*} (H : Type*) [AddCommGroup A]
    [Module ℚ A] [AddCommGroup H] (cl : A →ₗ[ℚ] (Fin c → ℚ)) where
  /-- INTEGRAL LAYER: the integralized projection. -/
  proj : H →+ (Fin c → ℤ)
  /-- INTEGRAL LAYER: the landed basis. -/
  basis : Fin c → H
  /-- The carried seeds, per column and hole. -/
  carriers : Fin c → Fin s → H
  /-- **THE GRAPH CARRY**: the landed basis is the sum of the
  hole-labeled carried seeds. -/
  hcarry : ∀ j, basis j = ∑ k, carriers j k
  /-- The route-landed letters (the graph transport's output). -/
  routeLand : Fin c → Fin s → A
  /-- **THE CANONICAL-SQUARE READ**: every landed letter reads the
  integral receipt of its carried seed. -/
  hsquare : ∀ i j k, cl (routeLand j k) i = ((proj (carriers j k)) i : ℚ)

/-- The graph/exotic arm's factory program: one fold per column, the
letters are the route-landed landings (zero fold operators, the owner's
green idiom, GSTResidualProducerComposition.lean:227-234). -/
def graphExoticProgram {A H : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    {c s : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)} (S : GraphExoticLetterSupply c s H cl) :
    GSTPersistentDFold.Program (Fin ((freeShape s).holes)) (Fin c) A (Fin c → ℚ) cl where
  nativeFold := fun _ => 0
  bettiFold := fun _ => 0
  source := fun d k => S.routeLand d k
  naturality := by
    intro d z
    simp

/-- **ARM 2 — THE GRAPH/EXOTIC FACTORY.** -/
def graphExoticFactory {A H : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    {c s : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)} (S : GraphExoticLetterSupply c s H cl) :
    DFoldColumnFactory H c (graphExoticProgram S) where
  proj := S.proj
  basis := S.basis
  shape := freeShape s
  label := fun k => k
  packet := Program.holePacket (freeShape s) (fun k => k) (fun _ => 1)
  hpacket := rfl
  addr := fun j => j
  carriers := S.carriers
  hcarry := S.hcarry
  hread := fun i j k => S.hsquare i j k

/-- **ARM 2's hZ DISCHARGE**: the minted graph/exotic columns obey the
matching law — one factory, same theorem. -/
theorem graph_exotic_arm_minted {A H : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] {c s : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)}
    (S : GraphExoticLetterSupply c s H cl) :
    (∀ i j, cl (factoryColumn (graphExoticProgram S) (graphExoticFactory S) j) i
      = ((S.proj (S.basis j)) i : ℚ)) ∧
      (∀ j, factoryColumn (graphExoticProgram S) (graphExoticFactory S) j
        = ∑ k, S.routeLand j k) :=
  ⟨factory_columns_match (graphExoticProgram S) (graphExoticFactory S),
    fun j => factory_column_graded_birth (graphExoticProgram S) (graphExoticFactory S) j⟩

/-! ## §8 ARM 3 — THE SATURATED/BIRTH SOCKET (B25) -/

/-- **THE SATURATED/BIRTH ARM SOCKET**: the reserve-born letters with
their mint receipts.  Every letter is a BIRTH of the arm's own
program from its permanent residual packet (`hborn`) — the letters
themselves are minted, and the saturated separation read `hsat`
gives their receipts. -/
structure SaturatedBirthLetterSupply (c s : ℕ) {A I₂ D₂ : Type*} (H : Type*) [AddCommGroup A]
    [Module ℚ A] [AddCommGroup H] (cl : A →ₗ[ℚ] (Fin c → ℚ))
    (Pp : GSTPersistentDFold.Program I₂ D₂ A (Fin c → ℚ) cl) where
  /-- INTEGRAL LAYER: the integralized projection. -/
  proj : H →+ (Fin c → ℤ)
  /-- INTEGRAL LAYER: the landed basis. -/
  basis : Fin c → H
  /-- The hole-labeled carriers of the saturated carry. -/
  carriers : Fin c → Fin s → H
  /-- **THE SATURATED CARRY**: the landed basis is the sum of the
  hole-labeled carriers. -/
  hcarry : ∀ j, basis j = ∑ k, carriers j k
  /-- The arm's permanent residual packets. -/
  bpacket : Fin c → Fin s → GSTPersistentDFold.Sigma I₂
  /-- The arm's mint addresses. -/
  baddr : Fin c → Fin s → D₂
  /-- The reserve-born letters. -/
  born : Fin c → Fin s → A
  /-- **THE PERMANENT RESIDUAL BIRTH**: every letter is a birth of the
  arm's own program from its permanent packet. -/
  hborn : ∀ j k, born j k = Pp.birth (baddr j k) (bpacket j k)
  /-- **THE SATURATED SEPARATION READ**: every born letter reads the
  integral receipt of its carrier. -/
  hsat : ∀ i j k, cl (born j k) i = ((proj (carriers j k)) i : ℚ)

/-- The saturated/birth arm's factory program: one fold per column,
the letters are the reserve-born landings (zero fold operators, the
owner's green idiom, GSTResidualProducerComposition.lean:227-234). -/
def saturatedBirthProgram {A H I₂ D₂ : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] {c s : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)}
    {Pp : GSTPersistentDFold.Program I₂ D₂ A (Fin c → ℚ) cl}
    (S : SaturatedBirthLetterSupply c s H cl Pp) :
    GSTPersistentDFold.Program (Fin ((freeShape s).holes)) (Fin c) A (Fin c → ℚ) cl where
  nativeFold := fun _ => 0
  bettiFold := fun _ => 0
  source := fun d k => S.born d k
  naturality := by
    intro d z
    simp

/-- **ARM 3 — THE SATURATED/BIRTH FACTORY.** -/
def saturatedBirthFactory {A H I₂ D₂ : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] {c s : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)}
    {Pp : GSTPersistentDFold.Program I₂ D₂ A (Fin c → ℚ) cl}
    (S : SaturatedBirthLetterSupply c s H cl Pp) :
    DFoldColumnFactory H c (saturatedBirthProgram S) where
  proj := S.proj
  basis := S.basis
  shape := freeShape s
  label := fun k => k
  packet := Program.holePacket (freeShape s) (fun k => k) (fun _ => 1)
  hpacket := rfl
  addr := fun j => j
  carriers := S.carriers
  hcarry := S.hcarry
  hread := fun i j k => S.hsat i j k

/-- **ARM 3's hZ DISCHARGE**: the minted saturated/birth columns obey
the matching law — one factory, same theorem. -/
theorem saturated_birth_arm_minted {A H I₂ D₂ : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] {c s : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)}
    {Pp : GSTPersistentDFold.Program I₂ D₂ A (Fin c → ℚ) cl}
    (S : SaturatedBirthLetterSupply c s H cl Pp) :
    (∀ i j, cl (factoryColumn (saturatedBirthProgram S) (saturatedBirthFactory S) j) i
      = ((S.proj (S.basis j)) i : ℚ)) ∧
      (∀ j, factoryColumn (saturatedBirthProgram S) (saturatedBirthFactory S) j
        = ∑ k, S.born j k) :=
  ⟨factory_columns_match (saturatedBirthProgram S) (saturatedBirthFactory S),
    fun j => factory_column_graded_birth (saturatedBirthProgram S) (saturatedBirthFactory S) j⟩

/-- **THE DOUBLE BIRTH — ARM 3's RECEIPT**: the minted saturated
columns are SECOND-ORDER BIRTHS — the columns are births of letters
that are themselves births of the arm's own program from its
permanent residual packets. -/
theorem saturated_double_birth {A H I₂ D₂ : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] {c s : ℕ} {cl : A →ₗ[ℚ] (Fin c → ℚ)}
    {Pp : GSTPersistentDFold.Program I₂ D₂ A (Fin c → ℚ) cl}
    (S : SaturatedBirthLetterSupply c s H cl Pp) (j : Fin c) :
    factoryColumn (saturatedBirthProgram S) (saturatedBirthFactory S) j
      = ∑ k, Pp.birth (S.baddr j k) (S.bpacket j k) := by
  rw [(saturated_birth_arm_minted S).2 j]
  exact Finset.sum_congr rfl fun k _ => S.hborn j k

/-! ## §9 One factory, every family — the compatibility contract -/

/-- **THE MINTED COLUMNS ARE THE OWNER'S hZ FAMILY**: existence form at
the factory — the columns exist as an explicit family obeying the
matching law (the `hz_graph_exotic_columns_exist` shape,
R6-B24/GSTHZColumnsGraphExotic.lean:478-480). -/
theorem factory_columns_exist (F : DFoldColumnFactory H c Pp) :
    ∃ Z : Fin c → A, ∀ i j, cl (Z j) i = ((F.proj (F.basis j)) i : ℚ) :=
  ⟨fun j => factoryColumn Pp F j, factory_columns_match Pp F⟩

/-- **THE FACTORY'S FAMILY COMPATIBILITY** — the twin of the sisters'
frozen contract `hz_family_read_compatibility`
(R6-B24/GSTHZColumnsGraphExotic.lean:525-530,
R6-B25/GSTHZColumnsSaturatedBirth.lean:487): any external column
family witnessing the matching law at the factory's own datum reads
identically to the MINTED factory columns.  Every landed arm's family
— B23's transport columns, B24's graph/exotic columns, B25's
saturated-residual columns — witnesses the same matching law at the
shared datum, so all of them read identically to the factory's
outputs: the families are COMPATIBLE, never duplicated. -/
theorem factory_family_read_compatibility (F : DFoldColumnFactory H c Pp)
    (Z : Fin c → A)
    (hZ : ∀ i j, cl (Z j) i = ((F.proj (F.basis j)) i : ℚ)) (i j : Fin c) :
    cl (factoryColumn Pp F j) i = cl (Z j) i :=
  (factory_columns_match Pp F i j).trans (hZ i j).symm

/-- **THE MINTED DIVISION COLUMNS READ LIKE EVERY LANDING FAMILY**:
B23's arm at the owner's transport datum — any column family
witnessing the hZ matching law there (B24's graph/exotic family via
`hz_graph_exotic_column_read`, B25's saturated family via
`hz_saturated_residual_column_read`, B23's own transport columns via
`owner_native_columns`) reads identically to the factory's MINTED
division columns.  One factory mints; every landed arm reads. -/
theorem division_minted_reads_like_any_family {A H : Type*} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup H] {c ell : ℕ}
    (T : GSTNativeColumnConstruction.NativeColumnTransport A H c ell)
    (Z : Fin c → A)
    (hZ : ∀ i j, T.cl (Z j) i = ((T.P (T.b j)) i : ℚ)) (i j : Fin c) :
    T.cl (factoryColumn (divisionProgram T) (divisionFactory T) j) i
      = T.cl (Z j) i :=
  (division_arm_columns_match T i j).trans (hZ i j).symm

/-! ## Receipts -/

#check @int_cast_sum
#check @factory_column_graded_birth
#check @factory_columns_match
#check @wave_mints_from_permanent_packet
#check @terminal_run_mints_columns
#check @factoryGradedSpan_mono
#check @mint_mem_factoryGradedSpan
#check @columns_mem_terminal_span
#check @run_terminal_birth_graded_columns
#check @division_arm_minted_is_transport
#check @division_arm_columns_match
#check @division_factory_discharges_owner_landing
#check @graph_exotic_arm_minted
#check @saturated_birth_arm_minted
#check @saturated_double_birth
#check @factory_columns_exist
#check @factory_family_read_compatibility
#check @division_minted_reads_like_any_family

/- The owner's primitives consumed (pinned by module:line in the notes). -/
#check GSTPersistentDFold.Program.birth
#check GSTPersistentDFold.Program.birth_of_holePacket
#check GSTPersistentDFold.Program.holePacket
#check GSTPersistentDFold.Program.run_permanent
#check GSTPersistentDFold.Sigma
#check GSTPersistentDFold.Program.State
#check GSTNCohomology.NShape
#check GSTNativeColumnConstruction.NativeColumnTransport
#check GSTNativeColumnConstruction.nativeColumn
#check GSTNativeColumnConstruction.owner_native_columns
#check GSTOwnerNativeSource.owner_native_source_landing

#print axioms int_cast_sum
#print axioms factory_column_graded_birth
#print axioms factory_columns_match
#print axioms wave_mints_from_permanent_packet
#print axioms terminal_run_mints_columns
#print axioms factoryGradedSpan_mono
#print axioms mint_mem_factoryGradedSpan
#print axioms columns_mem_terminal_span
#print axioms run_terminal_birth_graded_columns
#print axioms division_arm_minted_is_transport
#print axioms division_arm_columns_match
#print axioms division_factory_discharges_owner_landing
#print axioms graph_exotic_arm_minted
#print axioms saturated_birth_arm_minted
#print axioms saturated_double_birth
#print axioms factory_columns_exist
#print axioms factory_family_read_compatibility
#print axioms division_minted_reads_like_any_family

end GSTDFoldBirthColumnFactory

end -- noncomputable section

/-!
MODULE STATUS (R6-B26 — ROUND-5 Task 5, alien arm: the D-fold birth
mechanism as the column factory).

The kill chain, every step a theorem:

1. `factory_column_graded_birth` — the minted column is the graded sum
   of scheduled letters (the owner's `birth_of_holePacket`, unit hole
   grading, through `hpacket`).
2. `factory_columns_match` — THE hZ DISCHARGE: birth grading + letter
   read + receipt aggregation (`int_cast_sum`) + graded carry.
3. `wave_mints_from_permanent_packet` / `terminal_run_mints_columns` /
   `run_terminal_birth_graded_columns` — the columns are what the
   terminal birth grades produce; the wave never consumes the packet.
4. ARM 1 consumes B23's kernel-green discharge whole and re-fires the
   owner's landing engine with MINTED columns.
5. ARMS 2/3 enter through one socket shape each; the SAME
   `factory_columns_match` mints their matching columns; arm 3's
   columns are second-order births.
6. §9 — the compatibility contract: `factory_family_read_compatibility`
   and `division_minted_reads_like_any_family` force every witnessing
   family (B23's, B24's, B25's) to read identically to the minted
   columns.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new
axioms; expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.  REGISTRATION NOTE: new
root, import cone `GSTPersistentDFoldCore` (kernel-green via the
`GSTOwnerPrimeResidualReserve` / `GSTDFoldSupportExistence` cones),
`GSTNativeColumnConstruction` (B23's round-5 landing) and `Mathlib`
(the green anchor idiom, `GSTPersistentHilbertReturn.lean:3`).
-/
