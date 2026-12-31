import GSTExoticNavigationSource
import GSTCardinalDefectTermination
import GSTExoticSpaceConstruction
import GSTOwnerExoticGluing
import GSTCarryLawFiniteWorld
import GSTOwnerDefectAmplification

/-!
# G6-5 — THE EXOTIC Π SOURCE EXISTENCE AT ARBITRARY CHARTS, NONCIRCULAR

The source-existence the exotic lane owed: every class of an ARBITRARY
chart has a source under the exotic Π's corrected read — with the
source-completeness CONSTRUCTED by the owner's wave telescope, never
assumed.

**What this module kills.**

1. `GSTExoticNavigationSource.ExoticNavigation` carries the satellite
   source-completeness as an ASSUMED FIELD — `hexactE : ∀ b : BE, ∃ a : A,
   redE a = b` (GSTExoticNavigationSource.lean:117-124), listed by that
   module's own ledger as an input "the application must supply"
   (:69-79, item 2).  The owner's order forbids assumed
   source-completeness outright.  THIS module discharges that field AT
   THE EXOTIC Π OF EVERY CHART: `chartNavigation` (§6) builds the
   navigation datum with `hexactE` a PROOF TERM — the wave telescope's
   explicit jet sum — and the corpus's own navigation law
   `exotic_navigation_law` / `ambient_sources_of_exotic` /
   `exotic_bypass_of_live_charge` then fire at the datum, one application
   each, sources landing even against a LIVE nonzero ambient charge.
2. `GSTExoticSpaceConstruction.satellite_sources` (GSTExoticSpaceConstruction.
   lean:22-24) consumes `IsNilpotent E` as a bare hypothesis.  Here the
   nilpotence is an OUTPUT of the owner's wave laws wherever a uniform
   bound exists (`chart_defect_nilpotent` through
   `GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index`,
   never a matrix computation), and — the sharper law minted here — the
   SOURCE EXISTENCE ITSELF NEEDS NO BOUND AT ALL: the owner's sharp
   per-state termination `defect_iterates_terminate` (the state's own
   wave index kills the iterate) composed with the owner's jet
   telescoping identity `GSTOwnerExoticGluing.finite_jet_telescoping`
   gives every class the EXPLICIT source term
   `∑_{j ≤ waveIndex y} E^j y` (§2).  A formula, not an assumption.

**The arbitrary chart.**  `B` is any ℚ-module: any world's read space,
any weight, any fiber, any submodule-carrier — no smoothness, no
finiteness, no dimension, no basis, no world data.  The chart's ONLY
exotic input is the wave receipt `w : CardinalWaveDefect B` — the
owner's annihilation/recurrence laws on the defect operator
(GSTCardinalDefectTermination.lean:57-62), the structure
`GSTExoticDefectOperator.defectOperator_cardinalWaveDefect`
manufactures at a live chart (the G6-3 sibling's lane).  The uniform
bound `hbound : ∃ N, ∀ x, w.waveIndex x ≤ N` enters ONLY where a
uniform nilpotence index is consumed (§3's carry wall, §4's
eventually-native bound, the gap-(c) shape).

## THE FROZEN STATEMENTS

* `exotic_source_existence w y : ∃ s, satelliteRead w.defect s = y`
  — bound-free, the witness the explicit jet formula (§2).
* `chart_satellite_surjective w : Function.Surjective (satelliteRead w.defect)`
  and `chart_return_surjective w : Function.Surjective (LinearMap.id - w.defect)`
  — bound-free; the latter is the owner's gluing `hreturn` premise,
  CONSTRUCTED (consumed by §4/§5).
* `chart_residual_rank_le_interface`, `chart_source_birth`,
  `chart_native_cycle_birth` — the owner's gluing rank law and the
  interface-collision source births (GSTOwnerExoticGluing:47-64,
  :91-139, :145-174) fired at the arbitrary chart with the constructed
  return.
* `chartNavigation w delta` + `chart_navigation_sources`,
  `chart_navigation_surjective`, `chart_navigation_read_surjective`,
  `chart_navigation_live_bypass` — the corpus's navigation interface at
  the exotic Π, the completeness field DISCHARGED (§6).
* `chart_carry_wall` — the carry law's Wall 3 at the chart: a charge
  carried by the wave defect is identically zero (bounded lane, §3).
* `chart_nontrivial_source_completeness` — the producer gap (c)
  re-armed: a NONZERO bounded wave defect yields the exact conjunct
  shape `GSTResidualProducerComposition.producer_residual_gap`
  consumes (§8).

## HONEST INPUTS (named, never hidden)

`w` the wave receipt (the owner's laws as chart data); `hbound`/`hN`
the uniform index bound where a uniform nilpotence is consumed; the
gluing/birth sector data (`W F Bd C hglue hF`, the read/write system
`e r U hr hδ hwidth`, the packet data `cl cl0 letters packet nativeRead
hnat`) as named chart data — exactly the shapes
`GSTExoticDefectOperator` §5 PROVES at the N-hole defect site; `hcarry`
the Wall-3 carry premise.  NOT CLAIMED: that any particular world
supplies a nonzero wave defect at a live chart (G6-3's lane); the
detection charge's nonvanishing (G6-1's lane); the monogenic/higher-rank
separation (G6-4's lane).  The `defect_telescope_composite` trap
(GSTCardinalDefectTermination.lean:218-234) is NOT fired — `hrepair` is
false for a defect at the reserve (the W6-E §8 seam note).

KERNEL LEDGER: no placeholder tokens, no kernel-bridging tactics, no
new axioms, no native decision procedures (grep-gated below); the
kernel verdict is CI's (repo law: no local Lean).  DESIGNATED CI REPAIR
POINTS are listed at the end of the file.  Every consumed name is
pin-verified by file:line in the strike notes.
-/

noncomputable section
namespace GSTExoticSourceExistence

open GSTCardinalDefectTermination GSTOwnerExoticGluing GSTOwnerDefectAmplification
  GSTCarryLawFiniteWorld GSTExoticNavigationSource
open scoped BigOperators

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-! ## §1 The sharp source term — the bound-free core

The owner's sharp termination law (`GSTCardinalDefectTermination.
defect_iterates_terminate`, :91-94: the state's OWN wave index kills
the iterate) composes with the owner's jet telescoping identity
(`GSTOwnerExoticGluing.finite_jet_telescoping`, :21-36) to give every
chart class an EXPLICIT source under the corrected read — no uniform
bound, no finiteness, no dimension.  This is the noncircularity
receipt: the source is a FORMULA, the termination is the wave law's
output, and no completeness hypothesis appears anywhere. -/

/-- **THE SHARP SOURCE TERM.**  The truncated telescope at the state's
own wave index — the explicit jet sum the wave law certifies. -/
def sharpSourceTerm (w : CardinalWaveDefect B) (y : B) : B :=
  ∑ j ∈ Finset.range (w.waveIndex y + 1), (w.defect ^ j) y

/-- **THE SHARP SOURCE LAW** (the minted composition: the owner's sharp
termination × the owner's jet telescoping).  The corrected read sends
the sharp source term to the class. -/
theorem sharpSourceTerm_source (w : CardinalWaveDefect B) (y : B) :
    ((LinearMap.id : B →ₗ[ℚ] B) - w.defect) (sharpSourceTerm w y) = y := by
  have h0 : (w.defect ^ (w.waveIndex y + 1)) y = 0 := defect_iterates_terminate w y
  have ht := finite_jet_telescoping w.defect (w.waveIndex y + 1) y
  rw [h0, sub_zero] at ht
  simpa only [sharpSourceTerm, LinearMap.sub_apply, LinearMap.id_apply] using ht

/-- The satellite-read spelling of the sharp source law
(`satelliteRead E = LinearMap.id - E` by definition,
GSTExoticSpaceConstruction.lean:17-18). -/
theorem sharpSourceTerm_satellite (w : CardinalWaveDefect B) (y : B) :
    GSTExoticSpaceConstruction.satelliteRead w.defect (sharpSourceTerm w y) = y :=
  sharpSourceTerm_source w y

/-- **THE HEADLINE THEOREM — THE NONCIRCULAR SOURCE EXISTENCE AT
ARBITRARY CHARTS, BOUND-FREE.**  Every class `y` of an arbitrary chart
carrying a wave defect (the owner's annihilation/recurrence receipt
alone) has a source under the exotic Π's corrected read; the witness is
the explicit jet formula `sharpSourceTerm w y`.  No nilpotence
hypothesis, no uniform bound, no finiteness, no basis, no
source-completeness premise — the wave receipt is the ONLY chart input.
The exotic producer's source-completeness named at
`GSTResidualProducerComposition.lean:399-400` (gap (c)) is hereby a
theorem of the wave laws at every chart where the wave receipt lives. -/
theorem exotic_source_existence (w : CardinalWaveDefect B) (y : B) :
    ∃ s : B, GSTExoticSpaceConstruction.satelliteRead w.defect s = y :=
  ⟨sharpSourceTerm w y, sharpSourceTerm_satellite w y⟩

/-- **THE BOUND-FREE SURJECTIVITY** (satellite spelling): the exotic Π's
corrected read is surjective from the wave receipt alone — the
explicit-source theorem packaged for the corpus's `Function.Surjective`
consumers. -/
theorem chart_satellite_surjective (w : CardinalWaveDefect B) :
    Function.Surjective
      (GSTExoticSpaceConstruction.satelliteRead w.defect) :=
  fun y => ⟨sharpSourceTerm w y, sharpSourceTerm_satellite w y⟩

/-- **THE BOUND-FREE RETURN** (the owner's gluing spelling
`LinearMap.id - E`): the return premise `hreturn` of every gluing and
birth law of `GSTOwnerExoticGluing` is CONSTRUCTED at the arbitrary
chart — never assumed.  This is the term §4/§5 feed into the owner's
theorems. -/
theorem chart_return_surjective (w : CardinalWaveDefect B) :
    Function.Surjective ((LinearMap.id : B →ₗ[ℚ] B) - w.defect) :=
  fun y => ⟨sharpSourceTerm w y, sharpSourceTerm_source w y⟩

/-! ## §2 The uniform lane — nilpotence and the explicit inverse

Where a UNIFORM index bound exists, the wave law yields global
nilpotence (`defect_nilpotent_of_bounded_index`) and the corpus's own
telescope route (`satellite_sources`, `surjective_return_of_nilpotent`)
lands the same surjectivity §1 minted — the two routes agree.  The
uniform source term is the arbitrary-chart twin of the corpus's
explicit finite inverse (`GSTExoticDefectOperator.defect_return_inverse`,
:256-263). -/

/-- **NILPOTENCE FROM THE WAVE LAW** — the uniform bound's output, never
an assumption; the proof term IS the wave-index nilpotence law. -/
theorem chart_defect_nilpotent (w : CardinalWaveDefect B)
    (hbound : ∃ N, ∀ x, w.waveIndex x ≤ N) : IsNilpotent w.defect :=
  defect_nilpotent_of_bounded_index w hbound

/-- **THE UNIFORM SOURCE TERM**: one depth `N` serves every class — the
explicit finite inverse of the corrected read at the chart. -/
def chart_source_term (w : CardinalWaveDefect B) (N : ℕ) (y : B) : B :=
  ∑ j ∈ Finset.range (N + 1), (w.defect ^ j) y

/-- The uniform source term is a source whenever `N` bounds the wave
index (the exact twin of `GSTExoticDefectOperator.defect_return_inverse`
:256-263 at the arbitrary chart). -/
theorem chart_source_term_source (w : CardinalWaveDefect B) (N : ℕ)
    (hN : ∀ x, w.waveIndex x ≤ N) (y : B) :
    ((LinearMap.id : B →ₗ[ℚ] B) - w.defect) (chart_source_term w N y) = y := by
  have h0 : (w.defect ^ (N + 1)) y = 0 := defect_iterates_vanish_of_le w N y (hN y)
  have ht := finite_jet_telescoping w.defect (N + 1) y
  rw [h0, sub_zero] at ht
  simpa only [chart_source_term, LinearMap.sub_apply, LinearMap.id_apply] using ht

/-- The satellite spelling of the uniform source law. -/
theorem chart_source_term_satellite (w : CardinalWaveDefect B) (N : ℕ)
    (hN : ∀ x, w.waveIndex x ≤ N) (y : B) :
    GSTExoticSpaceConstruction.satelliteRead w.defect (chart_source_term w N y) = y :=
  chart_source_term_source w N hN y

/-- **THE TWO ROUTES AGREE**: the corpus's own telescope
(`satellite_sources` consuming `IsNilpotent`, the route of
`GSTResidualProducerComposition.finite_world_exotic_satellite` :276-285)
lands the surjectivity §1 already minted bound-free — the uniform lane
changes nothing about the source existence, it only buys the single
nilpotence index the carry wall and the composite laws consume. -/
theorem chart_satellite_sources_of_nilpotent (w : CardinalWaveDefect B)
    (hbound : ∃ N, ∀ x, w.waveIndex x ≤ N) :
    Function.Surjective
      (GSTExoticSpaceConstruction.satelliteRead w.defect) :=
  GSTExoticSpaceConstruction.satellite_sources w.defect
    (chart_defect_nilpotent w hbound)

/-! ## §3 The charge face — the carry walls at the chart -/

/-- **THE CORRECTED READ'S SOURCE CLASSES ARE CHARGE-FREE** for any
charge the defect carries — bound-free (the corpus's
`satellite_charge_vanishes` at the arbitrary chart; no nilpotence
needed: the carry law alone kills the charge of `b - E b`). -/
theorem chart_satellite_charge_vanishes (w : CardinalWaveDefect B)
    {T : Type*} [AddCommGroup T] (delta : B →+ T)
    (hcarry : ∀ b, delta (w.defect b) = delta b) (b : B) :
    delta (GSTExoticSpaceConstruction.satelliteRead w.defect b) = 0 :=
  GSTExoticSpaceConstruction.satellite_charge_vanishes w.defect delta hcarry b

/-- **THE CARRY WALL AT THE ARBITRARY CHART (Wall 3).**  A charge carried
by a bounded wave defect is identically zero — nilpotence derived from
the wave law (§2), the carry law the named premise.  Consequence: a
NONZERO charge can never satisfy the carry law at a bounded wave
defect; detection (the G6-1 lane) must live off the carry wall, exactly
as `GSTCarryNonTension` (the non-tension branch) prescribes. -/
theorem chart_carry_wall (w : CardinalWaveDefect B)
    (hbound : ∃ N, ∀ x, w.waveIndex x ≤ N)
    {T : Type*} [AddCommGroup T] (delta : B →+ T)
    (hcarry : ∀ b, delta (w.defect b) = delta b) : delta = 0 :=
  GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta w.defect
    (chart_defect_nilpotent w hbound) hcarry

/-- The wall's iff form at the chart: at a bounded wave defect the carry
law and the vanishing of the charge are equivalent. -/
theorem chart_carry_iff_charge_zero (w : CardinalWaveDefect B)
    (hbound : ∃ N, ∀ x, w.waveIndex x ≤ N)
    {T : Type*} [AddCommGroup T] (delta : B →+ T) :
    (∀ b, delta (w.defect b) = delta b) ↔ delta = 0 :=
  GSTCarryLawFiniteWorld.nilpotent_carry_iff_charge_zero delta w.defect
    (chart_defect_nilpotent w hbound)

/-! ## §4 The owner's gluing fired at the chart — rank bounds

The owner's interface-budget laws with `E := w.defect` and the return
CONSTRUCTED (§1): no surjectivity assumption enters. -/

/-- **THE INTERFACE BUDGET LAW AT THE ARBITRARY CHART**: under the
gluing decomposition `y - E y = F y + Bd (C y)` with the repair landing
in the genuine source sector `W`, the residual quotient of the chart is
carried by the boundary interface `K` — the owner's
`residual_rank_le_interface` (GSTOwnerExoticGluing.lean:47-64) with
`hreturn` the constructed return (bound-free). -/
theorem chart_residual_rank_le_interface (w : CardinalWaveDefect B)
    {K : Type*} [AddCommGroup K] [Module ℚ K] [FiniteDimensional ℚ K]
    (W : Submodule ℚ B) (F : B →ₗ[ℚ] B) (Bd : K →ₗ[ℚ] B) (C : B →ₗ[ℚ] K)
    (hF : ∀ y, F y ∈ W)
    (hglue : ∀ y, y - w.defect y = F y + Bd (C y)) :
    Module.finrank ℚ (B ⧸ W) ≤ Module.finrank ℚ K :=
  residual_rank_le_interface W F w.defect Bd C hF hglue (chart_return_surjective w)

/-- **THE EVENTUALLY-NATIVE FACE**: the same bound needs NO return at all
when the residual jet terminates in the source sector — and the wave law
supplies that termination itself: `(E ^ (N+1)) y = 0 ∈ W`
(`defect_iterates_vanish_of_le`, the uniform lane).  The owner's
`residual_rank_le_eventually_native_interface`
(GSTOwnerExoticGluing.lean:69-87) with the termination DISCHARGED from
the wave receipt. -/
theorem chart_residual_rank_eventually_native (w : CardinalWaveDefect B)
    (N : ℕ) (hN : ∀ x, w.waveIndex x ≤ N)
    {K : Type*} [AddCommGroup K] [Module ℚ K] [FiniteDimensional ℚ K]
    (W : Submodule ℚ B) (F : B →ₗ[ℚ] B) (Bd : K →ₗ[ℚ] B) (C : B →ₗ[ℚ] K)
    (hF : ∀ y, F y ∈ W)
    (hglue : ∀ y, y - w.defect y = F y + Bd (C y)) :
    Module.finrank ℚ (B ⧸ W) ≤ Module.finrank ℚ K :=
  residual_rank_le_eventually_native_interface W F w.defect Bd C hF hglue (N + 1)
    (fun y => by
      rw [defect_iterates_vanish_of_le w N y (hN y)]
      exact Submodule.zero_mem W)

/-! ## §5 The source birth — the owner's collision laws at the chart

The owner's interface-collision births (GSTOwnerExoticGluing.91-174):
ACTUAL SOURCES BORN from the width condition, the return CONSTRUCTED.
These are the noncircular source-existence laws in their strongest
form — sources are minted, never assumed. -/

/-- **THE SOURCE BIRTH AT THE ARBITRARY CHART**: under the gluing
decomposition and the width condition `finrank K < card I`, the
interface collision births an actual source `x ∈ U` out of a reserve
witness — the owner's `source_birth_of_interface_collision`
(GSTOwnerExoticGluing.lean:91-139) with `E := w.defect` and the return
the CONSTRUCTED telescope (§1, bound-free).  Every premise is named
chart data (the read/write system `e r`, the sectors `W U`, the
interface `K Bd C`, the decomposition `hglue`); the conclusion is the
owner's own birth statement verbatim. -/
theorem chart_source_birth (w : CardinalWaveDefect B)
    {X K I : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup K] [Module ℚ K]
    [Fintype I] [DecidableEq I]
    [FiniteDimensional ℚ B] [FiniteDimensional ℚ K]
    (U : Submodule ℚ X) (W : Submodule ℚ B) (e : I → X →ₗ[ℚ] B) (r : I → B →ₗ[ℚ] X)
    (hr : ∀ i, W ≤ U.comap (r i))
    (hδ : ∀ i j x, r i (e j x) = if i = j then x else 0)
    (F : B →ₗ[ℚ] B) (hF : ∀ y, F y ∈ W) (Bd : K →ₗ[ℚ] B) (C : B →ₗ[ℚ] K)
    (hglue : ∀ y, y - w.defect y = F y + Bd (C y))
    (hwidth : Module.finrank ℚ K < Fintype.card I) (x : X) :
    ∃ (c : I → ℚ) (i : I) (z : B),
      c i ≠ 0 ∧ C z = 0 ∧ F z = targetWave e x c ∧
        x = (c i)⁻¹ • r i (F z) ∧ x ∈ U :=
  source_birth_of_interface_collision U W e r hr hδ F w.defect Bd C hF hglue
    (chart_return_surjective w) hwidth x

/-- **THE NATIVE CYCLE BIRTH AT THE ARBITRARY CHART**: the permanent-
reserve form of the collision — the repair is a finite-support packet of
independently supplied genuine cycle letters, and the birth yields an
EXPLICIT NATIVE CYCLE equal to the target class `x`.  The owner's
`native_cycle_of_packet_interface_collision`
(GSTOwnerExoticGluing.lean:145-174) with `E := w.defect` and the return
the CONSTRUCTED telescope.  This is the column-birth law the native
source landing (the owner's order, Task 5) consumes: the matching
native cycle columns are MINTED at the chart, not assumed. -/
theorem chart_native_cycle_birth (w : CardinalWaveDefect B)
    {A A0 J X K I : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup A0] [Module ℚ A0]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup K] [Module ℚ K]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [FiniteDimensional ℚ B] [FiniteDimensional ℚ K]
    (cl : A →ₗ[ℚ] B) (cl0 : A0 →ₗ[ℚ] X) (letters : J → A)
    (packet : B →ₗ[ℚ] (J →₀ ℚ))
    (e : I → X →ₗ[ℚ] B) (r : I → B →ₗ[ℚ] X)
    (nativeRead : I → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (nativeRead i a) = r i (cl a))
    (hδ : ∀ i j x, r i (e j x) = if i = j then x else 0)
    (Bd : K →ₗ[ℚ] B) (C : B →ₗ[ℚ] K)
    (hglue : ∀ y, y - w.defect y =
      cl (Finsupp.linearCombination ℚ letters (packet y)) + Bd (C y))
    (hwidth : Module.finrank ℚ K < Fintype.card I) (x : X) :
    ∃ (c : I → ℚ) (i : I) (z : B),
      c i ≠ 0 ∧ C z = 0 ∧
        cl0 ((c i)⁻¹ • nativeRead i
          (Finsupp.linearCombination ℚ letters (packet z))) = x :=
  native_cycle_of_packet_interface_collision cl cl0 letters packet e r nativeRead
    hnat hδ w.defect Bd C hglue (chart_return_surjective w) hwidth x

/-! ## §6 The navigation bridge — the assumed completeness field KILLED

The corrected read as an additive homomorphism (the navigation
interface's coefficient-layer doctrine: additive only,
GSTExoticNavigationSource's own layer law), then the corpus's
`ExoticNavigation` datum AT THE EXOTIC Π with the completeness field
`hexactE` DISCHARGED BY THE TELESCOPE (§1's explicit source) — the
interface's assumed input is now a theorem at every wave chart.  The
transport is the identity at this datum; the bridge's content is the
FIELD DISCHARGE (the interface runs at the exotic Π with zero assumed
completeness), and the corpus's navigation law then applies verbatim —
including the live-obstruction bypass: sources land even when the
ambient charge is nonzero at some class. -/

/-- The corrected read as an additive homomorphism (the navigation
interface's additive coefficient layer). -/
def satelliteAddRead (w : CardinalWaveDefect B) : B →+ B where
  toFun b := GSTExoticSpaceConstruction.satelliteRead w.defect b
  map_zero' := map_zero _
  map_add' x y := map_add _ x y

/-- The additive spelling of the corrected read (definitionally the
satellite read). -/
theorem satelliteAddRead_apply (w : CardinalWaveDefect B) (b : B) :
    satelliteAddRead w b = GSTExoticSpaceConstruction.satelliteRead w.defect b :=
  rfl

/-- The additive spelling of the sharp source law: the completeness
field's proof term for the navigation datum. -/
theorem satelliteAddRead_source (w : CardinalWaveDefect B) (b : B) :
    satelliteAddRead w (sharpSourceTerm w b) = b := by
  rw [satelliteAddRead_apply]
  exact sharpSourceTerm_satellite w b

/-- **THE NAVIGATION DATUM AT THE EXOTIC Π OF EVERY WAVE CHART.**  The
corpus's `ExoticNavigation` (GSTExoticNavigationSource.lean:103-124)
with: the ambient read AND the satellite read the corrected read (the
exotic Π's own reading of the exotic source sector); the ambient charge
`delta` a FREE parameter (the obstruction, nonzero allowed); the
satellite charge ZERO (the exotic space has no obstruction — `hzeroE`
holds by the zero homomorphism); the transport the identity; and
**`hexactE` a PROOF TERM** — the wave telescope's explicit jet source
(§1), the very field the corpus listed as an application input.  The
navigation interface runs at the exotic Π with ZERO assumed
source-completeness. -/
def chartNavigation (w : CardinalWaveDefect B)
    {T : Type*} [AddCommGroup T] (delta : B →+ T) :
    GSTExoticNavigationSource.ExoticNavigation B B T B T where
  red := satelliteAddRead w
  delta := delta
  redE := satelliteAddRead w
  deltaE := 0
  π := AddMonoidHom.id B
  hzeroE := fun b => rfl
  hexactE := fun b => ⟨sharpSourceTerm w b, satelliteAddRead_source w b⟩
  hπ := fun a => rfl

/-- **THE NAVIGATION LAW FIRES AT THE DATUM** — one application of the
corpus's `exotic_navigation_law` (:155-159): every transported satellite
class is the read of an actual source, the completeness field a theorem
of the wave laws. -/
theorem chart_navigation_sources (w : CardinalWaveDefect B)
    {T : Type*} [AddCommGroup T] (delta : B →+ T) (b : B) :
    ∃ a : B, (chartNavigation w delta).red a = (chartNavigation w delta).π b :=
  exotic_navigation_law (chartNavigation w delta) b

/-- **THE SURJECTIVITY FORM** — the corpus's
`ambient_sources_of_exotic` (:175-183) with the identity transport's
surjectivity discharged by `rfl`: every chart class is the read of an
actual source. -/
theorem chart_navigation_surjective (w : CardinalWaveDefect B)
    {T : Type*} [AddCommGroup T] (delta : B →+ T) :
    ∀ b : B, ∃ a : B, (chartNavigation w delta).red a = b :=
  ambient_sources_of_exotic (chartNavigation w delta) (fun b => ⟨b, rfl⟩)

/-- The `Function.Surjective` packaging of the bridge
(the corpus's `ambient_read_surjective_of_exotic`, :186-192). -/
theorem chart_navigation_read_surjective (w : CardinalWaveDefect B)
    {T : Type*} [AddCommGroup T] (delta : B →+ T) :
    Function.Surjective ((chartNavigation w delta).red : B → B) :=
  ambient_read_surjective_of_exotic (chartNavigation w delta)
    (fun b => ⟨b, rfl⟩)

/-- **THE LIVE-OBSTRUCTION BYPASS AT THE DATUM** — the corpus's
`exotic_bypass_of_live_charge` (:241-246): even when the ambient charge
is NONZERO at some class `b₀` (the obstruction real, not hypothetical),
every chart class is still the read of an actual source.  The
obstruction never entered the birth — the sources came from the wave
telescope. -/
theorem chart_navigation_live_bypass (w : CardinalWaveDefect B)
    {T : Type*} [AddCommGroup T] (delta : B →+ T) (b₀ : B)
    (hδ : delta b₀ ≠ 0) :
    ∀ b : B, ∃ a : B, (chartNavigation w delta).red a = b :=
  exotic_bypass_of_live_charge (chartNavigation w delta)
    (fun b => ⟨b, rfl⟩) b₀ hδ

/-! ## §7 The chart-fiber form — the campaign's own carrier shape -/

/-- **THE CHART-FIBER FORM.**  Every submodule `P` of an ambient read
space is a chart fiber in its own right — the exact carrier shape of the
campaign's `ClassicalHodgeFiber V H p` (the abbrev of
`rationalHodgeSubspace (H.hodgeBigrading p)`,
GSTClassicalHodgeFiberedCosmology.lean:44-46).  A wave defect on the
fiber births sources there, bound-free.  The G6-3 sibling instantiates
the wave receipt at the live charts; this row is what fires once it
does. -/
theorem chart_fiber_source_existence {B' : Type*} [AddCommGroup B'] [Module ℚ B']
    (P : Submodule ℚ B') (w : CardinalWaveDefect ↥P) (y : ↥P) :
    ∃ s : ↥P, GSTExoticSpaceConstruction.satelliteRead w.defect s = y :=
  exotic_source_existence w y

/-! ## §8 The producer-gap re-arming (gap (c)) -/

/-- **GAP (c) RE-ARMED — THE NONTRIVIAL SOURCE-COMPLETENESS SHAPE.**
`GSTResidualProducerComposition.producer_residual_gap` (:406-439) names
gap (c): "a NONTRIVIAL nilpotent defect operator on every live chart's
fiber" (`hNilpotent : ∃ E, IsNilpotent E ∧ E ≠ 0`), given which "the
exotic producer's nontrivial source-completeness (a nonzero nilpotent
defect with surjective corrected read) fires at EVERY chart".  Here the
input is RE-ARMED one level deeper: the bare nilpotence premise is
replaced by the chart's WAVE RECEIPT — the owner's
annihilation/recurrence laws with a bounded index.  Where a NONZERO
bounded wave defect lives on an arbitrary chart, the exact conjunct
shape the gap's conclusion consumes (IsNilpotent ∧ nonzero ∧
surjective corrected read) is DELIVERED, nilpotence derived (§2),
surjectivity minted (§1).  The nonvanishing premise (`w.defect ≠ 0`) is
the named open front the G6-4 monogenic/higher-rank separation owns. -/
theorem chart_nontrivial_source_completeness (w : CardinalWaveDefect B)
    (hbound : ∃ N, ∀ x, w.waveIndex x ≤ N) (hne : w.defect ≠ 0) :
    IsNilpotent w.defect ∧ w.defect ≠ 0 ∧
      Function.Surjective
        (GSTExoticSpaceConstruction.satelliteRead w.defect) :=
  ⟨chart_defect_nilpotent w hbound, hne, chart_satellite_surjective w⟩

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law)

* **P1** — `sharpSourceTerm_source` / `chart_source_term_source`: the
  `simpa only [sharpSourceTerm, LinearMap.sub_apply, LinearMap.id_apply]
  using ht` unfolds the def by equation lemma (the corpus's own
  `simp [satelliteRead, …]` idiom, GSTExoticSpaceConstruction.lean:33-34).
  Fallback: pre-unfold with `show (∑ j ∈ Finset.range _, (w.defect ^ j) y) -
  w.defect (∑ j ∈ Finset.range _, (w.defect ^ j) y) = y` before `exact ht`
  (the sum spelling is defeq: `LinearMap.sub` is pointwise).
* **P2** — `sharpSourceTerm_satellite` / `chart_source_term_satellite`:
  the proof term is the `(LinearMap.id - w.defect)`-spelled twin accepted
  by defeq of `satelliteRead` (a plain def).  Fallback:
  `by simpa only [GSTExoticSpaceConstruction.satelliteRead] using …`.
* **P3** — `satelliteAddRead`'s `map_zero' := map_zero _` /
  `map_add' x y := map_add _ x y`: term-mode field discharge (the
  `toFun`-body beta-reduces).  Fallback: the corpus's tactic idiom
  (`by funext …; simp`, GSTModerateLatticeGate.lean:68-76).
* **P4** — `chartNavigation`'s `hzeroE := fun b => rfl` (the zero
  homomorphism's application is definitionally `0`): fallback
  `fun b => by rw [AddMonoidHom.zero_apply]`
  (GSTCarryLawFiniteWorld.lean:48 idiom), then `fun b => by simp`.
  `hπ := fun a => rfl` (`AddMonoidHom.id` application): fallback
  `fun a => by rw [AddMonoidHom.id_apply]` (pinned,
  research/pin/mathlib-51e6992/MvPolynomial_Homogeneous_pin.lean:339),
  then `fun a => by simp`.
* **P5** — the three bridge theorems' identity-transport witnesses
  `fun b => ⟨b, rfl⟩`: if the defeq through `chartNavigation`'s
  projections is not closed by `rfl` at the pin, replace with
  `fun b => ⟨b, by simp⟩` (AddMonoidHom.id_apply is simp, P4's pin).
* **P5b** — `chart_navigation_live_bypass`'s `hδ` premise: the law's
  expected type `((chartNavigation w delta).delta) b₀ ≠ 0` is
  definitionally `delta b₀ ≠ 0` (the `.delta` projection of the built
  datum is the parameter).  If the pin's elaborator wants it spelled,
  pass `((chartNavigation w delta).delta) b₀ ≠ 0` as the stated
  premise instead — statement-frozen either way, same proof term.
* **P6** — `chart_residual_rank_eventually_native`'s termination
  discharge `rw [defect_iterates_vanish_of_le w N y (hN y)]`:
  `defect_iterates_vanish_of_le`'s statement (GSTCardinalDefectTermination.
  lean:72-74) is taken verbatim; if the rewrite's motive is folded at the
  pin, use `show (w.defect ^ (N + 1)) y ∈ W` first, or the
  `by simp only [defect_iterates_vanish_of_le w N y (hN y)];
  exact Submodule.zero_mem W` form (the wave law as the only rewrite).
-/

/-! ## Receipts -/

#check @GSTExoticSourceExistence.sharpSourceTerm
#check @GSTExoticSourceExistence.sharpSourceTerm_source
#check @GSTExoticSourceExistence.sharpSourceTerm_satellite
#check @GSTExoticSourceExistence.exotic_source_existence
#check @GSTExoticSourceExistence.chart_satellite_surjective
#check @GSTExoticSourceExistence.chart_return_surjective
#check @GSTExoticSourceExistence.chart_defect_nilpotent
#check @GSTExoticSourceExistence.chart_source_term
#check @GSTExoticSourceExistence.chart_source_term_source
#check @GSTExoticSourceExistence.chart_source_term_satellite
#check @GSTExoticSourceExistence.chart_satellite_sources_of_nilpotent
#check @GSTExoticSourceExistence.chart_satellite_charge_vanishes
#check @GSTExoticSourceExistence.chart_carry_wall
#check @GSTExoticSourceExistence.chart_carry_iff_charge_zero
#check @GSTExoticSourceExistence.chart_residual_rank_le_interface
#check @GSTExoticSourceExistence.chart_residual_rank_eventually_native
#check @GSTExoticSourceExistence.chart_source_birth
#check @GSTExoticSourceExistence.chart_native_cycle_birth
#check @GSTExoticSourceExistence.satelliteAddRead
#check @GSTExoticSourceExistence.satelliteAddRead_apply
#check @GSTExoticSourceExistence.satelliteAddRead_source
#check @GSTExoticSourceExistence.chartNavigation
#check @GSTExoticSourceExistence.chart_navigation_sources
#check @GSTExoticSourceExistence.chart_navigation_surjective
#check @GSTExoticSourceExistence.chart_navigation_read_surjective
#check @GSTExoticSourceExistence.chart_navigation_live_bypass
#check @GSTExoticSourceExistence.chart_fiber_source_existence
#check @GSTExoticSourceExistence.chart_nontrivial_source_completeness

-- the consumed anchors (integration ties, pin-verified by file:line in the NOTES)
#check GSTCardinalDefectTermination.CardinalWaveDefect
#check GSTCardinalDefectTermination.defect_iterates_vanish_of_le
#check GSTCardinalDefectTermination.defect_iterates_terminate
#check GSTCardinalDefectTermination.defect_nilpotent_of_bounded_index
#check GSTExoticSpaceConstruction.satelliteRead
#check GSTExoticSpaceConstruction.satellite_sources
#check GSTExoticSpaceConstruction.satellite_charge_vanishes
#check GSTOwnerExoticGluing.finite_jet_telescoping
#check GSTOwnerExoticGluing.surjective_return_of_nilpotent
#check GSTOwnerExoticGluing.residual_rank_le_interface
#check GSTOwnerExoticGluing.residual_rank_le_eventually_native_interface
#check GSTOwnerExoticGluing.source_birth_of_interface_collision
#check GSTOwnerExoticGluing.native_cycle_of_packet_interface_collision
#check GSTOwnerDefectAmplification.targetWave
#check GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing
#check GSTCarryLawFiniteWorld.nilpotent_carry_iff_charge_zero
#check GSTExoticNavigationSource.ExoticNavigation
#check GSTExoticNavigationSource.exotic_navigation_law
#check GSTExoticNavigationSource.ambient_sources_of_exotic
#check GSTExoticNavigationSource.ambient_read_surjective_of_exotic
#check GSTExoticNavigationSource.exotic_bypass_of_live_charge

#print axioms GSTExoticSourceExistence.sharpSourceTerm
#print axioms GSTExoticSourceExistence.sharpSourceTerm_source
#print axioms GSTExoticSourceExistence.sharpSourceTerm_satellite
#print axioms GSTExoticSourceExistence.exotic_source_existence
#print axioms GSTExoticSourceExistence.chart_satellite_surjective
#print axioms GSTExoticSourceExistence.chart_return_surjective
#print axioms GSTExoticSourceExistence.chart_defect_nilpotent
#print axioms GSTExoticSourceExistence.chart_source_term
#print axioms GSTExoticSourceExistence.chart_source_term_source
#print axioms GSTExoticSourceExistence.chart_source_term_satellite
#print axioms GSTExoticSourceExistence.chart_satellite_sources_of_nilpotent
#print axioms GSTExoticSourceExistence.chart_satellite_charge_vanishes
#print axioms GSTExoticSourceExistence.chart_carry_wall
#print axioms GSTExoticSourceExistence.chart_carry_iff_charge_zero
#print axioms GSTExoticSourceExistence.chart_residual_rank_le_interface
#print axioms GSTExoticSourceExistence.chart_residual_rank_eventually_native
#print axioms GSTExoticSourceExistence.chart_source_birth
#print axioms GSTExoticSourceExistence.chart_native_cycle_birth
#print axioms GSTExoticSourceExistence.satelliteAddRead
#print axioms GSTExoticSourceExistence.satelliteAddRead_apply
#print axioms GSTExoticSourceExistence.satelliteAddRead_source
#print axioms GSTExoticSourceExistence.chartNavigation
#print axioms GSTExoticSourceExistence.chart_navigation_sources
#print axioms GSTExoticSourceExistence.chart_navigation_surjective
#print axioms GSTExoticSourceExistence.chart_navigation_read_surjective
#print axioms GSTExoticSourceExistence.chart_navigation_live_bypass
#print axioms GSTExoticSourceExistence.chart_fiber_source_existence
#print axioms GSTExoticSourceExistence.chart_nontrivial_source_completeness

end GSTExoticSourceExistence
end -- noncomputable section
