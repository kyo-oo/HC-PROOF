import Mathlib
import GSTProjectiveOverC
import GSTGeometricRealizationStage2F
import GSTGeometricRealizationStage2G
import GSTProjectiveHodgeBigrading
import GSTG0BArbitraryWorld
import GSTG0BLineGate
import GSTG0BProjective

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# R9-V08 — THE HB-CONJ CONSUMER MODULE: THE ℂ-SESQUILINEAR READ AT ARBITRARY V

**Task V08 of the wave-29 V-front** (TODO-MASTER V: "V08: the HB-CONJ consumer
module (the ℂ-sesquilinear read at arbitrary V)").  The W3-A named-open
ledger's HB-CONJ row (`GSTG0BArbitraryWorld.lean:68`) — "the canonical
conjugation `HodgeConjugation VQ` at every rational carrier", route
`map := TensorProduct.map (conjQ : ℂ →ₗ[ℚ] ℂ) LinearMap.id` — is EXECUTED here
as the consumer module: the A-indexed family term, the ℂ-sesquilinear law
battery at every `(V, A, p)`, the rigidity rows, and the wiring into the gate
record that the arbitrary-V swarm consumes.

## The three findings

1. **HB-CONJ WAS A TERM WAITING FOR ITS FAMILY.**  The corpus's live-carrier
   conjugation `lineTensorConjugation VQ` (`GSTG0BLineGate.lean:379-403`,
   kernel-green, run-323-clean — the module is NOT in the 19-casualty dossier)
   exists at EVERY rational carrier with ZERO dead `Complex.conj` tokens: the
   f10a30f verdict killed the Mathlib spelling (Unknown constant, the 55-error
   cascade), so the conjugation is the structure literal `lineConjC z := ⟨z.1, -z.2⟩`
   (`:240`) with its four arithmetic laws derived from `Complex.ext_iff`
   components (`:246-276`, receipts `:1033-1036`).  The HB-CONJ row closes as a
   TERM: `hodgeConjFamily V A p := lineTensorConjugation (RationalSingularCohomology A (2 * p))`
   — the family at every world, every analytification, every weight, in the
   exact binder shape the record adapter consumes.

2. **THE ℂ-SESQUILINEAR READ AT ARBITRARY V.**  The family's law battery, spelled
   at the cohomology carriers: additivity, the conjugate-scalar law
   (`map (c • x) = c̄ • map x`, the sesquilinearity), the rational-axis
   homogeneity (`map (r • x) = r • map x`, `r : ℚ`), the rational-point
   fixedness, the involution (`map (map z) = z`), and the pure-tensor
   computation `c ⊗ v ↦ c̄ ⊗ v`.  The interface's conjugation factor
   `Complex.mk c.re (-c.im)` is bridged to `lineConjC c` by DEFEQ at default
   transparency (alpha-equality: the anonymous projections ARE the named ones)
   — the P-SEAM twin of the line gate's own `show`-bridge
   (`GSTG0BLineGate.lean:389-393`, the C03-SEAM ledger row).

3. **THE CONSUMER WIRING.**  The family feeds the W3-A→W3-F adapter
   `arbitraryFiltrationOfConjugations` (`GSTG0BProjective.lean:460-464`):
   `ArbitraryHodgeFiltrationData` — the per-chart gate family — is MANUFACTURED
   from HB-CONJ alone at every world (HB-FIL's SHAPE is a theorem of the
   conjugation, `pureFiltrationGate`); the B-field through W3-A's gate machinery
   is then the pure family (`g0B_field_of_pureGates`, the manufacture verdict),
   an honest theorem of the conjugation interface alone.  And EVERY gate
   family's κ-slot, conjugate-span, components, `(p,p)`-component and rational
   fiber READ through the canonical family (the transport lemma
   `conjugateSpan_congr` + the rigidity `HodgeConjugation_map_unique`): the
   swarm's consumers (V15 pure-step, V18 FL rows, the A-arms) inherit THE
   conjugation, never a rogue — the interface is rigid at every chart, so the
   manufactured family IS the canonical one at every `(V, A, p)`.  The
   cross-carrier transport row (`lineTensorConjugation_natural`) is the G0-C
   consumer's receipt: any ℚ-linear map's complexification (the certified
   `TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) πW` idiom,
   `GSTPositiveDimensionalLiveCoreKit.lean:441-457`) intertwines the tensor
   conjugations of its source and target.

## The named-open ledger (this drop's residue, each with its boundary)

| Row | Statement | Grade | Route |
|---|---|---|---|
| HB-CONJ — the canonical conjugation at every rational carrier | CLOSED AS A TERM (`hodgeConjFamily`); CANONICALITY IS THE RIGIDITY THEOREM (`HodgeConjugation_map_unique`, consumed here at every chart) | green (term) + green (rigidity) | The corpus battery (structure-literal conj, f10a30f-proof) + the `TensorProduct.map conjQ id` idiom — the W3-A ledger's own route, executed.  The Mathlib-side `Complex.conj_add`/`conj_mul` route (V07's pin-verify) is an ALTERNATE this module consumes ZERO of. |
| HB-FIL — the TRUE Hodge filtration at every `(V, A, p)` | the `F` and law fields of the manufactured gates stay the pure steps (`hodgeConjFiltrationData_gate_F`); the identification with the TRUE filtration stays the named classical residue | classical-named (inherited) | W3-A's HB-FIL row verbatim (`GSTG0BArbitraryWorld.lean:69`): GAGA + the de Rham comparison + `E₁`-degeneration; the pure shape at ℙⁿ IS the honest one by purity.  This module manufactures the SHAPE and never claims the content. |

## Mathlib pin survey (research/pin/mathlib-51e6992)

The pin cache (49 files, algebraic geometry / commutative algebra / projective
spectrum) carries ZERO `Complex/*` content: `grep -il conj` over the pin tree
returns NOTHING — the W3-A ledger's own verdict.  Every conjugation law in
this module rides the corpus's own battery — `lineConjC_add`/`lineConjC_mul`/
`lineConjC_one`/`lineConjC_conj` (`GSTG0BLineGate.lean:246-276`), each derived
from `Complex.ext_iff` components, each carried in the kernel-green receipts
battery (`:1033-1036`).  The tensor-induction lemma names
(`TensorProduct.map_tmul`, `TensorProduct.induction_on`,
`TensorProduct.smul_tmul'`) and the lattice names (`Submodule.span_le`,
`Submodule.subset_span`, `le_antisymm`) are pinned by the kernel-green corpus
modules that use them (NOTES.md carries the full table); `smul_eq_mul` and
`mul_one` are mirrored in the pin tree itself
(`RingTheory_Ideal_Basic.lean:172`, `MvPolynomial_Homogeneous.lean:67`).

## Scope fences

NO gate is claimed discharged beyond the manufactured pure shapes; no
surjectivity or algebraicity statement occurs anywhere; the TRUE filtration
stays the named residue HB-FIL; the family is A conjugation term whose
CANONICALITY is the rigidity theorem — never an assumption, never smuggled.
The rigidity consumption is honest: `HodgeConjugation_map_unique` says any two
interface terms of one carrier COINCIDE, so the family term and any other
conjugation field are the SAME map at every chart.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTProjectiveHodgeBigrading
open GSTG0BArbitraryWorld
open GSTG0BLineGate
open GSTG0BProjective

namespace GSTHodgeConjArbitraryV

/-! ## §1 The conjugation family at arbitrary V (HB-CONJ as a term) -/

/-- **THE HB-CONJ FAMILY AT ARBITRARY V.**  The W3-A ledger's named residue as a
TERM: the canonical conjugation at every world, every analytification, every
weight — the live-carrier tensor conjugation (`lineTensorConjugation`,
`GSTG0BLineGate.lean:379-403`) at the degree-`2p` rational singular cohomology
carrier.  The binder shape is the record adapter's own
(`arbitraryFiltrationOfConjugations`, `GSTG0BProjective.lean:460-462`), so the
family feeds the gate record directly. -/
noncomputable def hodgeConjFamily (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    HodgeConjugation (RationalSingularCohomology A (2 * p)) :=
  lineTensorConjugation (RationalSingularCohomology A (2 * p))

/-! ## §2 The ℂ-sesquilinear read at arbitrary V (the law battery) -/

/-- **THE PURE-TENSOR READ.**  The computation the interface's rigidity theorem
performs, spelled at every chart: the family's map sends `c ⊗ v` to `c̄ ⊗ v`
(the line gate's own receipt, `GSTG0BLineGate.lean:407-413`, at the cohomology
carrier). -/
theorem hodgeConjFamily_map_tmul (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) (c : ℂ)
    (v : RationalSingularCohomology A (2 * p)) :
    (hodgeConjFamily V A p).map (c ⊗ₜ[ℚ] v) = lineConjC c ⊗ₜ[ℚ] v :=
  lineTensorConjugation_map_tmul c v

/-- **ADDITIVITY** — the first sesquilinearity law, at every chart. -/
theorem hodgeConjFamily_add (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (x y : Complexification (RationalSingularCohomology A (2 * p))) :
    (hodgeConjFamily V A p).map (x + y) =
      (hodgeConjFamily V A p).map x + (hodgeConjFamily V A p).map y :=
  map_add _ _ _

/-- **THE CONJUGATE-SCALAR LAW** — the sesquilinear core: complex scalar
multiplication pushes through as CONJUGATED scalar multiplication, at every
chart, every weight.  The interface's factor `Complex.mk c.re (-c.im)` is
`lineConjC c` by defeq (the P-SEAM twin, alpha-equality of the projections). -/
theorem hodgeConjFamily_smul_c (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) (c : ℂ)
    (x : Complexification (RationalSingularCohomology A (2 * p))) :
    (hodgeConjFamily V A p).map (c • x) =
      lineConjC c • (hodgeConjFamily V A p).map x :=
  (hodgeConjFamily V A p).push_smul c x

/-- **THE RATIONAL-AXIS LAW** — homogeneity over the rationals: the read where
the sesquilinearity degenerates to plain linearity (every rational scalar
commutes with the conjugation), at every chart. -/
theorem hodgeConjFamily_smul_rat (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) (r : ℚ)
    (x : Complexification (RationalSingularCohomology A (2 * p))) :
    (hodgeConjFamily V A p).map (r • x) =
      r • (hodgeConjFamily V A p).map x :=
  map_smul _ r x

/-- **RATIONAL POINTS ARE FIXED** — the second interface law, spelled at the
cohomology classes: every rational class embeds as a conjugation-fixed pure
tensor, at every chart, every weight. -/
theorem hodgeConjFamily_rational_fixed (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (v : RationalSingularCohomology A (2 * p)) :
    (hodgeConjFamily V A p).map
        (complexificationMapQ (RationalSingularCohomology A (2 * p)) v) =
      complexificationMapQ (RationalSingularCohomology A (2 * p)) v :=
  (hodgeConjFamily V A p).rational_fixed v

/-- **THE INVOLUTION** — the double application is the identity, at every
chart (the line gate's `lineTensorConjugation_conj_conj`,
`GSTG0BLineGate.lean:419-428`, at the cohomology carrier).  This is the read
the `conjugateSpan`-top law consumes. -/
theorem hodgeConjFamily_conj_conj (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (z : Complexification (RationalSingularCohomology A (2 * p))) :
    (hodgeConjFamily V A p).map ((hodgeConjFamily V A p).map z) = z :=
  lineTensorConjugation_conj_conj z

/-- **THE CONJUGATE OF EVERYTHING IS EVERYTHING** — the family's span-read of
`⊤` (the κ-arbitrary law of the projective gate module,
`GSTG0BProjective.lean:248-274`, at every chart). -/
theorem hodgeConjFamily_conjugateSpan_top (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    conjugateSpan (hodgeConjFamily V A p)
      (⊤ : Submodule ℂ (Complexification (RationalSingularCohomology A (2 * p)))) = ⊤ :=
  conjugateSpan_top _

/-- **THE CONJUGATE OF NOTHING IS NOTHING** — the family's span-read of `⊥`
(the κ-arbitrary law, `GSTG0BProjective.lean:229-241`, at every chart). -/
theorem hodgeConjFamily_conjugateSpan_bot (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    conjugateSpan (hodgeConjFamily V A p)
      (⊥ : Submodule ℂ (Complexification (RationalSingularCohomology A (2 * p)))) = ⊥ :=
  conjugateSpan_bot _

/-! ## §3 The rigidity rows (no rogue conjugation, at arbitrary V) -/

/-- **THE FAMILY IS THE CANONICAL CONJUGATION.**  ANY conjugation interface
term at the same chart has the SAME underlying map — the interface's own
rigidity (`HodgeConjugation_map_unique`, `GSTG0BArbitraryWorld.lean:329-341`;
its statement names no conjugation, so it survives any interface repair) read
at every world, every analytification, every weight.  The family term is
therefore not ONE conjugation among many: at every chart it IS the only one. -/
theorem hodgeConjFamily_canonical (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (κ : HodgeConjugation (RationalSingularCohomology A (2 * p))) :
    κ.map = (hodgeConjFamily V A p).map :=
  HodgeConjugation_map_unique κ _

/-- **NO ROGUE FAMILY.**  Any A-indexed conjugation family — the shape the
record adapter consumes — COINCIDES with this one, pointwise in `(V, A, p)`. -/
theorem hodgeConjFamily_family_unique
    (κF : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ),
      HodgeConjugation (RationalSingularCohomology A (2 * p)))
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ) :
    (κF V A p).map = (hodgeConjFamily V A p).map :=
  HodgeConjugation_map_unique _ _

/-! ## §4 The conjugate-span transport (the transfer lemma) -/

/-- **THE MAP-EQUALITY TRANSPORT.**  Equal conjugation maps have equal
conjugate-spans at every submodule — the lattice shadow of the rigidity: any
two interface terms of one carrier read the SAME conjugate of every step.
(The `Submodule.span_le`/`rintro ⟨x, rfl⟩` skeleton is the interface's own
`conjugateSpan_mono` proof, `GSTG0BArbitraryWorld.lean:352-357`, run in both
directions.) -/
theorem conjugateSpan_congr {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {κ₁ κ₂ : HodgeConjugation VQ} (h : κ₁.map = κ₂.map)
    (S : Submodule ℂ (Complexification VQ)) :
    conjugateSpan κ₁ S = conjugateSpan κ₂ S := by
  have key : ∀ (κ κ' : HodgeConjugation VQ), κ.map = κ'.map →
      conjugateSpan κ S ≤ conjugateSpan κ' S := by
    intro κ κ' hk
    apply Submodule.span_le.2
    rintro y ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, by rw [hk]⟩
  exact le_antisymm (key κ₁ κ₂ h) (key κ₂ κ₁ h.symm)

/-- **THE TRANSPORT AT EVERY CHART** — any conjugation interface term at the
`(V, A, p)` carrier and the family read the SAME conjugate of every submodule:
the rigidity row, delivered to the lattice. -/
theorem hodgeConjFamily_conjugateSpan_congr (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    (κ : HodgeConjugation (RationalSingularCohomology A (2 * p)))
    (S : Submodule ℂ (Complexification (RationalSingularCohomology A (2 * p)))) :
    conjugateSpan κ S = conjugateSpan (hodgeConjFamily V A p) S :=
  conjugateSpan_congr (HodgeConjugation_map_unique κ (hodgeConjFamily V A p)) S

/-! ## §5 The consumer wiring (HB-FIL's shape manufactured from HB-CONJ) -/

/-- **THE ARBITRARY-V FILTRATION DATA, MANUFACTURED FROM THE CONJUGATION.**
The record adapter (`arbitraryFiltrationOfConjugations`,
`GSTG0BProjective.lean:460-464`) fed the family: the per-chart gate family at
every world, every analytification, every weight — W3-A's
`ArbitraryHodgeFiltrationData` (`GSTG0BArbitraryWorld.lean:561-564`) — with
the pure steps at every chart.  HB-FIL's SHAPE is a theorem of HB-CONJ here;
the TRUE filtration content stays the named classical residue. -/
noncomputable def hodgeConjFiltrationData : ArbitraryHodgeFiltrationData :=
  arbitraryFiltrationOfConjugations hodgeConjFamily

/-- **GATE RECEIPT (κ)** — the manufactured gate's conjugation slot at every
chart is EXACTLY the family value, definitionally. -/
theorem hodgeConjFiltrationData_gate_κ (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    (hodgeConjFiltrationData.gate V A p).κ = hodgeConjFamily V A p :=
  rfl

/-- **GATE RECEIPT (F)** — the manufactured gate's filtration is the pure step
filtration (`pureFiltrationSteps`, `GSTG0BProjective.lean:281-283`), at every
chart, definitionally. -/
theorem hodgeConjFiltrationData_gate_F (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    (hodgeConjFiltrationData.gate V A p).F =
      pureFiltrationSteps (RationalSingularCohomology A (2 * p)) p :=
  rfl

/-- **THE MANUFACTURE VERDICT** — the B-field through W3-A's gate machinery at
the manufactured data is the PURE FAMILY at every world
(`g0B_field_of_pureGates`, `GSTG0BProjective.lean:473-479`): the gate route is
a THEOREM of the conjugation interface alone, and its value is the degenerate
reading at every world carrying a non-algebraic even class (W3-A §1's
verdict), the honest reading at the projective worlds. -/
theorem hodgeConjFiltrationData_field (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    g0B_field_of_filtration hodgeConjFiltrationData V A p =
      purePPBigrading (RationalSingularCohomology A (2 * p)) p :=
  g0B_field_of_pureGates hodgeConjFamily V A p

/-! ## §6 The canonical read of any gate family (the swarm's consumer rows) -/

/-- **ANY GATE FAMILY'S CONJUGATION IS THE FAMILY.**  For EVERY
`ArbitraryHodgeFiltrationData` — not just the manufactured one — the gate's
κ-slot at every chart has the family's underlying map: the record's κ-field
can never be a rogue, at any world, under any analytification. -/
theorem arbitraryGate_κ_canonical (D : ArbitraryHodgeFiltrationData)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ) :
    (D.gate V A p).κ.map = (hodgeConjFamily V A p).map :=
  HodgeConjugation_map_unique _ _

/-- **ANY GATE FAMILY'S CONJUGATE-SPAN READS THROUGH THE FAMILY** — the
transport row at every chart, every submodule. -/
theorem arbitraryGate_conjugateSpan_canonical (D : ArbitraryHodgeFiltrationData)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ)
    (S : Submodule ℂ (Complexification (RationalSingularCohomology A (2 * p)))) :
    conjugateSpan (D.gate V A p).κ S = conjugateSpan (hodgeConjFamily V A p) S :=
  conjugateSpan_congr (HodgeConjugation_map_unique _ _) S

/-- **ANY GATE FAMILY'S COMPONENTS READ THROUGH THE FAMILY.**  The engine's
component family `F^a ⊓ κ̄(F^{n-a})` at every chart is the same filtration
intersected with the CANONICAL conjugate — the `change`-unfold is the
ppComponent receipt's own idiom (`GSTG0BArbitraryWorld.lean:540`). -/
theorem arbitraryGateComponents_canonical (D : ArbitraryHodgeFiltrationData)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ)
    (a : Fin (2 * p + 1)) :
    gateComponents (D.gate V A p) a =
      (D.gate V A p).F a.val ⊓
        conjugateSpan (hodgeConjFamily V A p) ((D.gate V A p).F (2 * p - a.val)) := by
  change (D.gate V A p).F a.val ⊓
      conjugateSpan (D.gate V A p).κ ((D.gate V A p).F (2 * p - a.val)) = _
  rw [conjugateSpan_congr (HodgeConjugation_map_unique (D.gate V A p).κ (hodgeConjFamily V A p))]

/-- **ANY GATE FAMILY'S `(p,p)`-COMPONENT READS THROUGH THE FAMILY** — the
diagonal slot `F^p ⊓ κ̄(F^p)` at every chart, in the canonical conjugate
spelling: the true `H^{p,p}` read the V15/V18 rows and the A-arms consume. -/
theorem arbitraryGate_ppComponent_canonical (D : ArbitraryHodgeFiltrationData)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ) :
    (hodgeBigradingOfGate (D.gate V A p)).ppComponent =
      (D.gate V A p).F p ⊓
        conjugateSpan (hodgeConjFamily V A p) ((D.gate V A p).F p) := by
  rw [hodgeBigradingOfGate_ppComponent,
    conjugateSpan_congr (HodgeConjugation_map_unique (D.gate V A p).κ (hodgeConjFamily V A p))]

/-- **ANY GATE FAMILY'S RATIONAL HODGE FIBER READS THROUGH THE FAMILY** — the
fiber receipt (`rationalHodgeSubspace_ofGate`,
`GSTG0BArbitraryWorld.lean:547-553`) with the canonical conjugate spelling at
every chart: the true rational `(p,p)` classes, the object the record's
honesty ledger speaks about. -/
theorem arbitraryGate_fiber_canonical (D : ArbitraryHodgeFiltrationData)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ) :
    rationalHodgeSubspace (hodgeBigradingOfGate (D.gate V A p)) =
      (((D.gate V A p).F p ⊓
          conjugateSpan (hodgeConjFamily V A p) ((D.gate V A p).F p)).restrictScalars ℚ).comap
        (complexificationMapQ (RationalSingularCohomology A (2 * p))) := by
  rw [rationalHodgeSubspace_ofGate,
    conjugateSpan_congr (HodgeConjugation_map_unique (D.gate V A p).κ (hodgeConjFamily V A p))]

/-! ## §7 The cross-carrier transport (the naturality row) -/

/-- **THE TENSOR CONJUGATION IS NATURAL.**  Any ℚ-linear map's complexification
— the certified `TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f` idiom
(`GSTPositiveDimensionalLiveCoreKit.lean:441-457`) — INTERTWINES the tensor
conjugations of its source and target: the G0-C consumer's receipt (cycle-class
maps complexify to conjugation-equivariant maps), at every pair of rational
carriers.  Tensor induction on the source; the tmul arm is the battery's
pure-tensor receipt on both sides, the `LinearMap.id` dust melted by the kit's
own `simp only [LinearMap.id_apply]` (`:456`). -/
theorem lineTensorConjugation_natural {VQ WQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup WQ] [Module ℚ WQ] (f : VQ →ₗ[ℚ] WQ)
    (z : Complexification VQ) :
    (lineTensorConjugation WQ).map
        ((TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f) z) =
      (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) f)
        ((lineTensorConjugation VQ).map z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul c v =>
      rw [lineTensorConjugation_map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, lineTensorConjugation_map_tmul]
      simp only [LinearMap.id_apply]
  | add x y ihx ihy =>
      rw [map_add, map_add, map_add, map_add, ihx, ihy]

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check hodgeConjFamily
#check hodgeConjFamily_map_tmul
#check hodgeConjFamily_add
#check hodgeConjFamily_smul_c
#check hodgeConjFamily_smul_rat
#check hodgeConjFamily_rational_fixed
#check hodgeConjFamily_conj_conj
#check hodgeConjFamily_conjugateSpan_top
#check hodgeConjFamily_conjugateSpan_bot
#check hodgeConjFamily_canonical
#check hodgeConjFamily_family_unique
#check conjugateSpan_congr
#check hodgeConjFamily_conjugateSpan_congr
#check hodgeConjFiltrationData
#check hodgeConjFiltrationData_gate_κ
#check hodgeConjFiltrationData_gate_F
#check hodgeConjFiltrationData_field
#check arbitraryGate_κ_canonical
#check arbitraryGate_conjugateSpan_canonical
#check arbitraryGateComponents_canonical
#check arbitraryGate_ppComponent_canonical
#check arbitraryGate_fiber_canonical
#check lineTensorConjugation_natural

#print axioms hodgeConjFamily
#print axioms hodgeConjFamily_map_tmul
#print axioms hodgeConjFamily_add
#print axioms hodgeConjFamily_smul_c
#print axioms hodgeConjFamily_smul_rat
#print axioms hodgeConjFamily_rational_fixed
#print axioms hodgeConjFamily_conj_conj
#print axioms hodgeConjFamily_conjugateSpan_top
#print axioms hodgeConjFamily_conjugateSpan_bot
#print axioms hodgeConjFamily_canonical
#print axioms hodgeConjFamily_family_unique
#print axioms conjugateSpan_congr
#print axioms hodgeConjFamily_conjugateSpan_congr
#print axioms hodgeConjFiltrationData
#print axioms hodgeConjFiltrationData_gate_κ
#print axioms hodgeConjFiltrationData_gate_F
#print axioms hodgeConjFiltrationData_field
#print axioms arbitraryGate_κ_canonical
#print axioms arbitraryGate_conjugateSpan_canonical
#print axioms arbitraryGateComponents_canonical
#print axioms arbitraryGate_ppComponent_canonical
#print axioms arbitraryGate_fiber_canonical
#print axioms lineTensorConjugation_natural

end GSTHodgeConjArbitraryV

end -- noncomputable section
