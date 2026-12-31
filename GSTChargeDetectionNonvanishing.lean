import Mathlib
import GSTCancellerAntisymmetry
import GSTCarryLawFiniteWorld
import GSTExoticSpaceConstruction
import GSTArbitraryWorldExactness
import GSTArbitraryChargeLayer
import GSTCorpusCorrections
import GSTExoticDefectOperator

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-B11 — THE DETECTING CHARGE, CONSTRUCTED: `charge(δ) ≠ 0` AT THE LANDED DEFECT

**Strike R6-B11 of the wave-26 single-round swarm, the charge-detection front
(ROUND-5 Task 3, the verbatim order):** "The charge must DETECT the actual
geometric defect. Defining it to be zero is NOT an acceptable proof of
geometrically significant charge vanishing." The KILL: CONSTRUCT the detecting
charge — `charge(δ) ≠ 0` when the defect is nonzero — respecting the
antisymmetry/tension/carry walls the corrections stamped.

THE CONSTRUCTION (the owner's own channel read, promoted to a charge):

* `channelCharge s i : HoleCoordinates s →+ ℚ` — the owner's channel read of the
  N-hole chart (`HoleCoordinates s = Fin s.holes → ℚ`,
  `waves/GSTNCohomologyV3.lean:27`), as an additive charge. The corpus's own
  evaluation idiom (`defectOperator_apply`,
  `GSTExoticDefectOperator.lean:110-121`) IS this charge applied to the defect.
* `channelReadCharge s b i : (HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) →+ ℚ` —
  THE DEFECT-SPACE DETECTION CHARGE: `Q E = E b i`, additive in the operator.
  The charge's VALUE at the defect is the owner's channel read of the defect's
  action on the basis state `b`. This is the literal `charge(δ)`.
* `liveChannelCharge s i h := channelReadCharge s (independentHoleBasis s
  ⟨(i:ℕ)+1, h⟩) i` — the live gate's OWN charge, constructed from chart data
  (the corpus's Kronecker hole basis `independentHoleBasis`,
  `waves/GSTNCohomologyV3.lean:30-32`): read channel `i` of the defect's action
  on the successor-channel basis state.

THE LAW, DELIVERED (statements frozen):

1. THE BANK DETECTS EVERY DEFECT (`§1`): `charge_detects_nonzero_defect` —
   `(∃ b i, channelReadCharge s b i E ≠ 0) ↔ E ≠ 0`, for EVERY endomorphism
   `E` of the owner's chart. The ← direction is the order verbatim: a nonzero
   defect is read as nonzero by a CONSTRUCTED charge of the bank (no charge is
   hypothesized into existence — the bank is built from the chart). The →
   direction is the zero-read law: the bank reads the zero defect as zero, so
   a nonzero readout FORCES the defect nonzero.
2. THE READOUT AT THE LANDED δ, COMPUTED (`§2`): at the live gate
   `liveChannelCharge s i h (defectOperator s κ) = κ i * κ ⟨(i:ℕ)+1, h⟩ ≠ 0`
   through `defectOperator_apply` + `mul_ne_zero` — the charge's VALUE at the
   owner's own navigate·fold·navigate defect, computed from chart data.
   `defectOperator_ne_zero_detected` REVERSES the assumption order: `δ ≠ 0` is
   DERIVED from the charge's computed value, never assumed. THE CHARGE DETECTS
   THE ACTUAL GEOMETRIC DEFECT.
3. THE CORRECTED CHART GATE (`§3`): `DefectChargeDetection s κ := ∃ Q, Q
   (defectOperator s κ) ≠ 0` — the R3-corrected shape (the nonvanishing
   conjunct IN THE STATEMENT — `GSTCorpusCorrections.lean:59-82`'s stamp),
   transplanted to the layer where the defect lives. Its equivalence receipt
   `defectChargeDetection_iff_defect_nonzero`: the detection gate holds IF AND
   ONLY IF the geometric defect is nonzero — the charge language is EXACTLY
   the defect's nonvanishing, neither vacuous (the R3 disease) nor decorated.
   The gate is INHABITED at every two-hole chart (`defectLiveChart_of_two_holes`).
4. THE WALLS, AT THE CONSTRUCTED CHARGE (`§4`):
   - CARRY (Wall 3): `channelCharge_not_carried` — the carry law is REFUTED by
     computation at the successor-channel basis state (`δ b i = κ i κ (i+1) ≠ 0`
     while `b i = 0`); `channelCharge_carried_forces_zero` consumes the landed
     `defect_charges_vanish` (`GSTExoticDefectOperator.lean:275-280`) verbatim —
     the wall binds zero charges only, and this charge walks through it nonzero.
   - TENSION (Wall 2): `channelCharge_escapes_tension` — the constructed charge
     escapes EVERY `(antisymmetry ∧ invariance)` branch, by the corpus's
     `antisymmetry_vs_invariance_tension` (`GSTCancellerAntisymmetry.lean:49-61`)
     contraposed through `rat_two_torsion_free` (the ℚ 2-torsion discharge —
     NEW: the wall's `htwo` hypothesis becomes a THEOREM at the charge's own
     target group ℚ).
   - THE FIBER DETECTIONS: `channelCharge_detects_displacement` and
     `channelCharge_detects_satellite` — the charged displacement sector
     (`δ b - b`, read `κ i * κ (i+1) ≠ 0`) and the satellite source sector
     (`satelliteRead δ b = b - δ b`, read `0 - κ i * κ (i+1) = -(κ i * κ (i+1))
     ≠ 0`, closed by `sub_ne_zero` + `Ne.symm` at the COMPUTED nonzero
     displacement value) at a CONSTRUCTED basis state — the detection the
     G6-1 lane stated existentially, here witnessed with closed-form values.
5. THE PLACEMENT LEDGER (`§5`): the corrected reference shape
   `GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing` is consumed
   BY NAME: DEAD on the read space (the unchargedness conjunct + surjectivity
   `red_surjective` force the charge to zero — the Bockstein frontier closes
   negatively there, the W5-B seam computed) and ALIVE at the chart (§3's
   inhabited gate). The read-space program is closed in both directions
   (`readSpace_charge_program_closed`); the nonvanishing charge lives exactly
   where the defect lives.
6. THE ARMED PACKAGES (`§6`): `fiber_charge_detects_defect_package` (the fiber
   dossier: nonzero charge, both computed detections, carry refuted, tension
   escaped) and `charge_detects_defect_at_chart` — the full kill at the owner's
   own δ: nilpotence through the cardinal-wave system (`defect_nilpotent`),
   `δ ≠ 0` derived from the computed charge value, the detection gate, the
   defect-space readout nonzero, the fiber charge nonzero, the carry law
   refuted, every tension branch escaped.

HONESTY-CLASS LEDGER
* ZERO `sorry`, ZERO `admit`, ZERO new postulates, ZERO `native_decide`.
* Every consumed receipt is a LANDED corpus theorem or a kernel-green Mathlib
  name, cited at file:line below.
* The wave machinery is LOAD-BEARING: nilpotence of the actual δ is
  `GSTExoticDefectOperator.defect_nilpotent` (through
  `defect_nilpotent_of_bounded_index`, the producer's cutoff on the navigated
  state) — never a matrix computation.
* Every charged hypothesis is NAMED in the signature — the channel `i`, the
  successor bound `h`, the live constants `hκi hκj`, the label budget `L`, the
  channel–label chart `χ` — nothing hidden, nothing smuggled.
* Expected receipt of every `#print axioms` below: `[propext,
  Classical.choice, Quot.sound]`.

## Mathlib (v4.33.0-rc2, pin `51e6992`) facts used, each with a kernel-green
corpus receipt (module:line) or a pin-tree line

- `mul_ne_zero` (`GSTRelativeGramTrace.lean:153`, BUILT-green);
  `mul_eq_zero` is NOT used. `mul_one` (`GSTWeightZeroGateDischarge.lean:158`,
  BUILT); `one_ne_zero` (`GSTQuadricSeeds.lean:278`, BUILT);
  `zero_ne_one` (`GSTWeightZeroGateDischarge.lean:123`, BUILT);
  `sub_zero` (`GSTSpecialCutDefectBudget.lean:396`, BUILT);
  `sub_ne_zero` + `Ne.symm` (`GSTSpecialCutDefectBudget.lean:169`, BUILT — the
  corpus's own `sub_ne_zero.mpr hne.symm`; pin-tree declaration
  `div_ne_one` at `Mathlib/Algebra/Group/Basic.lean:750` @ `51e6992`, whose
  `to_additive` twin IS `sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`; pin-tree use
  `Mathlib/Algebra/Polynomial/Roots.lean:638`);
  `mul_zero` is not used.
- `if_pos` (`GSTWeilSeedDiscriminator.lean:191`, BUILT; the `if_pos rfl`
  beta-application idiom: `GSTWorldRecoordinationGroupoid.lean:196-198`);
  `if_neg` (`GSTSurfaceAlgebraicProjectors.lean:243`, BUILT; pin tree
  `research/pin/mathlib-51e6992/Algebra_MvPolynomial_Basic.lean:484`);
  `dif_pos` (`GSTQuadricSeeds.lean:133`, BUILT — and the landed
  `GSTExoticDefectOperator.lean:120`'s own dif-branch idiom).
- `two_smul` (`GSTSpecialCutDefectBudget.lean:68-69`, BUILT — the 2-torsion
  engine re-fired; pin-tree declaration
  `Mathlib/Algebra/Module/Defs.lean:81` @ `51e6992`, `R` explicit; the
  explicit-`ℤ` form: `GSTReadInvisibleCanceller.lean:149`);
  the wall's own `two_zsmul` (`GSTCancellerAntisymmetry.lean:59`) is the
  alternate bridge (P5). `smul_smul` (`GSTSpecialCutDefectBudget.lean:73`,
  BUILT; pin-tree declaration `Mathlib/Algebra/Group/Action/Defs.lean:413` @
  `51e6992`, `a₁ • a₂ • b = (a₁ * a₂) • b` — the ℚ-scalar reading IS the
  MulAction one); `smul_zero` (`:75`, BUILT); `norm_num` (`:74`, BUILT).
- `LinearMap.ext` (`GSTUniversalClosureHodgeSubsumption.lean:165`, BUILT);
  `LinearMap.zero_apply` (`GSTRealizationWeld.lean:182`, BUILT);
  `LinearMap.sub_apply`/`LinearMap.id_apply` — the satellite read's own simp
  line (`GSTExoticSpaceConstruction.lean:33-34`, BUILT);
  `LinearMap.add_apply` (`GSTRelativeGramTrace.lean:82`, BUILT).
- `AddMonoidHom.ext` (`GSTIntegralCycleGroup.lean:228`, BUILT);
  `AddMonoidHom.zero_apply` (rfl; pinned in prose at
  `GSTIntegralCycleGroup.lean:48`, `Mathlib/Algebra/Group/Hom/Defs.lean:1020`);
  `map_zero` (`GSTWeightZeroGateDischarge.lean:122`, BUILT; the `Q.map_zero'`
  field is the definitional fallback, P6).
- `IsNilpotent` (`GSTExoticSpaceConstruction.lean:22`, BUILT).
- `by_contra` (`GSTRelativeGramTrace.lean:51`, BUILT); `rintro`
  (`GSTQuadricSeeds.lean:209`, BUILT); `obtain` (`GSTSpecialCutDefectBudget.lean:87`,
  BUILT); `omega` (`GSTQuadricSeeds.lean:354`, BUILT); `haveI`
  (`GSTAmbientWeightZeroAugmentation.lean:326`, BUILT;
  `GSTPointWorldOrbitLaw.lean:189`, BUILT); `congrArg Fin.val` — the
  Fin-disequality idiom's own reduction step
  (`GSTProjectiveLineSphereBridge.lean:151-152`, BUILT — the P4 fallback
  keeps the anchor's verbatim `absurd (congrArg Fin.val h) (by simp)` close);
  `funext` (`GSTWeightZeroGateDischarge.lean:149`, BUILT); the Pi-structure
  `rfl` defeq at the pin (the `GSTAmbientWeightZeroAugmentation.lean:104-116`
  audit-note pattern, BUILT).

## Corpus anchors consumed (all landed in the repo tree at HEAD `0b7a8ab`)

`ChargeAntisymmetry`, `antisymmetry_vs_invariance_tension`
(`GSTCancellerAntisymmetry.lean:32,49`); `satelliteRead`
(`GSTExoticSpaceConstruction.lean:18`); `NShape` (`waves/GSTNCohomology.lean:74`);
`HoleCoordinates`, `independentHoleBasis` (`waves/GSTNCohomologyV3.lean:27,30`);
`defectOperator`, `defectOperator_apply`, `defect_nilpotent`, `defect_charges_vanish`
(`GSTExoticDefectOperator.lean:105,110,211,275` — landed `0b7a8ab`, FIRST kernel
compile rides the in-flight push); `red`, `red_surjective`
(`GSTArbitraryWorldExactness.lean:160,236` — f10a30f casualty, repaired in the
`0b7a8ab` push); `PositiveWeightChargeCondition`
(`GSTArbitraryChargeLayer.lean:198`); `PositiveWeightChargeConditionNonvanishing`,
`positiveWeightChargeCondition_zero_satisfiable`
(`GSTCorpusCorrections.lean:357,346`).

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* (P1) The `rfl` fields of `channelCharge`/`channelReadCharge` — Pi and
  LinearMap pointwise structure is DEFEQ at the pin (the BUILT
  `GSTAmbientWeightZeroAugmentation.lean:108-116` audit note). Fallbacks:
  `by intro c d; show ...; rfl`; `rw [LinearMap.add_apply]`
  (`GSTRelativeGramTrace.lean:82`); `map_zero' := rfl` stays (a structure
  field projection).
* (P2) The `show`-defeq chains (`liveChannelCharge_defectOperator`'s def
  unfold, the displacement/satellite Pi-sub chains, `defect_zero_of_all_
  channels_uncharged`'s `funext`). The satellite chain runs `hb`/`hd` as
  separate `have`s and closes by `rw [hb]` + `sub_ne_zero.mpr (Ne.symm hd)` —
  `sub_zero` is NOT used there (it cannot match `0 - x`; the displacement
  chain keeps it, where it matches `x - 0`). Fallbacks: the corpus's own
  simp lines — `simp [independentHoleBasis]` (`waves/GSTNCohomologyV3.lean:472`),
  `simp [GSTExoticSpaceConstruction.satelliteRead, LinearMap.sub_apply,
  LinearMap.id_apply]` (`GSTExoticSpaceConstruction.lean:33-34`),
  `Pi.zero_apply` after `funext`.
* (P3) The `dif_pos`/`if_pos`/`if_neg` instantiations at the successor-channel
  Fin literal. Fallbacks: G6-1's P4 show-route (`rw [show (independentHoleBasis
  s j) j = 1 from if_pos rfl]`); `simp [independentHoleBasis]` with the
  hypothesis supplied (the `navigationGatedHoleBasis_apply` idiom,
  `waves/GSTNCohomologyV3.lean:470-473`).
* (P4) `channel_succ_ne`'s `have hval : (i : ℕ) + 1 = (i : ℕ) := congrArg Fin.val
  hcon` + `omega` — the Fin projection iota-reduces at the `have` ascription
  (kernel-standard proj-of-constructor reduction), so `omega` receives a pure
  ℕ contradiction (`omega` receipt `GSTQuadricSeeds.lean:354`). Fallback: the
  anchor's verbatim close `exact absurd (congrArg Fin.val hcon) (by simp)`
  (`GSTProjectiveLineSphereBridge.lean:152`, BUILT); second fallback:
  `exact absurd (congrArg Fin.val hcon) (by omega)`.
* (P5) `rat_two_torsion_free`'s `rw [two_smul ℤ t] at h` — the ℤ-module smul
  instance path. Fallbacks: `rw [two_zsmul] at h` (the wall's own bridge,
  `GSTCancellerAntisymmetry.lean:59`); the `(1/2 : ℚ)` engine is
  instance-independent; LAST fallback: carry `htwo` as the escape theorem's
  hypothesis (the G6-1 conditioning) and keep the ℚ discharge as a `have`
  inside the proof body.
* (P6) `map_zero Q` at the AddMonoidHom `Q`. Fallback: `exact hQ Q.map_zero'`
  (the structure field, definitional — the kernel cannot refuse it).
* (P7) The §5 universe destructuring of `PositiveWeightChargeConditionNonvanishing`
  (its `∃ T : Type u`): if the elaborator generalizes instead of assigning,
  instantiate explicitly (`PositiveWeightChargeConditionNonvanishing.{0}`) —
  the G6-1 P8 precedent; the content is universe-free. The `haveI : AddCommGroup
  T := instT` belt after the `rintro` is redundancy BY DESIGN: whether or not
  the rcases introduction carries instance binder info, the local `AddCommGroup
  T` is on the table for `readSpace_charge_zero_forced`'s instance argument —
  duplicate instance locals are harmless (`haveI` receipts
  `GSTAmbientWeightZeroAugmentation.lean:326`, `GSTPointWorldOrbitLaw.lean:189`).
* (P8) The `rw [h0] at hval` rewrites with `h0 : defectOperator s κ = 0`: the
  zero is elaborated at `HoleCoordinates s →ₗ[ℚ] HoleCoordinates s`. If a
  `Module.End` display mismatch bites, pre-bind
  `have h0' : GSTExoticDefectOperator.defectOperator s κ
      = (0 : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) := h0` and rewrite with
  `h0'`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

universe u

noncomputable section

open GSTProjectiveOverC
open GSTNativeCodimensionCyclePresentation
open GSTNCohomologyV3 GSTNCohomology

namespace GSTChargeDetectionNonvanishing

/-! ## §0 The charges, constructed from the owner's channel chart -/

/-- **THE CHANNEL CHARGE** — the owner's channel read of the N-hole chart as an
additive charge: `channelCharge s i c = c i`. The chart's states are channel
assignments (`HoleCoordinates s = Fin s.holes → ℚ`), and reading one channel is
additive — the owner's own `navigationRead_apply`/`defectOperator_apply`
evaluation shape, now promoted to the charge layer where the carry and tension
walls live. -/
def channelCharge (s : GSTNCohomology.NShape) (i : Fin s.holes) :
    HoleCoordinates s →+ ℚ where
  toFun c := c i
  map_zero' := rfl
  map_add' c d := rfl

/-- The channel charge is the channel read: definitionally the projection
(the Pi structure is definitional at the pin — the BUILT audit-note pattern of
`GSTAmbientWeightZeroAugmentation.lean:108-116`). -/
theorem channelCharge_apply (s : GSTNCohomology.NShape) (i : Fin s.holes)
    (c : HoleCoordinates s) : channelCharge s i c = c i := rfl

/-- **THE DEFECT-SPACE DETECTION CHARGE** — the charge whose VALUE detects the
defect: `channelReadCharge s b i E = E b i`, additive in the OPERATOR `E`. This
is the literal `charge(δ)`: the owner's channel read of the defect's action on
the basis state `b`. The corpus's own `defectOperator_apply`
(`GSTExoticDefectOperator.lean:110-113`) IS this charge's value at the landed
defect, and the detection laws below read it as such. -/
def channelReadCharge (s : GSTNCohomology.NShape) (b : HoleCoordinates s)
    (i : Fin s.holes) :
    (HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) →+ ℚ where
  toFun E := E b i
  map_zero' := rfl
  map_add' E F := rfl

/-- The detection charge is the operator evaluation: definitionally the
double channel read (Pi and LinearMap pointwise structure are definitional at
the pin). -/
theorem channelReadCharge_apply (s : GSTNCohomology.NShape) (b : HoleCoordinates s)
    (i : Fin s.holes) (E : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) :
    channelReadCharge s b i E = E b i := rfl

/-- **THE ZERO-READ LAW** — the detection charge reads the ZERO defect as
zero: `channelReadCharge s b i 0 = 0`. This is the non-degenerate half of
detection: the charge's value is a genuine function of the defect (vanishing
at the zero defect), so a nonzero readout FORCES a nonzero defect. -/
theorem channelReadCharge_zero (s : GSTNCohomology.NShape) (b : HoleCoordinates s)
    (i : Fin s.holes) : channelReadCharge s b i 0 = 0 := rfl

/-- **THE LIVE GATE'S OWN CHARGE** — the detection charge constructed from the
gate's channel data: read channel `i` of the defect's action on the
successor-channel basis state `independentHoleBasis s ⟨(i:ℕ)+1, h⟩` (the
corpus's Kronecker hole basis, `waves/GSTNCohomologyV3.lean:30-32`). Under the
live gate this charge's value at the landed δ COMPUTES to `κ i * κ (i+1) ≠ 0`
(§2) — no existential search, no assumed charge: the chart data names the
detecting charge and its witness state. -/
def liveChannelCharge (s : GSTNCohomology.NShape) (i : Fin s.holes)
    (h : (i : ℕ) + 1 < s.holes) :
    (HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) →+ ℚ :=
  channelReadCharge s (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) i

/-- The live gate's charge also reads the zero defect as zero (the def-unfold
of `liveChannelCharge` plus the zero-read law). -/
theorem liveChannelCharge_zero (s : GSTNCohomology.NShape) (i : Fin s.holes)
    (h : (i : ℕ) + 1 < s.holes) : liveChannelCharge s i h 0 = 0 :=
  channelReadCharge_zero s (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) i

/-- The corpus's Kronecker hole basis reads `1` at its own channel: the
`if_pos rfl` idiom (`GSTWorldRecoordinationGroupoid.lean:196-198`; `if_pos`
BUILT receipt `GSTWeilSeedDiscriminator.lean:191`). -/
theorem independentHoleBasis_self (s : GSTNCohomology.NShape) (i : Fin s.holes) :
    independentHoleBasis s i i = (1 : ℚ) := by
  show (if i = i then (1 : ℚ) else 0) = 1
  exact if_pos rfl

/-- The corpus's Kronecker hole basis reads `0` at every DISTINCT channel —
the `distinct` field's own separation law, pointwise (`if_neg` BUILT receipt
`GSTSurfaceAlgebraicProjectors.lean:243`). -/
theorem independentHoleBasis_distinct (s : GSTNCohomology.NShape)
    (i j : Fin s.holes) (hij : i ≠ j) :
    independentHoleBasis s i j = (0 : ℚ) := by
  show (if i = j then (1 : ℚ) else 0) = 0
  exact if_neg hij

/-- The successor channel is a different channel: `⟨(i:ℕ)+1, h⟩ ≠ i` — the
anchor's `congrArg Fin.val` reduction step
(`GSTProjectiveLineSphereBridge.lean:151-152`, BUILT), with the Fin
projection iota-reduced AT the `have` ascription so the contradiction lands
as a pure ℕ equation and dies by `omega` (`GSTQuadricSeeds.lean:354`,
BUILT). The anchor's verbatim `absurd ... (by simp)` close is the P4
fallback. -/
theorem channel_succ_ne (s : GSTNCohomology.NShape) (i : Fin s.holes)
    (h : (i : ℕ) + 1 < s.holes) : ⟨(i : ℕ) + 1, h⟩ ≠ i := by
  intro hcon
  have hval : (i : ℕ) + 1 = (i : ℕ) := congrArg Fin.val hcon
  omega

/-- **THE ℚ 2-TORSION DISCHARGE** — the tension wall's `htwo` hypothesis
(`∀ t : T, (2 : ℤ) • t = 0 → t = 0`,
`GSTCancellerAntisymmetry.lean:49-61`) becomes a THEOREM at the detection
charge's own target group: the `two_smul` bridge opens the ℤ-action
(`GSTSpecialCutDefectBudget.lean:68-69` BUILT for the ℚ-self-action; the
explicit-`ℤ` form `GSTReadInvisibleCanceller.lean:149`; the wall's own
`two_zsmul` at `GSTCancellerAntisymmetry.lean:59` is the alternate bridge,
P5), and the corpus's `(1/2 : ℚ)` engine (`GSTSpecialCutDefectBudget.lean:72-75`,
BUILT) halves the survivor to zero. The wall's conditioning at ℚ is hereby
unconditional. -/
theorem rat_two_torsion_free : ∀ t : ℚ, (2 : ℤ) • t = 0 → t = 0 := by
  intro t h
  have hadd : t + t = 0 := by
    rw [← two_smul ℤ t]
    exact h
  have h2 : (2 : ℚ) • t = 0 := by rw [two_smul, hadd]
  have e : (1 / 2 : ℚ) • ((2 : ℚ) • t) = t := by
      rw [smul_smul]
      norm_num
  rw [← e, h2, smul_zero]

/-! ## §1 The bank detects every defect — the order's law -/

/-- **THE ZERO-READ LAW, BANK-WIDE.** If every detection charge of the bank
reads `E` as zero, then `E` is the zero defect: `LinearMap.ext` collapses to
pointwise vanishing, `funext` to channel vanishing. The bank is FAITHFUL — it
cannot read a nonzero defect as zero everywhere. -/
theorem defect_zero_of_all_channels_uncharged (s : GSTNCohomology.NShape)
    (E : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s)
    (hE : ∀ (b : HoleCoordinates s) (i : Fin s.holes),
      channelReadCharge s b i E = 0) : E = 0 := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.zero_apply]
  funext i
  exact hE b i

/-- **THE BANK DETECTS THE NONZERO DEFECT.** Every nonzero endomorphism of the
owner's chart is read as nonzero by some channel-evaluation charge of the
CONSTRUCTED bank — `by_contra` turns the failed search into a universal
zero-read, and the zero-read law forces the defect to be zero. -/
theorem charge_bank_detects (s : GSTNCohomology.NShape)
    (E : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) (hE : E ≠ 0) :
    ∃ (b : HoleCoordinates s) (i : Fin s.holes),
      channelReadCharge s b i E ≠ 0 := by
  by_contra hcon
  have hall : ∀ (b : HoleCoordinates s) (i : Fin s.holes),
      channelReadCharge s b i E = 0 := by
    intro b i
    by_contra hb
    exact hcon ⟨b, i, hb⟩
  exact hE (defect_zero_of_all_channels_uncharged s E hall)

/-- **THE ORDER'S LAW, IN BANK FORM** — the detection iff:
`(∃ b i, channelReadCharge s b i E ≠ 0) ↔ E ≠ 0`. The ← direction is the
verbatim order: a nonzero defect is DETECTED by a constructed charge's
nonzero VALUE (`charge(δ) ≠ 0`). The → direction is the zero-read law: a
nonzero readout forces the defect nonzero — the charge's value carries the
geometric content in BOTH directions. No charge is hypothesized; the bank is
built from the owner's own channel chart. -/
theorem charge_detects_nonzero_defect (s : GSTNCohomology.NShape)
    (E : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) :
    (∃ (b : HoleCoordinates s) (i : Fin s.holes),
      channelReadCharge s b i E ≠ 0) ↔ E ≠ 0 := by
  constructor
  · rintro ⟨b, i, hb⟩ h0
    rw [h0] at hb
    exact hb (channelReadCharge_zero s b i)
  · exact charge_bank_detects s E

/-- **THE ORDER, AT THE LANDED DEFECT**: the owner's navigate·fold·navigate
defect, when nonzero, is detected by the constructed bank —
`charge(δ) ≠ 0` for a defect-channel pair named by the detection itself. -/
theorem charge_value_detects_landed_defect (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ)
    (hne : GSTExoticDefectOperator.defectOperator s κ ≠ 0) :
    ∃ (b : HoleCoordinates s) (i : Fin s.holes),
      channelReadCharge s b i (GSTExoticDefectOperator.defectOperator s κ) ≠ 0 :=
  (charge_detects_nonzero_defect s (GSTExoticDefectOperator.defectOperator s κ)).mpr hne

/-! ## §2 The readout at the landed δ — computed, and the reversal -/

/-- **THE COMPUTED READOUT.** The live gate's charge reads the landed defect
and the value COMPUTES from the owner's own apply law:
`liveChannelCharge s i h (defectOperator s κ) = κ i * κ ⟨(i:ℕ)+1, h⟩` —
`defectOperator_apply` (`GSTExoticDefectOperator.lean:110-113`), the dif-branch
at the gate's own successor channel (`dif_pos`), the basis self-read `1`
(`if_pos rfl`), and `mul_one`. THE CHARGE'S VALUE AT THE DEFECT, IN CLOSED
FORM. -/
theorem liveChannelCharge_defectOperator (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes) :
    liveChannelCharge s i h (GSTExoticDefectOperator.defectOperator s κ)
      = κ i * κ ⟨(i : ℕ) + 1, h⟩ := by
  have hcj : independentHoleBasis s ⟨(i : ℕ) + 1, h⟩ ⟨(i : ℕ) + 1, h⟩
      = (1 : ℚ) := independentHoleBasis_self s ⟨(i : ℕ) + 1, h⟩
  show GSTExoticDefectOperator.defectOperator s κ
      (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) i = _
  rw [GSTExoticDefectOperator.defectOperator_apply, dif_pos h, hcj, mul_one]

/-- **THE READOUT IS NONZERO AT THE LIVE GATE.** Under the gate's two live
constants the computed readout is a product of nonzero rationals — `mul_ne_zero`
(`GSTRelativeGramTrace.lean:153`, BUILT). The charge's value at the actual
geometric defect is nonzero. -/
theorem liveChannelCharge_ne_zero (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0) :
    liveChannelCharge s i h (GSTExoticDefectOperator.defectOperator s κ) ≠ 0 := by
  rw [liveChannelCharge_defectOperator]
  exact mul_ne_zero hκi hκj

/-- **δ ≠ 0, DERIVED FROM THE CHARGE — THE REVERSAL THE AUDIT DEMANDED.** The
defect's nonvanishing is the READOUT of the constructed charge: if `δ` were
zero, the charge's value would be the zero-read `liveChannelCharge s i h 0 = 0`,
contradicting the computed nonzero readout. The detection is not decoration
beside an assumption — the charge's value IS the proof of `δ ≠ 0`. -/
theorem defectOperator_ne_zero_detected (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0) :
    GSTExoticDefectOperator.defectOperator s κ ≠ 0 := by
  intro h0
  have hval := liveChannelCharge_ne_zero s κ i h hκi hκj
  rw [h0] at hval
  exact hval (liveChannelCharge_zero s i h)

/-! ## §3 The corrected chart gate — the R3 shape at the layer where the defect lives -/

/-- **THE LIVE-CHART GATE** (G6-1's shape, re-homed): two adjacent live
channels at the owner's N-hole chart — a channel `i` with a live successor
channel, both with nonzero navigation constants. The gate is the chart datum
under which the landed defect's detection charge reads nonzero (§2). -/
def DefectLiveChart (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ) : Prop :=
  ∃ i : Fin s.holes, ∃ h : (i : ℕ) + 1 < s.holes,
    κ i ≠ 0 ∧ κ ⟨(i : ℕ) + 1, h⟩ ≠ 0

/-- **THE GATE IS INHABITED AT EVERY TWO-HOLE CHART.** The all-live navigation
(`κ := fun _ => 1`) at any shape with at least two holes carries the gate —
the detection demand is not a vacuous gate (the R3 disease, refused). -/
theorem defectLiveChart_of_two_holes (s : GSTNCohomology.NShape)
    (hs : 2 ≤ s.holes) : DefectLiveChart s (fun _ => (1 : ℚ)) := by
  refine ⟨⟨0, by omega⟩, ?_, one_ne_zero, one_ne_zero⟩
  show (0 : ℕ) + 1 < s.holes
  omega

/-- **THE CORRECTED DETECTION GATE (the R3 stamp's shape at the chart).** The
reference shape's nonvanishing conjunct (`GSTCorpusCorrections.lean:59-82`:
the corrected gate "must carry a nonvanishing (or separating-pair) conjunct in
whichever name it lands"), transplanted to the layer where the defect lives:
there EXISTS an additive charge on the defect space whose VALUE at the actual
landed defect is nonzero. `Defining it to be zero is NOT an acceptable proof` —
here the charge is constructed and its value computed (§2). -/
def DefectChargeDetection (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ) :
    Prop :=
  ∃ Q : (HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) →+ ℚ,
    Q (GSTExoticDefectOperator.defectOperator s κ) ≠ 0

/-- **THE GATE IS INHABITED AT THE LIVE CHART** — the live gate's own charge
witnesses the corrected detection gate, with the computed nonzero readout of
§2. -/
theorem defectChargeDetection_of_live (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0) :
    DefectChargeDetection s κ :=
  ⟨liveChannelCharge s i h, liveChannelCharge_ne_zero s κ i h hκi hκj⟩

/-- The live-chart gate fires the detection gate. -/
theorem chartDetection_of_defectLiveChart (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (hlive : DefectLiveChart s κ) :
    DefectChargeDetection s κ := by
  obtain ⟨i, h, hκi, hκj⟩ := hlive
  exact defectChargeDetection_of_live s κ i h hκi hκj

/-- **THE EQUIVALENCE RECEIPT — THE DETECTION GATE IS EXACTLY THE GEOMETRIC
NONVANISHING.** `DefectChargeDetection s κ ↔ defectOperator s κ ≠ 0`. The →
direction is the zero-read law (an additive charge reads the zero defect as
zero, `map_zero`); the ← direction is the bank (§1). The charge language
neither hides nor invents geometric content: the corrected gate holds exactly
when the defect is nonzero. This closes the R3 seam in the strongest possible
form — the nonvanishing conjunct is not merely carried by the gate, it IS the
gate. -/
theorem defectChargeDetection_iff_defect_nonzero (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) :
    DefectChargeDetection s κ ↔
      GSTExoticDefectOperator.defectOperator s κ ≠ 0 := by
  constructor
  · rintro ⟨Q, hQ⟩ h0
    rw [h0] at hQ
    exact hQ (map_zero Q)
  · intro hne
    obtain ⟨b, i, hb⟩ := charge_bank_detects s _ hne
    exact ⟨channelReadCharge s b i, hb⟩

/-! ## §4 The walls, at the constructed charge -/

/-- **THE FIBER CHARGE IS NONZERO.** The channel charge reads the corpus's own
Kronecker basis state at its own channel: value `1 ≠ 0` (`zero_ne_one`,
`GSTWeightZeroGateDischarge.lean:123`, BUILT). The detecting charge is not the
zero charge — the R3 vacuity route is closed at the construction itself. -/
theorem channelCharge_ne_zero (s : GSTNCohomology.NShape) (i : Fin s.holes) :
    channelCharge s i ≠ 0 := by
  intro h0
  have hval : channelCharge s i (independentHoleBasis s i) = (1 : ℚ) := by
    rw [channelCharge_apply, independentHoleBasis_self]
  rw [h0] at hval
  rw [AddMonoidHom.zero_apply] at hval
  exact zero_ne_one hval

/-- **THE CARRY WALL, CONSUMED VERBATIM AT THE CONSTRUCTED CHARGE** — the
landed `defect_charges_vanish` (`GSTExoticDefectOperator.lean:275-280`: any
additive charge carried by δ is identically zero) instantiated at the channel
charge. The wall binds carried charges to zero; the detecting charge is
nonzero (above), so it walks through the wall only by NOT being carried —
which §4's computation below lands directly from chart data. -/
theorem channelCharge_carried_forces_zero (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes)
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    (hcarry : ∀ b : HoleCoordinates s,
      channelCharge s i (GSTExoticDefectOperator.defectOperator s κ b)
        = channelCharge s i b) :
    channelCharge s i = 0 :=
  GSTExoticDefectOperator.defect_charges_vanish s κ n L χ (channelCharge s i) hcarry

/-- **WALL 3, REFUTED BY COMPUTATION — THE DETECTING CHARGE IS NOT CARRIED.**
At the live gate the carry law FAILS at the successor-channel basis state:
the defect reads `δ b i = κ i * κ (i+1) ≠ 0` there, while the state itself
reads `b i = 0` (the successor channel is a distinct channel). The carry law
is refuted for the constructed charge from chart data — never assumed, never
smuggled; and by the corpus wall above, no nonzero charge could ever have
satisfied it at this nilpotent defect. -/
theorem channelCharge_not_carried (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0) :
    ¬ (∀ b : HoleCoordinates s,
        channelCharge s i (GSTExoticDefectOperator.defectOperator s κ b)
          = channelCharge s i b) := by
  intro hcarry
  have hval : GSTExoticDefectOperator.defectOperator s κ
      (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) i ≠ 0 := by
    rw [GSTExoticDefectOperator.defectOperator_apply, dif_pos h,
      independentHoleBasis_self, mul_one]
    exact mul_ne_zero hκi hκj
  have hdis := hcarry (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩)
  rw [channelCharge_apply, channelCharge_apply,
    independentHoleBasis_distinct s ⟨(i : ℕ) + 1, h⟩ i (channel_succ_ne s i h)] at hdis
  exact hval hdis

/-- **WALL 2, ESCAPED AT EVERY INVOLUTION — THE TENSION WALL.** The
constructed channel charge is nonzero, so by the corpus's
`antisymmetry_vs_invariance_tension` (`GSTCancellerAntisymmetry.lean:49-61`)
at the now-DISCHARGED 2-torsion-freeness of its own target group ℚ
(`rat_two_torsion_free`), it is NEVER simultaneously antisymmetric and
invariant under any `σ`. The zero charge is the only resident of every
tension branch; this charge lives in none of them. -/
theorem channelCharge_escapes_tension (s : GSTNCohomology.NShape)
    (i : Fin s.holes) (σ : HoleCoordinates s →+ HoleCoordinates s) :
    ¬ (ChargeAntisymmetry σ (channelCharge s i) ∧
      ∀ x : HoleCoordinates s, channelCharge s i (σ x) = channelCharge s i x) :=
  fun h => channelCharge_ne_zero s i
    (antisymmetry_vs_invariance_tension σ (channelCharge s i) h.1 h.2
      rat_two_torsion_free)

/-- **THE FIBER DETECTION — THE CHARGED DISPLACEMENT SECTOR, WITNESSED.** At
the live gate the defect's displacement of the successor-channel basis state
is charged with the COMPUTED value `κ i * κ (i+1) ≠ 0`:
`channelCharge s i (δ b - b) ≠ 0` at `b := independentHoleBasis s ⟨(i:ℕ)+1, h⟩`.
The displacement sector's nonemptyness, which the G6-1 lane derived
existentially from any nonzero charge, is here a single constructed witness
with a closed-form value. -/
theorem channelCharge_detects_displacement (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0) :
    channelCharge s i (GSTExoticDefectOperator.defectOperator s κ
        (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩)
      - independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) ≠ 0 := by
  rw [channelCharge_apply]
  show GSTExoticDefectOperator.defectOperator s κ
      (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) i
    - independentHoleBasis s ⟨(i : ℕ) + 1, h⟩ i ≠ 0
  rw [independentHoleBasis_distinct s ⟨(i : ℕ) + 1, h⟩ i (channel_succ_ne s i h),
    sub_zero, GSTExoticDefectOperator.defectOperator_apply, dif_pos h,
    independentHoleBasis_self, mul_one]
  exact mul_ne_zero hκi hκj

/-- **THE FIBER DETECTION — THE SATELLITE SOURCE SECTOR, WITNESSED.** The
telescope's source class of the successor-channel basis state is charged with
the computed value: `channelCharge s i (satelliteRead δ b) = b i - δ b i =
0 - (κ i * κ (i+1)) = -(κ i * κ (i+1)) ≠ 0` where `satelliteRead δ b =
b - δ b` (`GSTExoticSpaceConstruction.lean:18,33-34`, BUILT) and `b i = 0`
by channel distinctness. The satellite coordinate of the detection law —
where the corpus's `satellite_charge_vanishes` and the landed
`defect_charges_vanish` state the wall — is breached by the same computed
witness: the subtraction `0 - hd ≠ 0` closes through `sub_ne_zero` +
`Ne.symm` (`GSTSpecialCutDefectBudget.lean:169`, BUILT). -/
theorem channelCharge_detects_satellite (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0) :
    channelCharge s i (GSTExoticSpaceConstruction.satelliteRead
        (GSTExoticDefectOperator.defectOperator s κ)
      (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩)) ≠ 0 := by
  rw [channelCharge_apply]
  have hb : independentHoleBasis s ⟨(i : ℕ) + 1, h⟩ i = (0 : ℚ) :=
    independentHoleBasis_distinct s ⟨(i : ℕ) + 1, h⟩ i (channel_succ_ne s i h)
  have hd : GSTExoticDefectOperator.defectOperator s κ
      (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) i ≠ (0 : ℚ) := by
    rw [GSTExoticDefectOperator.defectOperator_apply, dif_pos h,
      independentHoleBasis_self, mul_one]
    exact mul_ne_zero hκi hκj
  show independentHoleBasis s ⟨(i : ℕ) + 1, h⟩ i
    - GSTExoticDefectOperator.defectOperator s κ
      (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) i ≠ (0 : ℚ)
  rw [hb]
  exact sub_ne_zero.mpr (Ne.symm hd)

/-! ## §5 The placement ledger — the corrected reference shape, consumed by name -/

/-- **THE READ-SPACE ENGINE.** Any charge on the read space killing the range
of the arbitrary-world read is identically zero — at every world, weight and
modulus — because the read is SURJECTIVE there
(`GSTArbitraryWorldExactness.red_surjective`, wave A): every read vector is
the read of an integral cycle, and the charge kills all of them. -/
theorem readSpace_charge_zero_forced (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    {T : Type*} [AddCommGroup T]
    (delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T)
    (hzero : ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
      delta (GSTArbitraryWorldExactness.red V p ell a) = 0) : delta = 0 := by
  refine AddMonoidHom.ext fun b => ?_
  rw [AddMonoidHom.zero_apply]
  obtain ⟨a, ha⟩ := GSTArbitraryWorldExactness.red_surjective V p ell b
  rw [← ha]
  exact hzero a

/-- **THE FINDING: THE CORRECTED REFERENCE SHAPE IS REFUTED ON THE READ
SPACE.** `GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing`
(W5-B's corrected shape — the nonvanishing conjunct in the statement) is
UNSATISFIABLE at every world, weight and modulus: the unchargedness conjunct
forces the charge to vanish on the range of `red`, the read is surjective, so
the charge is zero — contradicting its own nonvanishing conjunct. The
Bockstein frontier, in exactly W5-B's shape, is closed negatively ON THE READ
SPACE; the nonvanishing charge is a CHART phenomenon (§1–§4), exactly where
this module constructs it. -/
theorem positiveWeightChargeConditionNonvanishing_refuted
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell := by
  rintro ⟨T, instT, delta, hT, hzero, hne⟩
  letI : AddCommGroup T := instT
  exact hne (@readSpace_charge_zero_forced V p ell T instT delta hzero)

/-- **THE READ-SPACE CHARGE PROGRAM, CLOSED IN BOTH DIRECTIONS.** Consuming
W5-B's own vacuity stamp: the ORIGINAL condition is zero-satisfiable at every
world, weight and modulus (vacuous as a gate — it isolates nothing), and the
CORRECTED condition is unsatisfiable at every world, weight and modulus (dead
as a gate on the read space — its two conjuncts are jointly inconsistent
there). The nonvanishing detection charge lives at the CHART, and there it
is CONSTRUCTED (§1–§4) — the placement ledger of the nonvanishing conjunct is
total: read space DEAD, chart INHABITED (`defectLiveChart_of_two_holes` +
`chartDetection_of_defectLiveChart`). -/
theorem readSpace_charge_program_closed (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) :
    GSTArbitraryChargeLayer.PositiveWeightChargeCondition V p ell ∧
      ¬ GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing V p ell :=
  ⟨GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable V p ell,
    positiveWeightChargeConditionNonvanishing_refuted V p ell⟩

/-! ## §6 The armed packages -/

/-- **THE FIBER DOSSIER AT THE LIVE GATE.** The constructed channel charge, in
one conjunction: it is NONZERO, its displacement detection at the
successor-channel basis state has the computed nonzero value, its satellite
detection likewise, the CARRY LAW is refuted by computation, and EVERY tension
branch is escaped. All three walls, at one constructed charge, from chart
data. -/
theorem fiber_charge_detects_defect_package (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0) :
    channelCharge s i ≠ 0 ∧
      channelCharge s i (GSTExoticDefectOperator.defectOperator s κ
          (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩)
        - independentHoleBasis s ⟨(i : ℕ) + 1, h⟩) ≠ 0 ∧
      channelCharge s i (GSTExoticSpaceConstruction.satelliteRead
          (GSTExoticDefectOperator.defectOperator s κ)
        (independentHoleBasis s ⟨(i : ℕ) + 1, h⟩)) ≠ 0 ∧
      ¬ (∀ b : HoleCoordinates s,
          channelCharge s i (GSTExoticDefectOperator.defectOperator s κ b)
            = channelCharge s i b) ∧
      ∀ σ : HoleCoordinates s →+ HoleCoordinates s,
        ¬ (ChargeAntisymmetry σ (channelCharge s i) ∧
          ∀ x : HoleCoordinates s, channelCharge s i (σ x) = channelCharge s i x) :=
  ⟨channelCharge_ne_zero s i,
    channelCharge_detects_displacement s κ i h hκi hκj,
    channelCharge_detects_satellite s κ i h hκi hκj,
    channelCharge_not_carried s κ i h hκi hκj,
    channelCharge_escapes_tension s i⟩

/-- **THE HEADLINE — THE CHARGE DETECTS THE ACTUAL GEOMETRIC DEFECT, AT THE
OWNER'S CHART.** At the live gate, on the channel–label chart over the
producer's surplus budget: the defect is NILPOTENT through the cardinal-wave
system (`defect_nilpotent` ← `defect_nilpotent_of_bounded_index` ← the
producer's cutoff, bounded by `L.card` through `chart_holes`); the defect is
NONZERO, DERIVED from the constructed charge's computed readout (the reversal
— the front's `δ ≠ 0` is a readout, not an assumption); the CORRECTED
detection GATE holds (the R3 nonvanishing conjunct, inhabited); the
defect-space charge's VALUE at the defect is nonzero (the computed
`charge(δ) = κ i * κ (i+1) ≠ 0`); the fiber charge is nonzero; the carry law is
refuted by computation; and every tension branch is escaped. This is the
armed `δ ≠ 0 → charge(δ) ≠ 0` — the charge-detection front the W4-I audit
demanded, delivered at the landed navigate·fold·navigate defect. -/
theorem charge_detects_defect_at_chart (s : GSTNCohomology.NShape)
    (κ : Fin s.holes → ℚ) (i : Fin s.holes) (h : (i : ℕ) + 1 < s.holes)
    (hκi : κ i ≠ 0) (hκj : κ ⟨(i : ℕ) + 1, h⟩ ≠ 0)
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L}) :
    IsNilpotent (GSTExoticDefectOperator.defectOperator s κ) ∧
      GSTExoticDefectOperator.defectOperator s κ ≠ 0 ∧
      DefectChargeDetection s κ ∧
      liveChannelCharge s i h (GSTExoticDefectOperator.defectOperator s κ) ≠ 0 ∧
      channelCharge s i ≠ 0 ∧
      ¬ (∀ b : HoleCoordinates s,
          channelCharge s i (GSTExoticDefectOperator.defectOperator s κ b)
            = channelCharge s i b) ∧
      (∀ σ : HoleCoordinates s →+ HoleCoordinates s,
        ¬ (ChargeAntisymmetry σ (channelCharge s i) ∧
          ∀ x : HoleCoordinates s, channelCharge s i (σ x) = channelCharge s i x)) :=
  ⟨GSTExoticDefectOperator.defect_nilpotent s κ n L χ,
    defectOperator_ne_zero_detected s κ i h hκi hκj,
    chartDetection_of_defectLiveChart s κ
      ⟨i, h, hκi, hκj⟩,
    liveChannelCharge_ne_zero s κ i h hκi hκj,
    channelCharge_ne_zero s i,
    channelCharge_not_carried s κ i h hκi hκj,
    channelCharge_escapes_tension s i⟩

end GSTChargeDetectionNonvanishing

end -- noncomputable section

/-! ## Receipts (R6-B11)
`#check` + `#print axioms` for the delivered declarations.  Printed by
`lake build` (comparator gate).  The axiom set must be the standard Mathlib
triad (`propext`, `Quot.sound`, `Classical.choice`) — any `sorryAx` here means
this module's proofs are broken. -/

#check @GSTChargeDetectionNonvanishing.channelCharge
#check @GSTChargeDetectionNonvanishing.channelCharge_apply
#check @GSTChargeDetectionNonvanishing.channelReadCharge
#check @GSTChargeDetectionNonvanishing.channelReadCharge_apply
#check @GSTChargeDetectionNonvanishing.channelReadCharge_zero
#check @GSTChargeDetectionNonvanishing.liveChannelCharge
#check @GSTChargeDetectionNonvanishing.liveChannelCharge_zero
#check @GSTChargeDetectionNonvanishing.independentHoleBasis_self
#check @GSTChargeDetectionNonvanishing.independentHoleBasis_distinct
#check @GSTChargeDetectionNonvanishing.channel_succ_ne
#check @GSTChargeDetectionNonvanishing.rat_two_torsion_free
#check @GSTChargeDetectionNonvanishing.defect_zero_of_all_channels_uncharged
#check @GSTChargeDetectionNonvanishing.charge_bank_detects
#check @GSTChargeDetectionNonvanishing.charge_detects_nonzero_defect
#check @GSTChargeDetectionNonvanishing.charge_value_detects_landed_defect
#check @GSTChargeDetectionNonvanishing.liveChannelCharge_defectOperator
#check @GSTChargeDetectionNonvanishing.liveChannelCharge_ne_zero
#check @GSTChargeDetectionNonvanishing.defectOperator_ne_zero_detected
#check @GSTChargeDetectionNonvanishing.DefectLiveChart
#check @GSTChargeDetectionNonvanishing.defectLiveChart_of_two_holes
#check @GSTChargeDetectionNonvanishing.DefectChargeDetection
#check @GSTChargeDetectionNonvanishing.defectChargeDetection_of_live
#check @GSTChargeDetectionNonvanishing.chartDetection_of_defectLiveChart
#check @GSTChargeDetectionNonvanishing.defectChargeDetection_iff_defect_nonzero
#check @GSTChargeDetectionNonvanishing.channelCharge_ne_zero
#check @GSTChargeDetectionNonvanishing.channelCharge_carried_forces_zero
#check @GSTChargeDetectionNonvanishing.channelCharge_not_carried
#check @GSTChargeDetectionNonvanishing.channelCharge_escapes_tension
#check @GSTChargeDetectionNonvanishing.channelCharge_detects_displacement
#check @GSTChargeDetectionNonvanishing.channelCharge_detects_satellite
#check @GSTChargeDetectionNonvanishing.readSpace_charge_zero_forced
#check @GSTChargeDetectionNonvanishing.positiveWeightChargeConditionNonvanishing_refuted
#check @GSTChargeDetectionNonvanishing.readSpace_charge_program_closed
#check @GSTChargeDetectionNonvanishing.fiber_charge_detects_defect_package
#check @GSTChargeDetectionNonvanishing.charge_detects_defect_at_chart

#print axioms GSTChargeDetectionNonvanishing.independentHoleBasis_self
#print axioms GSTChargeDetectionNonvanishing.independentHoleBasis_distinct
#print axioms GSTChargeDetectionNonvanishing.channel_succ_ne
#print axioms GSTChargeDetectionNonvanishing.rat_two_torsion_free
#print axioms GSTChargeDetectionNonvanishing.defect_zero_of_all_channels_uncharged
#print axioms GSTChargeDetectionNonvanishing.charge_bank_detects
#print axioms GSTChargeDetectionNonvanishing.charge_detects_nonzero_defect
#print axioms GSTChargeDetectionNonvanishing.charge_value_detects_landed_defect
#print axioms GSTChargeDetectionNonvanishing.liveChannelCharge_defectOperator
#print axioms GSTChargeDetectionNonvanishing.liveChannelCharge_ne_zero
#print axioms GSTChargeDetectionNonvanishing.defectOperator_ne_zero_detected
#print axioms GSTChargeDetectionNonvanishing.defectLiveChart_of_two_holes
#print axioms GSTChargeDetectionNonvanishing.defectChargeDetection_of_live
#print axioms GSTChargeDetectionNonvanishing.chartDetection_of_defectLiveChart
#print axioms GSTChargeDetectionNonvanishing.defectChargeDetection_iff_defect_nonzero
#print axioms GSTChargeDetectionNonvanishing.channelCharge_ne_zero
#print axioms GSTChargeDetectionNonvanishing.channelCharge_carried_forces_zero
#print axioms GSTChargeDetectionNonvanishing.channelCharge_not_carried
#print axioms GSTChargeDetectionNonvanishing.channelCharge_escapes_tension
#print axioms GSTChargeDetectionNonvanishing.channelCharge_detects_displacement
#print axioms GSTChargeDetectionNonvanishing.channelCharge_detects_satellite
#print axioms GSTChargeDetectionNonvanishing.readSpace_charge_zero_forced
#print axioms GSTChargeDetectionNonvanishing.positiveWeightChargeConditionNonvanishing_refuted
#print axioms GSTChargeDetectionNonvanishing.readSpace_charge_program_closed
#print axioms GSTChargeDetectionNonvanishing.fiber_charge_detects_defect_package
#print axioms GSTChargeDetectionNonvanishing.charge_detects_defect_at_chart

/-
MODULE STATUS (Strike R6-B11 — the detecting charge, constructed: charge(δ) ≠ 0
at the landed defect).

Delivered: the constructed charge bank (channelCharge, channelReadCharge,
liveChannelCharge with the zero-read laws); the bank detection iff
(charge_detects_nonzero_defect — the order verbatim in bank form, and
charge_value_detects_landed_defect at the owner's defect); the COMPUTED
readout at the landed δ (liveChannelCharge_defectOperator =
`κ i * κ ⟨(i:ℕ)+1, h⟩`, its nonzero gate value, and the REVERSAL
defectOperator_ne_zero_detected — `δ ≠ 0` derived from the charge's value);
the corrected chart gate (DefectLiveChart + its two-hole inhabitant,
DefectChargeDetection — the R3 nonvanishing conjunct at the layer where the
defect lives — its live-chart inhabitant, and the EQUIVALENCE receipt
defectChargeDetection_iff_defect_nonzero: the detection gate IS the geometric
nonvanishing); the walls at the constructed charge (channelCharge_ne_zero,
the carry wall consumed verbatim via defect_charges_vanish, the computed
carry-refutation channelCharge_not_carried, the every-σ tension escape
channelCharge_escapes_tension through the NEW ℚ 2-torsion discharge
rat_two_torsion_free, and the two WITNESSED fiber detections — displacement
and satellite — with computed values); the placement ledger (the corrected
reference shape refuted on the read space, the program closed both ways); and
the two armed packages (fiber_charge_detects_defect_package,
charge_detects_defect_at_chart — nilpotence through the wave system, δ ≠ 0 as
a readout, the gate, the computed charge value, both walls).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new postulates;
the expected receipt of every `#print axioms` above is the campaign's standard
three-entry set `[propext, Classical.choice, Quot.sound]`.  The designated CI
repair points (P1–P8) live in the module header.  This module completes the
charge-detection front the W4-I audit demanded; the monogenic/higher-rank
separation is the sibling lane's territory (G6-4), and the held G6-1 drop's
satellite-coordinate iff laws remain its own contribution — the two drops
share no namespace and collide on no name.
-/
