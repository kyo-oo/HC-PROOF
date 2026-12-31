/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# W5-B — THE CORPUS CORRECTIONS (AUDIT W4-I REPAIR ORDERS R1 + R3)

**Strike W5-B of the GST Hodge campaign.**  AUDIT-W4-I (§1.1, §2.1(c), §4)
killed two standing corpus claims and issued repair orders.  This module
records both corrections as THEOREMS over landed corpus receipts — zero new
mathematics, zero `sorry`, zero new axioms.  Nothing here edits, weakens, or
reinterprets a landed proof: the corrections are ADDITIVE (this module) plus
docstring stamps in the two audited modules' headers
(`GSTModelWorldClosure.lean`, `GSTArbitraryChargeLayer.lean`).

## R1 — THE `hoff0` REFUTATION, RECORDED (four corpus receipts)

The landed model-world closure (`GSTModelWorldClosure.lean:448-460`) carries
the hypothesis `hoff0` — a cyclic weight-`0` certificate at every off-world —
and its header names that hypothesis the open residue **R-OFF(0)**.  The
residue is not open.  **It is FALSE at every nonempty off-world**, and this
module records the refutation as theorems from exactly four corpus receipts:

1. `RealizedCorrespondenceKrylovCertificate.exists_cycle`
   (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:140-155`) —
   a cyclic certificate forces EVERY rational Hodge class of the weight into
   the cycle-class map's range: `∃ Z, H.cycleClass p Z = alpha`.
2. `mem_weight_zero_fiber` (`GSTWeightZeroGateDischarge.lean:90-95`) — at
   weight `0` the fiber membership hypothesis of receipt 1 is FREE at ANY
   datum (the weight-`0` fiber is all of `H⁰`, through
   `rationalHodgeSubspace_eq_top_of_degree_zero`).
3. `arbitraryFundamentalClass_ne_zero`
   (`GSTG0CArbitraryWorld.lean:219-231`) — `H⁰` of every nonempty honest
   analytification carries the NONZERO fundamental component class
   `arbitraryFundamentalClass V (g0A_analytification_unconditional V)`.
4. `noOrbitLawForZeroCycleClass` (`GSTHodgeProofScope.lean:14-21`) — the
   corpus negative control: a datum with a nonzero Hodge class and the zero
   cycle-class map admits NO single-fold orbit law.

The witness chain is one line: a cyclic `C` at a nonempty off-world `V` gives,
by receipts 1+2, a native cycle `Z` with
`(offWorldDatum V).cycleClass 0 Z = arbitraryFundamentalClass V (g0A V)` — but
the off-world datum's weight-`0` class map is the ZERO map
(`offWorldDatum`, `GSTModelWorldClosure.lean:162-167`, third field
`cycleClass := fun _ => 0`; the datum is its own zero-cycle-class erasure,
`zeroCycleClassData_offWorldDatum` below, by `rfl` — the
`zeroCycleClassData_degenerateFamily` precedent,
`GSTDegenerateFamilyRefutation.lean:132-134`).  Receipt 3 contradicts the
equation.  The orbit law itself dies through receipt 4.

**Consequence, stated once:** the landed `modelWorld_GSTHypothesis` is VACUOUS
at its entire off-world arm — its `hoff0` slot is satisfiable only if every
off-world is empty (`modelWorld_hoff0_refuted_of_nonempty_offWorld`), and the
landed family fails `GSTHypothesis` outright at every nonempty off-world
(`modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld`).  The honest
surviving debts are exactly AUDIT-W4-I §3's three: re-land the off-world arm
with a genuine weight-`0` class map (repair order R2), connectedness of the
honest analytifications at arbitrary off-worlds, and the disconnected-carrier
weight-`0` supply (M4-grade).

## R3 — THE `PositiveWeightChargeCondition` VACUITY STAMP

`PositiveWeightChargeCondition` (`GSTArbitraryChargeLayer.lean:177-182`) is
VACUOUS as stated: its existential is satisfied by the ZERO charge — take the
read space itself as the charge group and `delta := 0`
(`positiveWeightChargeCondition_zero_satisfiable` below, through the
universe-free witness `zero_charge_witness`).  A detection law consuming the
condition without a nonvanishing conjunct detects NOTHING: it is the vanishing
world (`deltaVanish_extract`, `GSTArbitraryChargeLayer.lean:133-139`) in
disguise.

The corrected reference shape — the SAME existential with the nonvanishing
conjunct `delta ≠ 0` IN THE STATEMENT — is
`PositiveWeightChargeConditionNonvanishing` below.  SEAM NOTE (the
charge-detection lane): this module states its own reference shape; the
detection strike's corrected gate must carry a nonvanishing (or
separating-pair) conjunct in whichever name it lands, and any shape difference
against this reference is a documented seam to reconcile at landing — never a
license to consume the vacuous original.  Whether the corrected condition
holds at ANY world is the open Bockstein frontier — NOTHING is claimed here.
Consumers also owe the two standing walls:
`antisymmetry_vs_invariance_tension` (`GSTCancellerAntisymmetry.lean:46-56`
antisymmetric ∧ invariant ⇒ `delta = 0`) and the carry law consumed by
`satellite_charge_vanishes` (`GSTExoticSpaceConstruction.lean:26-35`).

## HONESTY LEDGER

* ZERO `sorry`, ZERO `admit`, ZERO new axioms, ZERO `native_decide`.
* Every receipt consumed is a LANDED corpus theorem, cited at its file:line;
  the two negative controls (`noOrbitLawForZeroCycleClass`,
  `zeroCycleClassData`) are the corpus's own.
* The refutation is a theorem ABOUT the landed family: the landed terminal
  theorem `modelWorld_GSTHypothesis` is untouched (its `hoff0` binder simply
  cannot be instantiated at any nonempty off-world).
* Expected axiom set of every receipt: `[propext, Classical.choice,
  Quot.sound]`.

## CHAIN COMPILE REPAIRS (name resolution only — zero proof edits)

Static analysis of this module's import cone found the never-kernel-verified
wave chain carrying an UNRESOLVABLE identifier: `unitSphereType` is declared
in `namespace GSTSphereUnionComponents` (`GSTSphereUnionComponents.lean:161`,
the file's single namespace block `:76-274`), and the corpus's uniform idiom
for using it bare is `open GSTSphereUnionComponents` (41 kernel-green modules
do exactly this).  Three never-compiled modules used it bare WITHOUT the open:
`GSTFiniteLineShiftSupply.lean:254`, `GSTPerChartCertificate.lean:489-610`,
`GSTModelWorldClosure.lean:276-549` — all in this module's import cone (this
module → `GSTModelWorldClosure` → `GSTPerChartCertificate` →
`GSTFiniteLineShiftSupply`).  This strike adds the one-line
`open GSTSphereUnionComponents` to each of the three (and to this module) —
a name-resolution repair that touches no proof, no statement, and no
definition body; the intended referent is unambiguous (every use is
`singularCohomologyOf (TopCat.of unitSphereType) 2`, and none of the three
files uses any other name from that namespace — collision-checked).  The
kernel verdict on the repaired chain is CI's to give (audit W4-I repair order
R7: push and read the verdict).

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* (P1) `simp only [modelWorldFamily, dif_neg h₁, …, dif_neg h₅]` — the
  landed `dite`-reduction idiom (`GSTModelWorldClosure.lean:497-499` verbatim).
  If the def does not unfold: precede with `unfold modelWorldFamily`, keep the
  `dif_neg` rewrites.
* (P2) `PositiveWeightChargeCondition V p ell` in
  `positiveWeightChargeCondition_zero_satisfiable` is instantiated at the
  universe the zero-charge witness assigns (the read space lives in `Type 0`).
  If the elaborator generalizes the universe instead of assigning it, repair
  by instantiating the def explicitly (`PositiveWeightChargeCondition.{0}`) or
  by carrying the witness through `ULift`; the universe-free content is
  `zero_charge_witness` either way.
* (P3) `rfl` receipts (`zeroCycleClassData_offWorldDatum`, the zero class map,
  the zero charge) ride structure eta + projection-of-literal reduction — the
  kernel-green precedents `zeroCycleClassData_degenerateFamily`
  (`GSTDegenerateFamilyRefutation.lean:132-134`) and
  `weightZeroChargeLayer.hzero` (`GSTArbitraryChargeLayer.lean:153`).
-/

import Mathlib
import GSTModelWorldClosure
import GSTG0CArbitraryWorld
import GSTHodgeProofScope
import GSTWeightZeroGateDischarge
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTClassicalHodgeStage2GSemanticRigidity
import GSTArbitraryChargeLayer

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

universe u

noncomputable section

open scoped Classical
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTSingularCohomologyMaps
open GSTSphereUnionComponents
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTUniversalGenuineClosure
open GSTLiveChartCollapse
open GSTCardinalTernaryGeometryReturn
open GSTFiniteLineOverBase
open GSTFiniteLineChartBasis
open GSTFiniteLineCapacityChart
open GSTFiniteLinePointsGateDischarge
open GSTFiniteLineAnalytification
open GSTFiniteLineHonestHodgeData
open GSTFinitePointWorldCarrier
open GSTFinitePointAnalytification
open GSTFinitePointHodgeData
open GSTFinitePointCapacityAssembly
open GSTTwelvePointWorldCarrier
open GSTTwelvePointHodgeData
open GSTTwelvePointLawLanding
open GSTAmbientProjectiveChartLaw
open GSTPositiveDimensionalLiveCoreKit
open GSTProjectivePointsGate
open GSTQuadricWorld
open GSTLineOneFoldSupply
open GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler
open GSTPerChartCertificate
open GSTHodgeProofSpine
open GSTModelWorldClosure
open GSTG0CArbitraryWorld
open GSTWeightZeroGateDischarge
open GSTClassicalHodgeStage2GSemanticRigidity
open GSTArbitraryChargeLayer

open GSTProjectiveHodgeBigrading
namespace GSTCorpusCorrections

/-! ## §1 R1 — THE ZERO-CLASS-MAP REFUTATION ENGINE (the one-line witness chain) -/

/-- **THE ZERO-CLASS-MAP REFUTATION ENGINE.**  ANY datum whose weight-`0`
cycle-class map vanishes on every codimension-`0` cycle, on ANY carrier
carrying a nonzero degree-`0` class, admits NO cyclic weight-`0` certificate.
The witness chain is one line: cyclicity gives an actual native cycle `Z`
with `H.cycleClass 0 Z = a` (`exists_cycle` — the literal content of the
orbit law), the weight-`0` fiber membership is FREE (`mem_weight_zero_fiber`),
and the vanishing map has no nonzero class in its range. -/
theorem not_cyclicCertificate_of_zero_weightZero_classMap
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h0 : ∀ Z : codimensionCycles V.X 0, H.cycleClass 0 Z = 0)
    (a : RationalSingularCohomology H.analytification 0) (hane : a ≠ 0) :
    ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V H 0, C.IsKrylovCyclic := by
  rintro ⟨C, hcyc⟩
  obtain ⟨Z, hZ⟩ := C.exists_cycle hcyc a (mem_weight_zero_fiber V H a)
  exact hane (hZ.symm.trans (h0 Z))

/-- **THE OFF-WORLD DATUM IS ITS OWN ZERO-CYCLE-CLASS ERASURE.**  Structure
eta + projection-of-literal reduction make this definitional — the
`zeroCycleClassData_degenerateFamily` precedent
(`GSTDegenerateFamilyRefutation.lean:132-134`).  This is the seam in one
line: the landed off-world arm erases exactly the weight-`0` class map. -/
theorem zeroCycleClassData_offWorldDatum (V : SmoothProjectiveComplexScheme) :
    zeroCycleClassData (offWorldDatum V) = offWorldDatum V :=
  rfl

/-- **`hoff0` REFUTED (AUDIT-W4-I REPAIR ORDER R1, VERBATIM SHAPE).**  At every
nonempty off-world the landed off-world datum carries NO cyclic weight-`0`
certificate: its weight-`0` cycle-class map is the zero map (the third field
of `offWorldDatum`, `GSTModelWorldClosure.lean:167`), and the honest
analytification carries the nonzero fundamental component class at every
nonempty carrier (`arbitraryFundamentalClass_ne_zero`). -/
theorem hoff0_refuted (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V (offWorldDatum V) 0,
      C.IsKrylovCyclic :=
  not_cyclicCertificate_of_zero_weightZero_classMap (H := offWorldDatum V) (fun _ => rfl)
    (arbitraryFundamentalClass V (g0A_analytification_unconditional V))
    (arbitraryFundamentalClass_ne_zero V (g0A_analytification_unconditional V) hne)

/-- **THE OFF-WORLD DATUM FAILS THE ORBIT LAW ITSELF** — not merely its
weight-`0` row: the corpus negative control `noOrbitLawForZeroCycleClass`
(`GSTHodgeProofScope.lean:14-21`) applies to it directly, since it is its own
zero-cycle-class erasure (`zeroCycleClassData_offWorldDatum`). -/
theorem offWorldDatum_not_orbitLaw (V : SmoothProjectiveComplexScheme)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ NativeGSTSingleFoldOrbitLaw V (offWorldDatum V) := by
  intro h
  have hlaw : NativeGSTSingleFoldOrbitLaw V (zeroCycleClassData (offWorldDatum V)) := by
    rw [zeroCycleClassData_offWorldDatum V]
    exact h
  exact noOrbitLawForZeroCycleClass (offWorldDatum V) 0
    (arbitraryFundamentalClass V (g0A_analytification_unconditional V))
    (mem_weight_zero_fiber V (offWorldDatum V)
      (arbitraryFundamentalClass V (g0A_analytification_unconditional V)))
    (arbitraryFundamentalClass_ne_zero V (g0A_analytification_unconditional V) hne) hlaw

/-- **THE LANDED FAMILY'S OFF-WORLD WEIGHT-0 ROW IS REFUTED.**  At every
nonempty off-world the model-world family's value IS `offWorldDatum V` (the
dispatch's `dif_neg` cascade — the landed terminal proof's own reduction,
`GSTModelWorldClosure.lean:497-499`), so no cyclic weight-`0` certificate
exists there. -/
theorem modelWorld_offWorldWeightZero_row_refuted (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n) (h₅ : V ≠ quadricWorld m)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V
      (modelWorldFamily M ω n κ m Q V) 0, C.IsKrylovCyclic := by
  have hval : modelWorldFamily M ω n κ m Q V = offWorldDatum V := by
    simp only [modelWorldFamily, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄, dif_neg h₅]
  rw [hval]
  exact hoff0_refuted V hne

/-- **R-OFF(0) IS UNSATISFIABLE FOR THE LANDED FAMILY.**  The hypothesis
`hoff0` of `modelWorld_GSTHypothesis` (`GSTModelWorldClosure.lean:453-460`) is
FALSE as soon as ONE nonempty off-world exists: at that world the demanded
cyclic weight-`0` certificate cannot exist.  The landed terminal theorem is
therefore VACUOUS at every nonempty off-world. -/
theorem modelWorld_hoff0_refuted_of_nonempty_offWorld (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n) (h₅ : V ≠ quadricWorld m)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ (∀ V' : SmoothProjectiveComplexScheme,
      V' ≠ finitePointWorld (M + 1) →
      V' ≠ finiteLineWorld M →
      V' ≠ twelvePointWorld →
      V' ≠ projectiveWorld n →
      V' ≠ quadricWorld m →
      ∃ C : RealizedCorrespondenceKrylovCertificate V'
        (modelWorldFamily M ω n κ m Q V') 0, C.IsKrylovCyclic) := by
  intro hoff0
  exact modelWorld_offWorldWeightZero_row_refuted M ω n κ m Q V
    h₁ h₂ h₃ h₄ h₅ hne (hoff0 V h₁ h₂ h₃ h₄ h₅)

/-- **THE LANDED FAMILY FAILS `GSTHypothesis` AT EVERY NONEMPTY OFF-WORLD.**
The orbit law demands a cyclic certificate at EVERY world and weight; its
weight-`0` row is refuted above.  (No hypothesis of the landed terminal
theorem is silently dropped: the theorem itself is untouched — its `hoff0`
slot simply cannot be instantiated at any nonempty off-world.) -/
theorem modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld (M : ℕ) [NeZero M]
    (ω : singularCohomologyOf (TopCat.of unitSphereType) 2)
    (n : ℕ) (κ : AmbientProjectiveClassFamily n)
    (m : ℕ) [NeZero m] (Q : HodgeBigradedBettiData (quadricWorld m))
    (V : SmoothProjectiveComplexScheme)
    (h₁ : V ≠ finitePointWorld (M + 1)) (h₂ : V ≠ finiteLineWorld M)
    (h₃ : V ≠ twelvePointWorld) (h₄ : V ≠ projectiveWorld n) (h₅ : V ≠ quadricWorld m)
    (hne : Nonempty ↥(g0A_analytification_unconditional V).space) :
    ¬ GSTHypothesis (modelWorldFamily M ω n κ m Q) := by
  intro h
  exact modelWorld_offWorldWeightZero_row_refuted M ω n κ m Q V
    h₁ h₂ h₃ h₄ h₅ hne (h V 0)

/-! ## §2 R3 — THE CHARGE-CONDITION VACUITY STAMPS -/

/-- **THE ZERO-CHARGE WITNESS (universe-free receipt).**  For every world,
every weight, every modulus, the three conjuncts of the positive-weight
charge condition are satisfied by the read space itself carrying the ZERO
charge: the torsion law is the wave-A receipt `readSpace_int_torsion`, the
unchargedness law is `rfl` (the zero homomorphism is definitionally the
constant-`0` map — `AddMonoidHom.zero_apply`), exactly as in the constructed
`weightZeroChargeLayer` (`GSTArbitraryChargeLayer.lean:147-153`). -/
theorem zero_charge_witness (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    ∃ T : Type, ∃ instT : AddCommGroup T,
      ∃ delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T,
        (∀ t : T, (ell : ℤ) • t = 0) ∧
          ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
            delta (GSTArbitraryWorldExactness.red V p ell a) = 0 :=
  ⟨CodimensionPoint V.X p →₀ ZMod ell,
    GSTArbitraryWorldExactness.readSpace_addCommGroup V p ell,
    { toFun := fun _ => 0, map_zero' := rfl, map_add' := fun _ _ => (zero_add _).symm },
    GSTArbitraryWorldExactness.readSpace_int_torsion V p ell,
    fun _ => rfl⟩

/-- **`PositiveWeightChargeCondition` IS VACUOUS (AUDIT-W4-I REPAIR ORDER R3).**
The landed condition (`GSTArbitraryChargeLayer.lean:177-182`) holds at EVERY
world, EVERY weight, EVERY modulus — satisfied by the zero charge on the read
space, or the trivial group at any universe.   The condition isolates NOTHING: a detection law consuming it without a
nonvanishing conjunct detects nothing (the vanishing world
`deltaVanish_extract` in disguise). -/
theorem positiveWeightChargeCondition_zero_satisfiable
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    PositiveWeightChargeCondition.{u} V p ell := by
  let T := ULift.{u} (ZMod 1)
  exact ⟨T, inferInstance, (0 : (CodimensionPoint V.X p →₀ ZMod ell) →+ T),
    fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

/-- **THE CORRECTED REFERENCE SHAPE (the nonvanishing conjunct IN THE
STATEMENT).**  The same existential as `PositiveWeightChargeCondition`, with
the one conjunct the audit demands added: the charge is NOT the zero charge.
This is the reference shape for the charge-detection lane (seam note in the
module header); whether it holds at ANY world is the open Bockstein frontier —
nothing is claimed here. -/
def PositiveWeightChargeConditionNonvanishing
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ) : Prop :=
  ∃ T : Type u, ∃ instT : AddCommGroup T,
    ∃ delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T,
      (∀ t : T, (ell : ℤ) • t = 0) ∧
        (∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
          delta (GSTArbitraryWorldExactness.red V p ell a) = 0) ∧
        delta ≠ 0

/-- **THE CORRECTED CONDITION STRENGTHENS THE ORIGINAL.**  Dropping the
nonvanishing conjunct recovers `PositiveWeightChargeCondition` — so every
consumer of the original can consume the corrected condition unchanged, while
the converse direction is exactly the open Bockstein content the original
condition conflates with triviality. -/
theorem positiveWeightChargeConditionNonvanishing_implies
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (h : PositiveWeightChargeConditionNonvanishing.{u} V p ell) :
    PositiveWeightChargeCondition.{u} V p ell := by
  obtain ⟨T, instT, delta, hT, hzero, -⟩ := h
  exact ⟨T, instT, delta, hT, hzero⟩

/-- **A CORRECTED-CONDITION WITNESS IS A NONZERO CHARGE.**  The projection of
the corrected condition onto its charge content: the vacuity route of the
original condition (the zero charge) is closed in the corrected statement. -/
theorem charge_of_nonvanishing_ne_zero
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (h : PositiveWeightChargeConditionNonvanishing.{u} V p ell) :
    ∃ T : Type u, ∃ instT : AddCommGroup T,
      ∃ delta : (CodimensionPoint V.X p →₀ ZMod ell) →+ T,
        (∀ t : T, (ell : ℤ) • t = 0) ∧ delta ≠ 0 := by
  obtain ⟨T, instT, delta, hT, -, hne⟩ := h
  exact ⟨T, instT, delta, hT, hne⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check @GSTCorpusCorrections.not_cyclicCertificate_of_zero_weightZero_classMap
#check @GSTCorpusCorrections.zeroCycleClassData_offWorldDatum
#check @GSTCorpusCorrections.hoff0_refuted
#check @GSTCorpusCorrections.offWorldDatum_not_orbitLaw
#check @GSTCorpusCorrections.modelWorld_offWorldWeightZero_row_refuted
#check @GSTCorpusCorrections.modelWorld_hoff0_refuted_of_nonempty_offWorld
#check @GSTCorpusCorrections.modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld
#check @GSTCorpusCorrections.zero_charge_witness
#check @GSTCorpusCorrections.positiveWeightChargeCondition_zero_satisfiable
#check @GSTCorpusCorrections.PositiveWeightChargeConditionNonvanishing
#check @GSTCorpusCorrections.positiveWeightChargeConditionNonvanishing_implies
#check @GSTCorpusCorrections.charge_of_nonvanishing_ne_zero

#print axioms not_cyclicCertificate_of_zero_weightZero_classMap
#print axioms zeroCycleClassData_offWorldDatum
#print axioms hoff0_refuted
#print axioms offWorldDatum_not_orbitLaw
#print axioms modelWorld_offWorldWeightZero_row_refuted
#print axioms modelWorld_hoff0_refuted_of_nonempty_offWorld
#print axioms modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld
#print axioms zero_charge_witness
#print axioms positiveWeightChargeCondition_zero_satisfiable
#print axioms positiveWeightChargeConditionNonvanishing_implies
#print axioms charge_of_nonvanishing_ne_zero

end GSTCorpusCorrections

end -- noncomputable section

/-
MODULE STATUS (Strike W5-B — the corpus corrections, audit W4-I R1 + R3).

Delivered: the zero-class-map refutation engine (the one-line witness chain
`exists_cycle` + `mem_weight_zero_fiber` + the vanishing map), the R1 record
(`hoff0_refuted` at the landed off-world datum, `offWorldDatum_not_orbitLaw`
through the corpus negative control, the family-level refutations
`modelWorld_hoff0_refuted_of_nonempty_offWorld` and
`modelWorldFamily_not_GSTHypothesis_of_nonempty_offWorld`), and the R3 stamps
(`zero_charge_witness`, `positiveWeightChargeCondition_zero_satisfiable`, the
corrected reference shape `PositiveWeightChargeConditionNonvanishing` with its
strengthening and projection receipts).  ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms; the expected receipt of every
`#print axioms` above is the campaign's standard three-entry set `[propext,
Classical.choice, Quot.sound]`.  The docstring stamps in
`GSTModelWorldClosure.lean` and `GSTArbitraryChargeLayer.lean` point here;
both stamp edits are docstring-only and touch no proof.  The chain compile
repairs (the one-line `open GSTSphereUnionComponents` in
`GSTFiniteLineShiftSupply.lean`, `GSTPerChartCertificate.lean`,
`GSTModelWorldClosure.lean`, and this module) are name-resolution only —
the header's CHAIN COMPILE REPAIRS section is the record.
-/
