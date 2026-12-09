/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTDegenerateFamilyRefutation
import GSTHypothesisBBHSAssembler
import GSTOrbitTrapFirewall
import GSTCrossWorldCertificateTransfer

/-!
# GST UNIVERSAL CLOSURE (Wave 4, task 5-a)

The closure picture of the GST Universal Hypothesis campaign in ONE module.
The question the directive asked — is `∀ data, GSTHypothesis data` true? — is
resolved as follows, with every leg a one-application composition of the
CI-green Wave-3 modules (no new mathematics, no new sources, no laundering):

## §1 REFUTATION. The literal forall-data universal is FALSE in-model.
`GSTDegenerateFamilyRefutation.not_GSTHypothesis_degenerateFamily` exhibits a
total degenerate family (discrete analytification + `stashBigrading` + zero
cycle-class map) failing the law at `twelvePointWorld`, weight 0, through the
nonzero augmentation class. One application yields
`not_forall_data_GSTHypothesis : ¬ ∀ data : HodgeDataFamily, GSTHypothesis data`.
The provable universal target must quantify over an independently justified
canonical family (`G0` of the target contract), never over arbitrary data.

## §2 UNCONDITIONAL PAYLOAD. The law still carries the Hodge conclusion for
every family it holds for: `hodgeConclusion_of_GSTHypothesis` (the spine's
`closeFamily`) — every rational Hodge class of every world is the class of an
actual native cycle and a finite rational combination of point-cycle classes.
`hodgeConclusion_iff_bigradedBetti` records that the two conclusion halves are
exactly the Stage-2G bigraded Betti–Hodge statement (BBHS).

## §3 THE HONEST CLOSURE. Modulo the realized-letter operator supply (the
exact hypothesis configuration of the Wave-3 BBHS assembler), the law IS the
Hodge statement: `universal_GSTHypothesis_iff` states
`GSTHypothesis data ↔ BigradedBettiHodgeFamily data` under
`RealizedLetterSupply data` — the ⟸ half is the assembler, the ⟹ half is the
spine's `stage2G_of_GST`. `universal_GSTHypothesis_iff_hodge_conjecture` gives
the same equivalence in the literal elementwise rational-Hodge-conjecture
wording (`EveryHodgeClassIsRationalAlgebraic`). The supply is NOT free: per the
orbit-trap verdict, it is the source-population frontier.

## §4 THE ORBIT TRAP. The supply secretly contains the Hodge statement:
`exists_cycle_of_letter_supply_and_seed` composes the Wave-3 orbit-trap
firewall with the certificate-extraction pattern — a full realized letter span
plus ONE algebraic seed (the first vector of a finite fiber basis being a cycle
class) already gives every rational Hodge class of that weight an actual
native cycle representative. The BBHS premise of the assembler is exactly this
seed, so at live weights the two premises are one frontier.

## §5 THE CHART-LEVEL FREE TERRITORY. On every chart whose rational Hodge
fiber is empty (`= ⊥`) or subsingleton, and on every chart monogenic by the
cycle class of one genuine algebraic cycle, the law is FREE — the certificate
is the empty correspondence word with the (zero or generating) seed, and
cyclicity is the spanning fact. `chart_level_free_territory` packages the
per-case discharges and the per-family world law in one structured
conjunction. These bodies are verbatim mirrors of the kernel-checked
`GSTNativeSingleFoldOrbitLawLanding` discharges, restated here because that
module imports `GSTHypothesisSpanningCompilerFace`, which is banned from the
active import cone (the assembler set this precedent with
`exists_cyclic_certificate_of_subsingleton_fiber`). The empty-VARIETY case
(WAVE2 §D3) reduces to the dead-chart case but still needs the uncommitted
empty-space cohomology step (`Subsingleton (RationalSingularCohomology A n)`
for an empty analytification) and is therefore NOT claimed here.

## §6 THE CROSS-WORLD CLOSURE. The Wave-3 cross-world certificate transfer,
composed with the law: `hodgeAtWeight_of_GSTHypothesis_at_middle_world` — a
family satisfying `GSTHypothesis` realizes the Hodge statement on EVERY world
that appears as the exceptional center of a rational blowup host stabilized to
a middle world of that family. One cyclic certificate on the stabilized middle
world (which the law supplies) gives every rational `(p,p)` Hodge class of the
center an actual native codimension-p cycle.

## §7 THE VERDICT. `the_closure_verdict` — the four legs (refutation,
unconditional payload, honest closure modulo supply, free territory) as one
theorem.

Honesty ledger: every statement is proved unconditionally; no `sorry`, no new
axioms, no `native_decide`. The GitHub CI lane owns the kernel check. The
module must be registered as a NEW ROOT of `GSTHodgeProofSpineLib` (it imports
`GSTDegenerateFamilyRefutation`, whose cone contains the fixed-model
twelve-point modules, so it can never be a lane entry — roots are not in any
lane closure; see the footer).
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeExactClayStatement
open GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTHodgeSingleHypothesisConditional
open GSTHodgeProofSpine
open GSTUniversalChowRetractToTarget

namespace GSTUniversalClosure

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-! ## §1 The refutation of the forall-data universal -/

/-- **THE FORALL-DATA UNIVERSAL IS FALSE.**  One application of the Wave-3
degenerate-family refutation: the total degenerate family (discrete topology +
stash bigrading + zero cycle-class map) fails the single-fold orbit law at the
twelve-point world, so the literal `∀ data, GSTHypothesis data` cannot hold.
The provable universal target must quantify over an independently justified
canonical family. -/
theorem not_forall_data_GSTHypothesis :
    ¬ ∀ data : HodgeDataFamily, GSTHypothesis data :=
  fun hall => GSTDegenerateFamilyRefutation.not_GSTHypothesis_degenerateFamily
    (hall GSTDegenerateFamilyRefutation.degenerateFamily)

#print axioms not_forall_data_GSTHypothesis

/-! ## §2 The unconditional payload -/

/-- **THE LAW CARRIES THE HODGE CONCLUSION** (the spine's `closeFamily`,
re-exposed as the closure picture's payload leg): for every family satisfying
`GSTHypothesis`, every rational Hodge class of every world is the class of an
actual native codimension-p cycle and a finite rational combination of genuine
point-cycle classes. -/
theorem hodgeConclusion_of_GSTHypothesis (data : HodgeDataFamily)
    (h : GSTHypothesis data) :
    HodgeConclusion data :=
  GSTHodgeProofSpine.closeFamily data h

#print axioms hodgeConclusion_of_GSTHypothesis

/-- **THE TWO PAYLOAD HALVES ARE EXACTLY BBHS.**  The Hodge conclusion of a
family (rational algebraicity + finite rational combination, at every world)
is equivalent to the Stage-2G bigraded Betti–Hodge statement for the family —
the Clay-style normal form (`everyHodgeClassIsRationalAlgebraic_iff_stage2G`,
`rationalAlgebraic_iff_finiteRationalCombination`). -/
theorem hodgeConclusion_iff_bigradedBetti (data : HodgeDataFamily) :
    HodgeConclusion data ↔
      ∀ V : SmoothProjectiveComplexScheme, BigradedBettiHodgeStatement V (data V) := by
  constructor
  · intro h V
    exact (everyHodgeClassIsRationalAlgebraic_iff_stage2G (data V)).mp (h V).1
  · intro hbbh V
    have hRA : EveryHodgeClassIsRationalAlgebraic (data V) :=
      (everyHodgeClassIsRationalAlgebraic_iff_stage2G (data V)).mpr (hbbh V)
    exact ⟨hRA, (rationalAlgebraic_iff_finiteRationalCombination (data V)).mp hRA⟩

#print axioms hodgeConclusion_iff_bigradedBetti

/-! ## §3 The honest closure modulo the operator supply -/

/-- The per-family Stage-2G bigraded Betti–Hodge statement (BBHS): every
rational Hodge class of every world of the family is the class of an actual
native cycle. -/
def BigradedBettiHodgeFamily (data : HodgeDataFamily) : Prop :=
  ∀ V : SmoothProjectiveComplexScheme, BigradedBettiHodgeStatement V (data V)

/-- The per-family realized-letter operator supply — the exact hypothesis
configuration of the Wave-3 BBHS assembler: at every chart `(V, p)` the
rational Hodge fiber is either dead (subsingleton), or live with a finite
fiber basis and a Hodge-compatible realized-letter family whose cohomological
operators span the whole endomorphism algebra of the fiber. -/
def RealizedLetterSupply (data : HodgeDataFamily) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
    Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
    ∃ (d : ℕ)
      (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V (data V) p))
      (ι : Type)
      (R : ι → RealizedFiniteClosedCorrespondence V (data V) p)
      (hR : ∀ i, (R i).HodgeCompatible),
    Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤

/-- **THE ⟹ HALF (the spine's `stage2G_of_GST`).**  The law implies the
bigraded Betti–Hodge statement for the family, unconditionally. -/
theorem bigradedBettiHodge_of_GSTHypothesis (data : HodgeDataFamily)
    (h : GSTHypothesis data) :
    BigradedBettiHodgeFamily data :=
  GSTHodgeProofSpine.stage2G_of_GST data h

/-- **THE ⟸ HALF (the Wave-3 BBHS assembler).**  The bigraded Betti–Hodge
statement for the family, together with the realized-letter operator supply,
assembles the full `GSTHypothesis` — one genuine realized correspondence word
with a cyclic Krylov orbit at every weight of every world. -/
theorem GSTHypothesis_of_bigradedBetti_and_letter_supply
    (data : HodgeDataFamily)
    (hbbh : BigradedBettiHodgeFamily data)
    (hsupply : RealizedLetterSupply data) :
    GSTHypothesis data :=
  GSTHypothesisBBHSAssembler.GSTHypothesis_of_bigradedBetti_and_letter_supply
    data hbbh hsupply

/-- **THE HONEST CLOSURE.**  For a family carrying the realized-letter
operator supply, `GSTHypothesis data` is EQUIVALENT to the bigraded Betti–Hodge
statement for that family.  Both directions are the certified green pieces
(the assembler ⟸, the spine's `stage2G_of_GST` ⟹); the supply hypothesis is
exactly the frontier that cannot be discharged (per the orbit-trap verdict it
is the source-population/operator-supply content, equivalent in strength to
the Hodge statement it silently contains).  This is the provable form of the
acceptance contract's equivalence — never a fake unconditional iff. -/
theorem universal_GSTHypothesis_iff (data : HodgeDataFamily)
    (hsupply : RealizedLetterSupply data) :
    GSTHypothesis data ↔ BigradedBettiHodgeFamily data :=
  ⟨bigradedBettiHodge_of_GSTHypothesis data,
   fun hbbh => GSTHypothesis_of_bigradedBetti_and_letter_supply data hbbh hsupply⟩

/-- **THE HONEST CLOSURE, HODGE-CONJECTURE WORDING.**  Modulo the operator
supply, `GSTHypothesis data` is equivalent to the literal elementwise rational
Hodge conjecture for the family: every rational `(p,p)` class of every world
is the cycle class of an actual native codimension-p cycle. -/
theorem universal_GSTHypothesis_iff_hodge_conjecture (data : HodgeDataFamily)
    (hsupply : RealizedLetterSupply data) :
    GSTHypothesis data ↔
      ∀ V : SmoothProjectiveComplexScheme,
        EveryHodgeClassIsRationalAlgebraic (data V) := by
  rw [universal_GSTHypothesis_iff data hsupply]
  constructor
  · intro hbbh V
    exact (everyHodgeClassIsRationalAlgebraic_iff_stage2G (data V)).mpr (hbbh V)
  · intro hHC V
    exact (everyHodgeClassIsRationalAlgebraic_iff_stage2G (data V)).mp (hHC V)

#print axioms bigradedBettiHodge_of_GSTHypothesis
#print axioms GSTHypothesis_of_bigradedBetti_and_letter_supply
#print axioms universal_GSTHypothesis_iff
#print axioms universal_GSTHypothesis_iff_hodge_conjecture

/-! ## §4 The orbit trap: the supply secretly contains the Hodge statement -/

/-- **ORBIT-TRAP DISCHARGE AT A LIVE CHART.**  A full realized letter span
(the live branch of the operator supply) together with ONE algebraic seed —
a finite fiber basis whose first vector is the cycle class of a genuine native
cycle — already gives every rational Hodge class of that weight an actual
native cycle representative.  The seed hypothesis is exactly the BBHS content
the assembler consumes at that chart, so the two mathematical premises of the
⟸ half are one frontier: the supply plus a single seed IS the Hodge statement.
Proof: the Wave-3 orbit-trap firewall gives `AlgebraicHodgeSubspace = ⊤`, and
the certificate-extraction pattern (`exists_cycle` of the Krylov finale)
converts it to elementwise cycle representatives. -/
theorem exists_cycle_of_letter_supply_and_seed
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : b 0 = ⟨H.cycleClass p Z, hZ⟩)
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hfull : Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤)
    (alpha : RationalSingularCohomology H.analytification (2 * p))
    (halpha : alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    ∃ Z' : codimensionCycles V.X p, H.cycleClass p Z' = alpha := by
  have hW : AlgebraicHodgeSubspace V H p = ⊤ :=
    GSTOrbitTrapFirewall.fiber_eq_algebraic_of_full_realized_span_of_basis_seed
      R hR hfull Z hZ d b hseed
  have ha : (⟨alpha, halpha⟩ : ClassicalHodgeFiber V H p) ∈
      AlgebraicHodgeSubspace V H p := by
    rw [hW]
    trivial
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at ha
  rcases ha with ⟨Z', hZ'⟩
  exact ⟨Z', hZ'⟩

#print axioms exists_cycle_of_letter_supply_and_seed

/-! ## §5 The chart-level free territory

Restatements of the kernel-checked `GSTNativeSingleFoldOrbitLawLanding`
discharges (that module imports `GSTHypothesisSpanningCompilerFace`, banned
from the active import cone, so the bodies are mirrored here over active-cone
pieces, exactly as the BBHS assembler did with
`exists_cyclic_certificate_of_subsingleton_fiber`). -/

/-- A rational Hodge fiber equal to `⊥` is a subsingleton (the kernel-proven
pattern of `GSTNativeSingleFoldOrbitLawLanding.subsingleton_hodgeFiber_of_eq_bot`). -/
theorem subsingleton_hodgeFiber_of_eq_bot
    (hbot : rationalHodgeSubspace (H.hodgeBigrading p) = ⊥) :
    Subsingleton (ClassicalHodgeFiber V H p) := by
  constructor
  intro x y
  have hx :
      (x : RationalSingularCohomology H.analytification (2 * p)) = 0 := by
    apply (Submodule.mem_bot (R := ℚ)).mp
    rw [← hbot]
    exact x.2
  have hy :
      (y : RationalSingularCohomology H.analytification (2 * p)) = 0 := by
    apply (Submodule.mem_bot (R := ℚ)).mp
    rw [← hbot]
    exact y.2
  exact Subtype.ext (by rw [hx, hy])

/-- **CYCLICITY IS FREE AT A DEAD (SUBSINGLETON) CHART** (the Wave-3
assembler's `exists_cyclic_certificate_of_subsingleton_fiber`, re-exposed). -/
theorem exists_cyclic_certificate_of_subsingleton_chart
    (hsub : Subsingleton (ClassicalHodgeFiber V H p)) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic :=
  GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber hsub

/-- **CYCLICITY IS FREE AT AN EMPTY CHART** (fiber `= ⊥`): the empty fiber is
dead, and dead charts are free. -/
theorem exists_cyclic_certificate_of_empty_fiber_chart
    (hbot : rationalHodgeSubspace (H.hodgeBigrading p) = ⊥) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic :=
  exists_cyclic_certificate_of_subsingleton_chart (subsingleton_hodgeFiber_of_eq_bot hbot)

/-- **THE EMPTY-WORD SEED CERTIFICATE.**  The empty correspondence word `[]`
(a genuine `RealizedCorrespondenceWord` whose operator is zero) with an
ARBITRARY genuine algebraic seed cycle — the monogenic-chart certificate
(the `emptyWordKrylovCertificate` pattern of
`GSTNativeSingleFoldOrbitLawLanding`). -/
noncomputable def emptyWordSeedCertificate
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    RealizedCorrespondenceKrylovCertificate V H p where
  word := []
  word_hodge := by
    intro alpha
    have hz :
        (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator
          (alpha : RationalSingularCohomology H.analytification (2 * p)) = 0 := by
      simp [realizedWordPair, CycleClassOperatorPair.zero]
    rw [hz]
    exact Submodule.zero_mem _
  seedCycle := Z
  seed_hodge := hZ

/-- The seed of the empty-word certificate is the class of the chosen cycle,
by reflexivity (`hodgeOrbit 0` is the seed by definition). -/
theorem emptyWordSeedCertificate_hodgeOrbit_zero
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    (emptyWordSeedCertificate Z hZ).hodgeOrbit 0
      = ⟨H.cycleClass p Z, hZ⟩ :=
  rfl

/-- **CYCLICITY AT A MONOGENIC CHART.**  If every element of the rational
Hodge fiber is a rational multiple of the certificate's seed, the certificate
is Krylov-cyclic: the orbit already contains the generator and spans close
under rational multiples. -/
theorem isKrylovCyclic_of_monogenic
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (hgen : ∀ x : ClassicalHodgeFiber V H p,
      ∃ r : ℚ, x = r • C.hodgeOrbit 0) :
    C.IsKrylovCyclic := by
  apply top_unique
  intro x _
  obtain ⟨r, hr⟩ := hgen x
  rw [hr]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self 0))

/-- **CYCLICITY IS FREE AT A MONOGENIC CHART.**  If the rational Hodge fiber
is generated, as a submodule, by the cycle class of ONE genuine algebraic
cycle, the empty word with that cycle as the seed is a cyclic certificate. -/
theorem exists_cyclic_certificate_of_monogenic_chart
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hmono : ∀ x : RationalSingularCohomology H.analytification (2 * p),
      x ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ r : ℚ, x = r • H.cycleClass p Z) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  refine ⟨emptyWordSeedCertificate Z hZ, isKrylovCyclic_of_monogenic _ ?_⟩
  intro x
  obtain ⟨r, hr⟩ := hmono x.1 x.2
  refine ⟨r, ?_⟩
  rw [emptyWordSeedCertificate_hodgeOrbit_zero Z hZ]
  exact Subtype.ext hr

/-- **THE LAW IS FREE ON DEAD-OR-MONOGENIC WORLDS** (the
`GSTNativeSingleFoldOrbitLawLanding` discharge, mirrored verbatim): if every
weight of the datum is either dead (a subsingleton rational Hodge fiber) or
monogenic by the cycle class of ONE genuine algebraic cycle, the single-fold
orbit law holds — unconditionally. -/
theorem native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights
    (h : ∀ q : Nat,
      Subsingleton (ClassicalHodgeFiber V H q) ∨
      ∃ Z : codimensionCycles V.X q,
        H.cycleClass q Z ∈ rationalHodgeSubspace (H.hodgeBigrading q) ∧
        ∀ x : RationalSingularCohomology H.analytification (2 * q),
          x ∈ rationalHodgeSubspace (H.hodgeBigrading q) →
          ∃ r : ℚ, x = r • H.cycleClass q Z) :
    NativeGSTSingleFoldOrbitLaw V H := by
  intro q
  rcases h q with hsub | ⟨Z, hZ, hmono⟩
  · exact exists_cyclic_certificate_of_subsingleton_chart hsub
  · exact exists_cyclic_certificate_of_monogenic_chart Z hZ hmono

/-- **THE LAW IS FREE ON ALL-SUBSINGLETON WORLDS** — the special case where
every weight is dead. -/
theorem native_GST_single_fold_orbit_law_of_subsingleton_weights
    (hsub : ∀ q : Nat, Subsingleton (ClassicalHodgeFiber V H q)) :
    NativeGSTSingleFoldOrbitLaw V H :=
  native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights
    (fun q => Or.inl (hsub q))

/-- **THE FREE TERRITORY, PER FAMILY.**  For EVERY family, at EVERY world
whose charts are all dead or monogenic (a hypothesis concerning only the
datum `data V` at that world), the single-fold orbit law holds at that world. -/
theorem native_GST_law_of_dead_or_monogenic_world_for_family
    (data : HodgeDataFamily) (V : SmoothProjectiveComplexScheme)
    (h : ∀ q : Nat,
      Subsingleton (ClassicalHodgeFiber V (data V) q) ∨
      ∃ Z : codimensionCycles V.X q,
        (data V).cycleClass q Z ∈ rationalHodgeSubspace ((data V).hodgeBigrading q) ∧
        ∀ x : RationalSingularCohomology (data V).analytification (2 * q),
          x ∈ rationalHodgeSubspace ((data V).hodgeBigrading q) →
          ∃ r : ℚ, x = r • (data V).cycleClass q Z) :
    NativeGSTSingleFoldOrbitLaw V (data V) :=
  native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights h

/-- **THE CHART-LEVEL UNIVERSAL FREE TERRITORY**, packaged as one structured
conjunction citing the per-case discharges: on every chart that is empty
(fiber `= ⊥`), subsingleton (dead), or monogenic by the cycle class of one
genuine algebraic cycle, the law is FREE — for every family, since the
hypotheses of the world-level legs concern only the datum `data V`. -/
theorem chart_level_free_territory :
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V H p) →
        ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∧
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ),
      rationalHodgeSubspace (H.hodgeBigrading p) = ⊥ →
        ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∧
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
        (Z : codimensionCycles V.X p),
      H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      (∀ x : RationalSingularCohomology H.analytification (2 * p),
        x ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
        ∃ r : ℚ, x = r • H.cycleClass p Z) →
      ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ∧
    (∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V),
      (∀ q : Nat,
        Subsingleton (ClassicalHodgeFiber V H q) ∨
        ∃ Z : codimensionCycles V.X q,
          H.cycleClass q Z ∈ rationalHodgeSubspace (H.hodgeBigrading q) ∧
          ∀ x : RationalSingularCohomology H.analytification (2 * q),
            x ∈ rationalHodgeSubspace (H.hodgeBigrading q) →
            ∃ r : ℚ, x = r • H.cycleClass q Z) →
      NativeGSTSingleFoldOrbitLaw V H) ∧
    (∀ (data : HodgeDataFamily) (V : SmoothProjectiveComplexScheme),
      (∀ q : Nat,
        Subsingleton (ClassicalHodgeFiber V (data V) q) ∨
        ∃ Z : codimensionCycles V.X q,
          (data V).cycleClass q Z ∈ rationalHodgeSubspace ((data V).hodgeBigrading q) ∧
          ∀ x : RationalSingularCohomology (data V).analytification (2 * q),
            x ∈ rationalHodgeSubspace ((data V).hodgeBigrading q) →
            ∃ r : ℚ, x = r • (data V).cycleClass q Z) →
      NativeGSTSingleFoldOrbitLaw V (data V)) :=
  ⟨fun _ _ _ hsub => exists_cyclic_certificate_of_subsingleton_chart hsub,
   fun _ _ _ hbot => exists_cyclic_certificate_of_empty_fiber_chart hbot,
   fun _ _ _ Z hZ hmono => exists_cyclic_certificate_of_monogenic_chart Z hZ hmono,
   fun _ _ h => native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights h,
   fun data V h => native_GST_law_of_dead_or_monogenic_world_for_family data V h⟩

#print axioms subsingleton_hodgeFiber_of_eq_bot
#print axioms exists_cyclic_certificate_of_subsingleton_chart
#print axioms exists_cyclic_certificate_of_empty_fiber_chart
#print axioms emptyWordSeedCertificate_hodgeOrbit_zero
#print axioms isKrylovCyclic_of_monogenic
#print axioms exists_cyclic_certificate_of_monogenic_chart
#print axioms native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights
#print axioms native_GST_single_fold_orbit_law_of_subsingleton_weights
#print axioms native_GST_law_of_dead_or_monogenic_world_for_family
#print axioms chart_level_free_territory

/-! ## §6 The cross-world closure -/

variable {X Y M : SmoothProjectiveComplexScheme}
variable {HX : HodgeBigradedBettiData X} {HY : HodgeBigradedBettiData Y}
variable {HM : HodgeBigradedBettiData M} {r : ℕ}

/-- **CROSS-WORLD PAYLOAD FROM THE LAW AT A MIDDLE WORLD.**  If the
single-fold orbit law holds on the stabilized rational middle world `M`, then
every rational `(p,p)` Hodge class of the arbitrary smooth projective center
`X` is the class of an actual native codimension-p cycle on `X`.  The law
supplies the Krylov-cyclic certificate in the middle weight that the Wave-3
cross-world transfer (`hodgeAtWeight_of_middle_cyclic_certificate`) consumes;
no algebraicity on `X` is ever a premise. -/
theorem hodgeAtWeight_of_chart_law_at_middle_world
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p + 1) r)
    (hlaw : NativeGSTSingleFoldOrbitLaw M HM)
    (alpha : RationalSingularCohomology HX.analytification (2 * p))
    (halpha : alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p)) :
    ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha := by
  obtain ⟨C, hCyc⟩ := hlaw (p + 1 + r)
  exact GSTCrossWorldCertificateTransfer.hodgeAtWeight_of_middle_cyclic_certificate
    E S C hCyc alpha halpha

/-- **CROSS-WORLD CLOSURE OF THE FAMILY LAW.**  A family satisfying
`GSTHypothesis` realizes the Hodge statement on EVERY world that appears as
the exceptional center of a rational blowup host stabilized to a middle world
of the same family: the law at `M = data`-middle world transports every
rational `(p,p)` Hodge class of the center `X` to an actual native cycle. -/
theorem hodgeAtWeight_of_GSTHypothesis_at_middle_world
    (data : HodgeDataFamily)
    (h : GSTHypothesis data)
    (E : SchemeExceptionalCenterRetract X Y (data X) (data Y) p)
    (S : SchemeProjectiveMiddleStabilization Y M (data Y) (data M) (p + 1) r)
    (alpha : RationalSingularCohomology (data X).analytification (2 * p))
    (halpha : alpha ∈ rationalHodgeSubspace ((data X).hodgeBigrading p)) :
    ∃ Z : codimensionCycles X.X p, (data X).cycleClass p Z = alpha :=
  hodgeAtWeight_of_chart_law_at_middle_world E S (h M) alpha halpha

#print axioms hodgeAtWeight_of_chart_law_at_middle_world
#print axioms hodgeAtWeight_of_GSTHypothesis_at_middle_world

/-! ## §7 The verdict -/

/-- **THE CLOSURE VERDICT, ONE THEOREM.**  The four legs of the campaign's
resolution: (1) the literal forall-data universal is FALSE; (2) the law
unconditionally carries the Hodge conclusion; (3) modulo the realized-letter
operator supply, the law is EQUIVALENT to the bigraded Betti–Hodge statement
and to the elementwise rational Hodge conjecture for the family; (4) the law
is FREE on every family world all of whose charts are dead or monogenic. -/
theorem the_closure_verdict :
    (¬ ∀ data : HodgeDataFamily, GSTHypothesis data) ∧
    (∀ data : HodgeDataFamily, GSTHypothesis data → HodgeConclusion data) ∧
    (∀ data : HodgeDataFamily, RealizedLetterSupply data →
      (GSTHypothesis data ↔ BigradedBettiHodgeFamily data)) ∧
    (∀ data : HodgeDataFamily, RealizedLetterSupply data →
      (GSTHypothesis data ↔
        ∀ V : SmoothProjectiveComplexScheme,
          EveryHodgeClassIsRationalAlgebraic (data V))) ∧
    (∀ (data : HodgeDataFamily) (V : SmoothProjectiveComplexScheme),
      (∀ q : Nat,
        Subsingleton (ClassicalHodgeFiber V (data V) q) ∨
        ∃ Z : codimensionCycles V.X q,
          (data V).cycleClass q Z ∈ rationalHodgeSubspace ((data V).hodgeBigrading q) ∧
          ∀ x : RationalSingularCohomology (data V).analytification (2 * q),
            x ∈ rationalHodgeSubspace ((data V).hodgeBigrading q) →
            ∃ r : ℚ, x = r • (data V).cycleClass q Z) →
      NativeGSTSingleFoldOrbitLaw V (data V)) :=
  ⟨not_forall_data_GSTHypothesis,
   fun data => hodgeConclusion_of_GSTHypothesis data,
   fun data => universal_GSTHypothesis_iff data,
   fun data => universal_GSTHypothesis_iff_hodge_conjecture data,
   fun data V => native_GST_law_of_dead_or_monogenic_world_for_family data V⟩

#print axioms the_closure_verdict

/-! ## Receipts -/

#check not_forall_data_GSTHypothesis
#check hodgeConclusion_of_GSTHypothesis
#check universal_GSTHypothesis_iff
#check universal_GSTHypothesis_iff_hodge_conjecture
#check exists_cycle_of_letter_supply_and_seed
#check chart_level_free_territory
#check hodgeAtWeight_of_GSTHypothesis_at_middle_world
#check the_closure_verdict

#print axioms emptyWordSeedCertificate

end GSTUniversalClosure

end -- noncomputable section

/-!
DRAFT STATUS: WAVE 4 FILE (task 5-a, the CLOSURE verdict module).  Staged at
campaign/wave4/ — NOT yet a repo root.  REGISTRATION NOTE for the push
protocol (WAVE2 §P): this module imports `GSTDegenerateFamilyRefutation`,
whose transitive cone contains the fixed-model twelve-point modules, so it
MUST be registered as a NEW ROOT of `GSTHodgeProofSpineLib` (append
"GSTUniversalClosure" to the roots list at lakefile.toml:2137-2139) and can
NEVER be a lane entry (roots are not in any lane closure); regenerate the
module inventory (import-map.py) before push.  Every proof step is either a
one-application composition of the four CI-green Wave-3 modules or a verbatim
mirror of a kernel-checked `GSTNativeSingleFoldOrbitLawLanding` /
`GSTHodgeTriangularDischarge` pattern; the only locally-built object is the
`emptyWordSeedCertificate` (empty word + arbitrary seed), whose body is the
`zeroWordCertificate` field pattern verbatim.  Zero `sorry`/`axiom`/
`native_decide`; the GitHub CI lane owns the kernel check.
-/
