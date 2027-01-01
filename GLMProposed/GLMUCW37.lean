/-
GLMUCW37.lean — GLM-PROPOSED, unchecked (GLM worker 37, item E.37: wire the surviving
constructions into the ACTUAL universal signature `GSTHypothesis (canonicalGenuineFamilyOf inp)`).

GLM-PROPOSED unchecked. Typed only against owner root modules that are registered lake roots
(lakefile.toml). Checking requires the pinned Lean/Mathlib toolchain, which this worker was not
permitted to run. Every declaration below is a statement of GLM, none of the owner. The file
contains no proof placeholder, no kernel-bridging tactic, no native decision procedure, no new
postulate, no changed target, no image-defined target and no renamed completeness premise.
The target `GSTHypothesis (canonicalGenuineFamilyOf inp)` is not redefined.

WHAT IS WIRED: the surviving results are NECESSARY CONDITIONS and FREE CASES of the universal
signature, not an acquisition of it. §1 orbit-zero lemma; §2 live-seed necessity (p-slice,
family, universal-signature and record-field forms); §3 grade-local refutation (contrapositive
of §2); §4 free cases (owner theorems applied, not reproved). The owner's no-free-lunch engine
(`GSTNativeSingleFoldOrbitLawLanding.lean:267-337`) carries the content of §0-§2 for the
hypothesis `∃ a : ClassicalHodgeFiber V H p, a ≠ 0`; that module is a lake root but sits outside
the owner's active import cone (restatement note `GSTHypothesisBBHSAssembler.lean:23-29`), so it
is not imported and its two inline steps are restated in §0-§2.

NOT PROVED (research/glm/universal-construction/W37-wiring-lean.md): no live chart of rank ≥ 2
is paid; no live seed is constructed for the canonical family; the universal signature is not
acquired for any record `inp`.
-/
import GSTHodgeProofSpine
import GSTHodgeSingleHypothesisOrbitCore
import GSTGeometricRealizationStage2G
import GSTCanonicalGenuineFamily
import GSTStratificationGate

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology GSTStratificationGate GSTCanonicalGenuineFamily
open GSTHypothesisBBHSAssembler GSTHodgeProofSpine GSTHodgeSingleHypothesisConditional

namespace GLMUC37

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-! ## §0 A live chart has a nonzero fibre vector (Mathlib only) -/

/-- GLM-PROPOSED. `¬ Subsingleton M` is the owner's liveness form `∃ a : M, a ≠ 0` (`hlive` of
`GSTNativeSingleFoldOrbitLawLanding.hodgeOrbit_zero_ne_zero_of_isKrylovCyclic`,
`GSTNativeSingleFoldOrbitLawLanding.lean:276-299`) and conversely (Mathlib
`not_subsingleton_iff_nontrivial`, `Mathlib/Logic/Nontrivial/Defs.lean:107`; `exists_ne`, `:61`). -/
theorem not_subsingleton_iff_exists_ne_zero {M : Type*} [Zero M] :
    ¬ Subsingleton M ↔ ∃ a : M, a ≠ 0 := by
  constructor
  · intro h
    exact (not_subsingleton_iff_nontrivial.mp h).exists_ne 0
  · rintro ⟨a, ha⟩ hsub
    letI := hsub
    exact ha (Subsingleton.elim a 0)

/-! ## §1 (1) The orbit-zero lemma -/

/-- GLM-PROPOSED (C0a). ORBIT-ZERO LEMMA. A certificate whose seed cycle has zero cycle class
has the zero Hodge orbit: `C.seed = 0` (`Subtype.ext`), `C.hodgeOrbit 0 = C.seed`,
`C.hodgeOrbit (n+1) = C.hodgeOperator (C.hodgeOrbit n)`, `map_zero`. The induction is the
owner's inline step (`GSTNativeSingleFoldOrbitLawLanding.lean:281-289`), here standalone. -/
theorem hodgeOrbit_eq_zero_of_seedCycle_eq_zero
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (h0 : H.cycleClass p C.seedCycle = 0) : ∀ n : ℕ, C.hodgeOrbit n = 0 := by
  have hseed : C.seed = 0 := Subtype.ext h0
  intro n
  induction n with
  | zero => exact hseed
  | succ n ih =>
      change C.hodgeOperator (C.hodgeOrbit n) = 0
      rw [ih]
      exact map_zero _

/-- GLM-PROPOSED (C0b). The orbit span of a zero seed is `⊥` (Mathlib `Submodule.span_le`,
`Mathlib/LinearAlgebra/Span/Defs.lean:82`; `Submodule.mem_bot`,
`Mathlib/Algebra/Module/Submodule/Lattice.lean:74`). -/
theorem span_hodgeOrbit_eq_bot_of_seedCycle_eq_zero
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (h0 : H.cycleClass p C.seedCycle = 0) :
    Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊥ := by
  have hzero := hodgeOrbit_eq_zero_of_seedCycle_eq_zero C h0
  refine le_antisymm ?_ bot_le
  refine Submodule.span_le.mpr ?_
  rintro x ⟨n, rfl⟩
  rw [hzero n]
  exact (Submodule.mem_bot ℚ).mpr rfl

/-- GLM-PROPOSED (C0). A certificate whose seed class is zero is cyclic ONLY on a dead chart:
cyclicity would force `⊤ = ⊥` in the fibre, contradicting some `a ≠ 0` (Mathlib
`Submodule.mem_top`, `Mathlib/Algebra/Module/Submodule/Lattice.lean:143`). -/
theorem not_isKrylovCyclic_of_seedCycle_eq_zero
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p))
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (h0 : H.cycleClass p C.seedCycle = 0) : ¬ C.IsKrylovCyclic := by
  intro hcyc
  obtain ⟨a, ha⟩ := not_subsingleton_iff_exists_ne_zero.mp hne
  have hcyc' : Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤ := hcyc
  have hmem : a ∈ (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p)) := Submodule.mem_top
  rw [← hcyc', span_hodgeOrbit_eq_bot_of_seedCycle_eq_zero C h0] at hmem
  exact ha ((Submodule.mem_bot ℚ).mp hmem)

/-! ## §2 (2) Live-seed necessity -/

/-- GLM-PROPOSED. A LIVE SEED at `(V, H, p)`: a genuine native codimension-`p` cycle of `V.X`
whose class is Hodge and nonzero; by definition `Nonempty (NativeHodgeSeed V H p)`
(`GSTClassicalHodgeNativeWordFromArbitrarySeed.lean:47-51`, not imported here). -/
def LiveSeed (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∃ a : codimensionCycles V.X p,
    H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p) ∧ H.cycleClass p a ≠ 0

/-- GLM-PROPOSED (C1, certificate form). The seed cycle of a cyclic certificate at a live chart
is a live seed. Owner twin, not imported: `exists_nonzero_algebraic_hodge_class_of_isKrylovCyclic`
(`GSTNativeSingleFoldOrbitLawLanding.lean:310-323`). -/
theorem liveSeed_of_isKrylovCyclic
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p))
    (C : RealizedCorrespondenceKrylovCertificate V H p) (hcyc : C.IsKrylovCyclic) :
    LiveSeed V H p := by
  refine ⟨C.seedCycle, C.seed_hodge, ?_⟩
  intro h0
  exact not_isKrylovCyclic_of_seedCycle_eq_zero hne C h0 hcyc

/-- GLM-PROPOSED (C1, p-slice form). LIVE-SEED NECESSITY: at a live chart, a cyclic certificate
at weight `p` forces a live seed at weight `p`. -/
theorem liveSeed_of_cyclic_certificate
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p))
    (h : ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) :
    LiveSeed V H p := by
  obtain ⟨C, hcyc⟩ := h
  exact liveSeed_of_isKrylovCyclic hne C hcyc

/-- GLM-PROPOSED (C1, family form). `GSTHypothesis data` forces a live seed at every live chart
`(V, p)` of the family. NECESSARY CONDITION on the family. -/
theorem liveSeed_of_GSTHypothesis {data : HodgeDataFamily} (h : GSTHypothesis data)
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (data V) p)) : LiveSeed V (data V) p :=
  liveSeed_of_cyclic_certificate hne (h V p)

/-- GLM-PROPOSED (C1, the universal signature). `GSTHypothesis (canonicalGenuineFamilyOf inp)`
forces a live seed at every live chart of the canonical family. NECESSARY CONDITION on the
record, not an acquisition. -/
theorem liveSeed_of_GSTHypothesis_canonical (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp))
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    LiveSeed V (canonicalGenuineFamilyOf inp V) p :=
  liveSeed_of_GSTHypothesis h V p hne

/-- GLM-PROPOSED (C1). For the canonical family the necessary condition is a NONZERO cycle-class
map at every live chart (Mathlib `LinearMap.ext_iff`, generated from `LinearMap.ext`,
`Mathlib/Algebra/Module/LinearMap/Defs.lean:225-227`). -/
theorem cycleClass_ne_zero_of_GSTHypothesis_canonical (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp))
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    (canonicalGenuineFamilyOf inp V).cycleClass p ≠ 0 := by
  intro h0
  obtain ⟨a, -, hz⟩ := liveSeed_of_GSTHypothesis_canonical inp h V p hne
  exact hz (LinearMap.ext_iff.mp h0 a)

/-- GLM-PROPOSED (C1, record-field form). The necessary condition on the record's OWN cycle-class
field (definitional: `canonicalGenuineFamilyOf_cycleClass`,
`GSTCanonicalGenuineFamily.lean:310-313`). -/
theorem inputCycleClass_ne_zero_of_GSTHypothesis_canonical (inp : ClassicalG0Inputs)
    (h : GSTHypothesis (canonicalGenuineFamilyOf inp))
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    inp.cycleClass V p ≠ 0 :=
  cycleClass_ne_zero_of_GSTHypothesis_canonical inp h V p hne

/-- GLM-PROPOSED (B2 for the canonical family). A live seed exists IFF the cycle-class map is
nonzero: forward is §2; backward is the owner's spine law `canonical_algebraic_is_hodge`
(`GSTCanonicalGenuineFamily.lean:321-326`), under which nonzero class alone makes a live seed. -/
theorem liveSeed_iff_cycleClass_ne_zero_canonical (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    LiveSeed V (canonicalGenuineFamilyOf inp V) p ↔
      (canonicalGenuineFamilyOf inp V).cycleClass p ≠ 0 := by
  constructor
  · rintro ⟨a, -, hz⟩ h0
    exact hz (LinearMap.ext_iff.mp h0 a)
  · intro h0
    refine Classical.byContradiction fun hnone => h0 ?_
    refine LinearMap.ext fun a => ?_
    exact Classical.byContradiction fun ha =>
      hnone ⟨a, canonical_algebraic_is_hodge inp V p a, ha⟩

/-! ## §3 (3) Grade-local refutation -/

/-- GLM-PROPOSED (C3, p-slice form). GRADE-LOCAL REFUTATION, the contrapositive of §2: at a live
chart on which the cycle class vanishes on every native cycle, NO certificate is cyclic. -/
theorem not_exists_cyclic_of_zero_cycleClass
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V H p))
    (hzero : ∀ a : codimensionCycles V.X p, H.cycleClass p a = 0) :
    ¬ (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) := by
  intro h
  obtain ⟨C, hcyc⟩ := h
  obtain ⟨a, -, hz⟩ := liveSeed_of_isKrylovCyclic hne C hcyc
  exact hz (hzero a)

/-- GLM-PROPOSED (C3, family form). ONE live chart `(V, p)` at which the family's cycle class
vanishes on all native cycles refutes `GSTHypothesis data`. The owner's negative control
`noOrbitLawForZeroCycleClass` (`GSTHodgeProofScope.lean:14-21`) needs the zero class at ALL
grades of the datum. -/
theorem not_GSTHypothesis_of_zero_cycleClass_at_live_grade {data : HodgeDataFamily}
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hzero : ∀ a : codimensionCycles V.X p, (data V).cycleClass p a = 0)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (data V) p)) : ¬ GSTHypothesis data :=
  fun h => not_exists_cyclic_of_zero_cycleClass hne hzero (h V p)

/-- GLM-PROPOSED (C3, the universal signature, record form). If at ONE world `V` and ONE grade
`p` the rational fibre of the canonical family is not subsingleton and its cycle class vanishes
on all native cycles, then `GSTHypothesis (canonicalGenuineFamilyOf inp)` is REFUTED. -/
theorem not_GSTHypothesis_canonical_of_zero_cycleClass_at_live_grade (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hzero : ∀ a : codimensionCycles V.X p,
      (canonicalGenuineFamilyOf inp V).cycleClass p a = 0)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    ¬ GSTHypothesis (canonicalGenuineFamilyOf inp) :=
  not_GSTHypothesis_of_zero_cycleClass_at_live_grade (data := canonicalGenuineFamilyOf inp)
    V p hzero hne

/-- GLM-PROPOSED (C3, record-field form). The same refutation on the record's own field
`inp.cycleClass V p` (definitional: `canonicalGenuineFamilyOf_cycleClass`,
`GSTCanonicalGenuineFamily.lean:310-313`). -/
theorem not_GSTHypothesis_canonical_of_zero_inputCycleClass (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (hzero : ∀ a : codimensionCycles V.X p, inp.cycleClass V p a = 0)
    (hne : ¬ Subsingleton (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    ¬ GSTHypothesis (canonicalGenuineFamilyOf inp) :=
  not_GSTHypothesis_canonical_of_zero_cycleClass_at_live_grade inp V p hzero hne

/-- GLM-PROPOSED (C2). Chart trichotomy: every chart is dead, or carries a live seed, or refutes
the p-slice law. A seed-free live chart is a refutation witness of the law, never a free case. -/
theorem chart_trichotomy (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) :
    DeadStratum V H p ∨ LiveSeed V H p ∨
      ¬ (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) := by
  by_cases hsub : Subsingleton (ClassicalHodgeFiber V H p)
  · exact Or.inl hsub
  · by_cases hseed : LiveSeed V H p
    · exact Or.inr (Or.inl hseed)
    · exact Or.inr (Or.inr fun h => hseed (liveSeed_of_cyclic_certificate hsub h))

/-! ## §4 (4) The free cases, assembled from owner theorems -/

/-- GLM-PROPOSED (glue over OWNER theorems). DEAD OR MONOGENIC CHART ⇒ p-SLICE CERTIFICATE. Dead:
`GSTHypothesisBBHSAssembler.exists_cyclic_certificate_of_subsingleton_fiber`
(`GSTHypothesisBBHSAssembler.lean:89-98`). Monogenic:
`GSTStratificationGate.exists_cyclic_certificate_of_monogenic_stratum`
(`GSTStratificationGate.lean:232-241`). Both are applied, nothing is reproved. -/
theorem exists_cyclic_certificate_of_dead_or_monogenic
    (h : DeadStratum V H p ∨ MonogenicStratum V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  rcases h with hdead | hmono
  · exact exists_cyclic_certificate_of_subsingleton_fiber hdead
  · exact exists_cyclic_certificate_of_monogenic_stratum hmono

/-- GLM-PROPOSED (glue over OWNER theorems). The chart-level Hodge statement
(`ChartHodgeStatement`, `GSTStratificationGate.lean:115-118`) is free on a dead or monogenic
chart (`chartHodgeStatement_of_dead_stratum`, `:299-303`;
`chartHodgeStatement_of_monogenic_stratum`, `:322-326`). -/
theorem chartHodgeStatement_of_dead_or_monogenic
    (h : DeadStratum V H p ∨ MonogenicStratum V H p) : ChartHodgeStatement V H p := by
  rcases h with hdead | hmono
  · exact chartHodgeStatement_of_dead_stratum hdead
  · exact chartHodgeStatement_of_monogenic_stratum hmono

/-- GLM-PROPOSED (glue over OWNER theorems, the universal signature). FREE CASE OF THE UNIVERSAL
SIGNATURE: if every chart `(V, p)` of the canonical family of a record is dead or monogenic, then
`GSTHypothesis (canonicalGenuineFamilyOf inp)` holds. A sufficient condition on a record; no record
satisfying it at its live charts is constructed here. -/
theorem GSTHypothesis_canonical_of_dead_or_monogenic (inp : ClassicalG0Inputs)
    (h : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      DeadStratum V (canonicalGenuineFamilyOf inp V) p ∨
        MonogenicStratum V (canonicalGenuineFamilyOf inp V) p) :
    GSTHypothesis (canonicalGenuineFamilyOf inp) :=
  fun V p => exists_cyclic_certificate_of_dead_or_monogenic (h V p)

end GLMUC37

#print axioms GLMUC37.not_subsingleton_iff_exists_ne_zero
#print axioms GLMUC37.hodgeOrbit_eq_zero_of_seedCycle_eq_zero
#print axioms GLMUC37.span_hodgeOrbit_eq_bot_of_seedCycle_eq_zero
#print axioms GLMUC37.not_isKrylovCyclic_of_seedCycle_eq_zero
#print axioms GLMUC37.liveSeed_of_isKrylovCyclic
#print axioms GLMUC37.liveSeed_of_cyclic_certificate
#print axioms GLMUC37.liveSeed_of_GSTHypothesis
#print axioms GLMUC37.liveSeed_of_GSTHypothesis_canonical
#print axioms GLMUC37.cycleClass_ne_zero_of_GSTHypothesis_canonical
#print axioms GLMUC37.inputCycleClass_ne_zero_of_GSTHypothesis_canonical
#print axioms GLMUC37.liveSeed_iff_cycleClass_ne_zero_canonical
#print axioms GLMUC37.not_exists_cyclic_of_zero_cycleClass
#print axioms GLMUC37.not_GSTHypothesis_of_zero_cycleClass_at_live_grade
#print axioms GLMUC37.not_GSTHypothesis_canonical_of_zero_cycleClass_at_live_grade
#print axioms GLMUC37.not_GSTHypothesis_canonical_of_zero_inputCycleClass
#print axioms GLMUC37.chart_trichotomy
#print axioms GLMUC37.exists_cyclic_certificate_of_dead_or_monogenic
#print axioms GLMUC37.chartHodgeStatement_of_dead_or_monogenic
#print axioms GLMUC37.GSTHypothesis_canonical_of_dead_or_monogenic
