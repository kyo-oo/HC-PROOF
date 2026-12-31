import GSTGlobalPulseSeparation

/-! # GST Quanta-Flux Source Law (QFSL)

This is the renamed source-first target. The existing GST hypothesis and
Astra's proved conditional Quanta-Flux orbit/escape modules are preserved.
This file consumes actual globally authenticated pulses; it does not turn
arbitrary admitted sets into geometry. The original GPS API remains for
compatibility while this is the canonical source-search name.

The authentic Astra Quanta-Flux scheduling/orbit/escape modules are now
integrated verbatim, with their pinned dependency cone. This source-law
bridge uses the shared verified Hodge
spine; no fake schedule, word or new source premise hidden as a proof.
-/
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeExactClayStatement GSTGlobalPulseSeparation
open GSTNativeCodimensionCyclePresentation GSTClassicalHodgeAtomicSpan

namespace GSTQuantaFluxSourceLaw
variable {V : SmoothProjectiveComplexScheme}
variable (H : HodgeBigradedBettiData V)

abbrev SourceLaw (P : ∀ p : Nat, Set (codimensionCycles V.X p)) : Prop :=
  GPS H P

theorem source_span (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (h : SourceLaw H P) (p : Nat) :
    rationalHodgeSubspace (H.hodgeBigrading p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' P p) :=
  gps_pulseSpan H P h p

theorem source_to_hodge (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (h : SourceLaw H P) : EveryHodgeClassIsRationalAlgebraic H :=
  gps_to_hodge H P h

abbrev UniversalSourceLaw (data : GSTHodgeProofSpine.HodgeDataFamily)
    (P : FamilyPulseCollection) : Prop :=
  ∀ V, SourceLaw (data V) (P V)

theorem universal_source_to_hodge
    (data : GSTHodgeProofSpine.HodgeDataFamily) (P : FamilyPulseCollection)
    (h : UniversalSourceLaw data P) :
    GSTHodgeProofSpine.HodgeConclusion data :=
  gps_family_to_hodge data P h

/-- Exact comparison under the independently established pulse-range receipt.
This theorem DOES NOT construct any pulse or claim the receipt has been
established for arbitrary X. -/
theorem hodge_to_source_of_range
    (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (hodge : EveryHodgeClassIsRationalAlgebraic H)
    (rangeCover : ∀ p, LinearMap.range (H.cycleClass p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' P p)) :
    SourceLaw H P := by
  classical
  intro p ell alpha ha hSee
  by_contra hnone
  have hzero : ∀ Z ∈ P p, ell (H.cycleClass p Z) = 0 := by
    intro Z hZ
    by_contra hne
    exact hnone ⟨Z, hZ, hne⟩
  have hkill : Submodule.span ℚ ((H.cycleClass p) '' P p) ≤
      LinearMap.ker ell := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Z, hZ, rfl⟩
    exact hzero Z hZ
  obtain ⟨Z, hZ⟩ := hodge p alpha ha
  have hin : alpha ∈ LinearMap.range (H.cycleClass p) := ⟨Z, hZ⟩
  exact hSee (hkill (rangeCover p hin))

theorem originalGST_to_source_of_range
    (data : GSTHodgeProofSpine.HodgeDataFamily) (P : FamilyPulseCollection)
    (gst : GSTHodgeProofSpine.GSTHypothesis data)
    (rangeCover : ∀ V p, LinearMap.range ((data V).cycleClass p) ≤
      Submodule.span ℚ (((data V).cycleClass p) '' P V p)) :
    UniversalSourceLaw data P := by
  intro V
  exact hodge_to_source_of_range (data V) (P V)
    (GSTHodgeProofSpine.closeFamily data gst V).1 (rangeCover V)

#print axioms universal_source_to_hodge
#print axioms originalGST_to_source_of_range
/-- Exact, source-first criterion. No geometric coverage is asserted here. -/
theorem source_iff_span (P : ∀ p : Nat, Set (codimensionCycles V.X p)) :
    SourceLaw H P ↔
      (∀ p, rationalHodgeSubspace (H.hodgeBigrading p) ≤
          Submodule.span ℚ ((H.cycleClass p) '' P p)) := by
  constructor
  · intro h p
    exact source_span H P h p
  · intro hs p ell alpha ha hsee
    by_contra hnone
    have hk : Submodule.span ℚ ((H.cycleClass p) '' P p) ≤ LinearMap.ker ell := by
      apply Submodule.span_le.mpr
      rintro _ ⟨Z,hZ,rfl⟩
      change ell (H.cycleClass p Z) = 0
      by_contra hn
      exact hnone ⟨Z,hZ,hn⟩
    exact hsee (hk (hs p ha))

/-- It suffices to cover genuine atom classes by finite pulse spans, rather
than to require a prescribed class to be a single pulse. -/
theorem rangeCover_iff_atom_span
    (P : ∀ p : Nat, Set (codimensionCycles V.X p)) :
    (∀ p, LinearMap.range (H.cycleClass p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' P p)) ↔
    (∀ p (x : CodimensionPoint V.X p),
      H.cycleClass p (codimensionPointCycle V.X p x) ∈
        Submodule.span ℚ ((H.cycleClass p) '' P p)) := by
  constructor
  · intro h p x
    exact h p ⟨codimensionPointCycle V.X p x,rfl⟩
  · intro h p
    rw [smoothProjective_cycleClass_range_eq_atomic_span V H p]
    unfold pointCycleClassSpan pointCycleClassSet
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact h p x

theorem rangeCover_of_atom_classes
    (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (atoms : ∀ p (x : CodimensionPoint V.X p), ∃ Z ∈ P p,
      H.cycleClass p Z = H.cycleClass p (codimensionPointCycle V.X p x)) :
    ∀ p, LinearMap.range (H.cycleClass p) ≤
      Submodule.span ℚ ((H.cycleClass p) '' P p) := by
  apply (rangeCover_iff_atom_span H P).mpr
  intro p x
  obtain ⟨Z,hZ,hclass⟩ := atoms p x
  exact Submodule.subset_span ⟨Z,hZ,hclass⟩

theorem source_iff_hodge_of_atom_classes
    (P : ∀ p : Nat, Set (codimensionCycles V.X p))
    (atoms : ∀ p (x : CodimensionPoint V.X p), ∃ Z ∈ P p,
      H.cycleClass p Z = H.cycleClass p (codimensionPointCycle V.X p x)) :
    SourceLaw H P ↔ EveryHodgeClassIsRationalAlgebraic H := by
  constructor
  · exact source_to_hodge H P
  · intro hc
    exact hodge_to_source_of_range H P hc (rangeCover_of_atom_classes H P atoms)

end GSTQuantaFluxSourceLaw
