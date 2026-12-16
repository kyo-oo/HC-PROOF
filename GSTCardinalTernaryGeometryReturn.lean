import GSTCardinalTernaryCapacity
import GSTCardinalMixedRadixCapacity
import GSTHilbertFamilyReturn

/-! The cardinal-capacity law lands on the unchanged original-X
permanent source, recursive wave, and strict correspondence word.
Distinct residue labels, rather than prescribed unit targets, drive
the source extraction. -/

noncomputable section
open scoped BigOperators
open AlgebraicGeometry
open GSTClassicalHodgeAnalytificationFunctoriality GSTClassicalHodgeGeometricCycleClassSpine
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTCardinalTernaryCapacity GSTHilbertFamilyReturn
open GSTNativeWorldtraceSourceReturn GSTPersistentHilbertReturn

namespace GSTCardinalTernaryGeometryReturn

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ} {S : Type*}

/-- Count enough recurrent integral labels across marked genuine
geometric worlds, without targeting any residue in advance. Actual
return to the original geometry then constructs every native cycle. -/
theorem originalX_sources_of_cardinal_capacity (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3^n < Nat.card (recurrentLabels J.negligible b U)) :
    ∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = x.1 := by
  let A := AlgebraicHodgeSubspace V H p
  have hu := units_of_recurrent_capacity J.negligible J.mono J.natUnion
    b U A returnLaw hcapacity
  have hs : Function.Surjective A.subtype := by
    apply actual_source_of_unit_digit_sources A.subtype b
    intro j
    obtain ⟨d, hd⟩ := hu j
    exact ⟨⟨b j + (3 : ℚ) • integerPacket b d, hd⟩, d, rfl⟩
  intro x
  obtain ⟨a, ha⟩ := hs x
  have hm : x ∈ A := by rw [← ha]; exact a.property
  change x ∈ AlgebraicHodgeSubspace V H p at hm
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  exact hm

/-- Returned native sources are permanent Sigma packets on the original
chart, not substitute classes in an artificial vector space. -/
theorem originalX_sigma_of_cardinal_capacity (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3^n < Nat.card (recurrentLabels J.negligible b U))
    (x : ClassicalHodgeFiber V H p) :
    ∃ packet : GSTPermanentGeometryReserve.PermanentSigma,
      H.cycleClass p (GSTPermanentGeometryReserve.birth (V,p) packet) = x.1 := by
  obtain ⟨Z,hZ⟩ := originalX_sources_of_cardinal_capacity n J b U returnLaw hcapacity x
  refine ⟨GSTPermanentGeometryReserve.encode (V,p) Z, ?_⟩
  rw [GSTPermanentGeometryReserve.birth_encode, hZ]

/-- Once enough cardinal labels land, the original successor word
uses the actual seed, rather than a prescribed set of unit cycles. -/
theorem originalX_cyclic_of_cardinal_capacity (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3^n < Nat.card (recurrentLabels J.negligible b U))
    (hT : successorFold n b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  classical
  obtain ⟨Z,hZ⟩ := originalX_sources_of_cardinal_capacity n J b U
    returnLaw hcapacity (b 0)
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  let R : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} →
      RealizedFiniteClosedCorrespondence V H p := Subtype.val
  have hR (r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
      (R r).HodgeCompatible := r.property
  obtain ⟨C,_,_,_,hc⟩ := strictNativeFrame n b b.coord hdual R hR hT Z hZ
  exact ⟨C,hc.mpr b.span_eq⟩

/-- The SAME strict D-fold can be certified directly by the number of
distinct integral ternary labels in its permanent forced wave span.
No second geometric operator, basis source, or selector is assumed. -/
theorem strictPermanent_cyclic_of_cardinal_capacity (n : ℕ)
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hcapacity : 3^n < Nat.card (nativeResidueSpace b
      (Submodule.span ℚ (Set.range
        (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))))) :
    C.IsKrylovCyclic := by
  let U := Submodule.span ℚ (Set.range
    (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))
  have htop := residueSpace_top_of_capacity b U hcapacity
  have hu := unit_of_residueSpace_top b U htop
  apply GSTHodgeProofSpine.cyclic_of_native_worldtrace_unit_orbit C b
  intro j
  obtain ⟨d,hd⟩ := hu j
  refine ⟨b j + (3 : ℚ) • integerPacket b d, ?_, d, rfl⟩
  change _ ∈ U at hd
  rw [← GSTPermanentGeometryReserve.forcedWave_span_eq_orbit C.hodgeOperator
    C.seed C.hodgeOrbit rfl (fun _ => rfl)]
  exact hd

/-- In the concrete three-channel Weil graph, the existing ambient
cycle and the quadratic exceptional fold reduce the cardinal cutoff
from ten recurrent labels to just FOUR. The labels may be arbitrary:
one nonzero exceptional residue is sufficient. -/
theorem originalX_Weil_cyclic_of_four_recurrent_labels
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin 3) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 3 < Nat.card (recurrentLabels J.negligible b U))
    (G : GeometricCycleClassSpine V H) (f : ComplexSchemeEndomorphism V)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (ambient e : ClassicalHodgeFiber V H p)
    (hb0 : b 0 = ambient) (hb1 : b 1 = e) (hb2 : b 2 = T e)
    (Zambient : codimensionCycles V.X p)
    (hZA : H.cycleClass p Zambient = ambient.1)
    (hdegree : ∀ x : ClassicalHodgeFiber V H p,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
        (T x).1 = (625 : ℚ) • x.1)
    (hambient : T ambient = (25 : ℚ) • ambient)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({ambient, e, T e} : Set
      (ClassicalHodgeFiber V H p)) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨v,hv,hne⟩ := exceptional_readout_of_four_labels
    (recurrentLabels J.negligible b U) hcapacity
  have hland := recurrentLabels_land J.negligible J.mono J.natUnion b U
    (AlgebraicHodgeSubspace V H p) returnLaw hv
  obtain ⟨a,ha,hav⟩ := hland
  have hbc : (a 1 : ℚ) ≠ 0 ∨ (a 2 : ℚ) ≠ 0 := by
    rcases hne with h | h
    · left
      intro hq
      have hz : a 1 = 0 := by exact_mod_cast hq
      apply h
      rw [← hav]
      simp [residue,hz]
    · right
      intro hq
      have hz : a 2 = 0 := by exact_mod_cast hq
      apply h
      rw [← hav]
      simp [residue,hz]
  have hform : integerPacket b a =
      (a 0 : ℚ) • ambient + ((a 1 : ℚ) • e + (a 2 : ℚ) • T e) := by
    simp [integerPacket, Fin.sum_univ_three, hb0,hb1,hb2,add_assoc]
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at ha
  obtain ⟨Z,hZ⟩ := ha
  let Z' := Z + (1 - (a 0 : ℚ)) • Zambient
  apply GSTHodgeProofSpine.forwardGraph_weight_discharge_mixed_seed G f Z' T
    ambient e 1 (a 1 : ℚ) (a 2 : ℚ) one_ne_zero hbc hdegree _ hambient he hcover
  change H.cycleClass p (Z + (1 - (a 0 : ℚ)) • Zambient) = _
  rw [map_add,map_smul,hZ,hZA,hform]
  simp only [Submodule.coe_add, Submodule.coe_smul]
  module

#print axioms originalX_Weil_cyclic_of_four_recurrent_labels

section MixedWorld
open GSTCardinalMixedRadixCapacity

/-- The sharp ambient-only threshold for the original Weil graph is
q+1 at radix q, so the BINARY owner world needs just THREE distinct
recurrent geometric labels. The actual known ambient cycle normalizes
the returned native exceptional packet. -/
theorem originalX_Weil_cyclic_of_many_radix_labels (q : ℕ) [NeZero q]
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin 3) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : q < Nat.card (radixRecurrentLabels q J.negligible b U))
    (G : GeometricCycleClassSpine V H) (f : ComplexSchemeEndomorphism V)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (ambient e : ClassicalHodgeFiber V H p)
    (hb0 : b 0 = ambient) (hb1 : b 1 = e) (hb2 : b 2 = T e)
    (Zambient : codimensionCycles V.X p)
    (hZA : H.cycleClass p Zambient = ambient.1)
    (hdegree : ∀ x : ClassicalHodgeFiber V H p,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
        (T x).1 = (625 : ℚ) • x.1)
    (hambient : T ambient = (25 : ℚ) • ambient)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({ambient, e, T e} : Set
      (ClassicalHodgeFiber V H p)) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨v,hv,hne⟩ := exceptional_readout_of_many_radix_labels q
    (radixRecurrentLabels q J.negligible b U) hcapacity
  have hland := radix_recurrent_land q J.negligible J.mono J.natUnion b U
    (AlgebraicHodgeSubspace V H p) returnLaw hv
  obtain ⟨a,ha,hav⟩ := hland
  have hbc : (a 1 : ℚ) ≠ 0 ∨ (a 2 : ℚ) ≠ 0 := by
    rcases hne with h | h
    · left
      intro hq
      have hz : a 1 = 0 := by exact_mod_cast hq
      apply h
      rw [← hav]
      simp [radix,hz]
    · right
      intro hq
      have hz : a 2 = 0 := by exact_mod_cast hq
      apply h
      rw [← hav]
      simp [radix,hz]
  have hform : integerPacket b a =
      (a 0 : ℚ) • ambient + ((a 1 : ℚ) • e + (a 2 : ℚ) • T e) := by
    simp [integerPacket, Fin.sum_univ_three, hb0,hb1,hb2,add_assoc]
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at ha
  obtain ⟨Z,hZ⟩ := ha
  let Z' := Z + (1 - (a 0 : ℚ)) • Zambient
  apply GSTHodgeProofSpine.forwardGraph_weight_discharge_mixed_seed G f Z' T
    ambient e 1 (a 1 : ℚ) (a 2 : ℚ) one_ne_zero hbc hdegree _ hambient he hcover
  change H.cycleClass p (Z + (1 - (a 0 : ℚ)) • Zambient) = _
  rw [map_add,map_smul,hZ,hZA,hform]
  simp only [Submodule.coe_add, Submodule.coe_smul]
  module

#print axioms originalX_Weil_cyclic_of_many_radix_labels

/-- The owner's binary world now needs just 2^n+1 recurring native
labels for n+1 independent Hodge channels; either prime radix is
handled by the same exact native construction. -/
theorem originalX_sources_of_prime_capacity (n q : ℕ) [Fact (Nat.Prime q)]
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : q^n < Nat.card (radixRecurrentLabels q J.negligible b U)) :
    ∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = x.1 := by
  have htop := native_top_of_recurrent_prime_capacity q J.negligible J.mono
    J.natUnion b U (AlgebraicHodgeSubspace V H p) returnLaw hcapacity
  intro x
  have hm : x ∈ AlgebraicHodgeSubspace V H p := by rw [htop]; trivial
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  exact hm

theorem originalX_sources_of_mixed_capacity (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (hcapacity : 6^n < Nat.card (radixRecurrentLabels 6 J.negligible b U)) :
    ∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = x.1 := by
  have htop := native_top_of_recurrent_mixed_capacity J.negligible J.mono
    J.natUnion b U (AlgebraicHodgeSubspace V H p) returnLaw hcapacity
  intro x
  have hm : x ∈ AlgebraicHodgeSubspace V H p := by rw [htop]; trivial
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  exact hm

/-- The binary/ternary/mixed cardinal law can certify a SINGLE genuine
permanent D-fold word by its native forced-wave span. -/
theorem strictPermanent_cyclic_of_mixed_capacity (n : ℕ)
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hcapacity : 6^n < Nat.card (nativeRadixSpace 6 b
      (Submodule.span ℚ (Set.range
        (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))))) :
    C.IsKrylovCyclic := by
  have htop := native_top_of_mixed_capacity b _ hcapacity
  rw [GSTPermanentGeometryReserve.forcedWave_span_eq_orbit C.hodgeOperator
    C.seed C.hodgeOrbit rfl (fun _ => rfl)] at htop
  exact htop

theorem strictPermanent_cyclic_of_prime_capacity (n q : ℕ) [Fact (Nat.Prime q)]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hcapacity : q^n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range
        (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))))) :
    C.IsKrylovCyclic := by
  let D := Submodule.span ℚ (Set.range
    (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed))
  have htop : D = ⊤ := by
    by_contra hn
    exact (not_lt_of_ge (prime_capacity q b D hn)) hcapacity
  change Submodule.span ℚ (Set.range (GSTPermanentGeometryReserve.forcedWave
    C.hodgeOperator C.seed)) = ⊤ at htop
  rw [GSTPermanentGeometryReserve.forcedWave_span_eq_orbit C.hodgeOperator
    C.seed C.hodgeOrbit rfl (fun _ => rfl)] at htop
  exact htop

/-- Exact reformulation, not a stronger replacement hypothesis:
cyclicity of the SAME native strict word is equivalent to exceeding
its proper capacity in any prime owner radix. -/
theorem strictPermanent_cyclic_iff_prime_capacity (n q : ℕ) [Fact (Nat.Prime q)]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p)) :
    C.IsKrylovCyclic ↔
      q^n < Nat.card (nativeRadixSpace q b
        (Submodule.span ℚ (Set.range
          (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed)))) := by
  rw [← native_top_iff_prime_capacity q b,
    GSTPermanentGeometryReserve.forcedWave_span_eq_orbit C.hodgeOperator
      C.seed C.hodgeOrbit rfl (fun _ => rfl)] <;> rfl

theorem strictPermanent_cyclic_iff_mixed_capacity (n : ℕ)
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p)) :
    C.IsKrylovCyclic ↔
      6^n < Nat.card (nativeRadixSpace 6 b
        (Submodule.span ℚ (Set.range
          (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed)))) := by
  rw [← native_top_iff_mixed_capacity b,
    GSTPermanentGeometryReserve.forcedWave_span_eq_orbit C.hodgeOperator
      C.seed C.hodgeOrbit rfl (fun _ => rfl)] <;> rfl

#print axioms strictPermanent_cyclic_iff_prime_capacity
#print axioms strictPermanent_cyclic_iff_mixed_capacity

/-- The owner's permanent recurrence requires only the exact finite
Hodge rank plus one wave terms. At that depth, cardinal capacity is
equivalent to the OLD strict word cyclicity. -/
theorem strictPermanent_prefix_capacity_iff (n q : ℕ) [Fact (Nat.Prime q)]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p)) :
    C.IsKrylovCyclic ↔ q^n < Nat.card (nativeRadixSpace q b
      (GSTPermanentGeometryReserve.wavePrefixSpan
        (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed) (n+2))) := by
  let : FiniteDimensional ℚ (ClassicalHodgeFiber V H p) := Module.Finite.of_basis b
  have hrank : Module.finrank ℚ (ClassicalHodgeFiber V H p) = n+1 := by
    simpa using Module.finrank_eq_card_basis b
  have h := GSTPermanentGeometryReserve.strictPermanent_finrank_iff C
  rw [hrank] at h
  rw [← native_top_iff_prime_capacity q b]
  exact h.symm

/-- EXACT universal reformulation on finite canonical Hodge charts.
It asks for a true old certificate and a finite cardinal readout;
neither the original X nor the target statement is changed. -/
theorem GSTHypothesis_iff_finite_prime_capacity
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)]
    (hchart : ∀ V p, Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      ∃ n : ℕ, Nonempty
        (Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V (data V) p))) :
    GSTHodgeProofSpine.GSTHypothesis data ↔
      ∀ V p, Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
        ∃ (n : ℕ)
          (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V (data V) p))
          (C : RealizedCorrespondenceKrylovCertificate V (data V) p),
          q^n < Nat.card (nativeRadixSpace q b
            (GSTPermanentGeometryReserve.wavePrefixSpan
              (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed) (n+2))) := by
  constructor
  · intro hg V p
    rcases hchart V p with hz | ⟨n,⟨b⟩⟩
    · exact Or.inl hz
    · obtain ⟨C,hC⟩ := hg V p
      exact Or.inr ⟨n,b,C,(strictPermanent_prefix_capacity_iff n q C b).mp hC⟩
  · intro hc V p
    rcases hc V p with hz | ⟨n,b,C,hC⟩
    · exact GSTHodgeProofSpine.GSTTriangularAt.native (Or.inl hz)
    · exact ⟨C,(strictPermanent_prefix_capacity_iff n q C b).mpr hC⟩

#print axioms strictPermanent_prefix_capacity_iff
#print axioms GSTHypothesis_iff_finite_prime_capacity

/-- The original universal GST proposition, with quantifiers unchanged.
The arbitrary-prime recurrent capacity and the strict geometric
successor realization give the original single fold at every chart. -/
theorem GSTHypothesis_of_prime_recurrent_capacity
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (q : ℕ) [Fact (Nat.Prime q)] (J : NegligibleWorlds S)
    (h : ∀ V p, Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      ∃ (n : ℕ) (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V (data V) p))
        (U : S → Submodule ℚ (ClassicalHodgeFiber V (data V) p)),
        (∀ x, ¬ J.negligible {s | x ∈ U s} →
          x ∈ AlgebraicHodgeSubspace V (data V) p) ∧
        q^n < Nat.card (radixRecurrentLabels q J.negligible b U) ∧
        successorFold n b b.coord ∈
          Submodule.span ℚ (Set.range (fun r :
            {r : RealizedFiniteClosedCorrespondence V (data V) p // r.HodgeCompatible} =>
              r.1.hodgeOperator r.2))) :
    GSTHodgeProofSpine.GSTHypothesis data := by
  intro V p
  rcases h V p with hz | ⟨n,b,U,hdesc,hcap,hT⟩
  · exact GSTHodgeProofSpine.GSTTriangularAt.native (Or.inl hz)
  · classical
    obtain ⟨Z,hZ⟩ := originalX_sources_of_prime_capacity n q J b U hdesc hcap (b 0)
    have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
      intro i j
      simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
    let R : {r : RealizedFiniteClosedCorrespondence V (data V) p // r.HodgeCompatible} →
        RealizedFiniteClosedCorrespondence V (data V) p := Subtype.val
    have hR (r : {r : RealizedFiniteClosedCorrespondence V (data V) p // r.HodgeCompatible}) :
        (R r).HodgeCompatible := r.property
    obtain ⟨C,_,_,_,hc⟩ := strictNativeFrame n b b.coord hdual R hR hT Z hZ
    exact ⟨C,hc.mpr b.span_eq⟩

#print axioms GSTHypothesis_of_prime_recurrent_capacity

#print axioms originalX_sources_of_prime_capacity
#print axioms originalX_sources_of_mixed_capacity
#print axioms strictPermanent_cyclic_of_prime_capacity
#print axioms strictPermanent_cyclic_of_mixed_capacity
end MixedWorld

section FiniteHilbert
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- A finite wave frame suffices: one native rational packet in each
open coordinate cube of radius 1/d forces complete native span. -/
theorem finiteHilbertTolerance (n : ℕ) (b : Module.Basis (Fin (n+1)) ℚ M)
    (U : Submodule ℚ M)
    (h : ∀ j, ∃ v ∈ U, ∀ i,
      |b.repr (b j - v) i| < 1 / (n+1 : ℚ)) : U = ⊤ := by
  classical
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨ell,hell,hne⟩ := GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule U x hx
  have hne' : ∃ i, ell (b i) ≠ 0 := by
    by_contra! hh
    apply hne
    rw [← b.sum_repr x, map_sum]
    simp [hh]
  obtain ⟨i,hi⟩ := hne'
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin (n+1) => |ell (b j)|) Finset.univ_nonempty
  have hj : 0 < |ell (b j)| :=
    (abs_pos.mpr hi).trans_le (hmax i (Finset.mem_univ _))
  obtain ⟨v,hv,hclose⟩ := h j
  let y := b j - v
  have hsum : ell y = ∑ k, b.repr y k * ell (b k) := by
    have he := congrArg ell (b.sum_repr y)
    rw [map_sum] at he
    simp only [map_smul,smul_eq_mul] at he
    exact he.symm
  have hy : ell y = ell (b j) := by
    simp [y,hell v hv]
  have hlt (k : Fin (n+1)) :
      |b.repr y k * ell (b k)| < |ell (b j)| / (n+1 : ℚ) := by
    rw [abs_mul]
    calc
      |b.repr y k| * |ell (b k)| ≤ |b.repr y k| * |ell (b j)| :=
        mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ _)) (abs_nonneg _)
      _ < (1 / (n+1 : ℚ)) * |ell (b j)| :=
        mul_lt_mul_of_pos_right (hclose k) hj
      _ = |ell (b j)| / (n+1 : ℚ) := by ring
  have hs : ∑ k, |b.repr y k * ell (b k)| <
      ∑ k : Fin (n+1), |ell (b j)| / (n+1 : ℚ) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hlt k)
  have hden : (n+1 : ℚ) ≠ 0 := by positivity
  have hconst : (∑ k : Fin (n+1), |ell (b j)| / (n+1 : ℚ)) = |ell (b j)| := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have habs := Finset.abs_sum_le_sum_abs (fun k => b.repr y k * ell (b k)) Finset.univ
  rw [← hsum,hy] at habs
  rw [hconst] at hs
  linarith
#print axioms finiteHilbertTolerance

end FiniteHilbert

/-- The owner-worldtrace recurrence and finite Hilbert tolerance
give an actual cycle on the central projective chart. No limit
of algebraic cycles, or uniform denominator bound, is assumed. -/
theorem originalX_sources_of_finite_hilbert_tolerance (n : ℕ)
    (J : NegligibleWorlds S)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : S → Submodule ℚ (ClassicalHodgeFiber V H p))
    (returnLaw : ∀ x, ¬ J.negligible {s | x ∈ U s} →
      x ∈ AlgebraicHodgeSubspace V H p)
    (happrox : ∀ j, ¬ J.negligible {s | ∃ v ∈ U s, ∀ i,
      |b.repr (b j - v) i| < 1 / (n+1 : ℚ)}) :
    ∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = x.1 := by
  classical
  let A := AlgebraicHodgeSubspace V H p
  have happ : ∀ j, ∃ v ∈ A, ∀ i,
      |b.repr (b j - v) i| < 1 / (n+1 : ℚ) := by
    intro j
    by_contra hn
    let v : (Fin (n+1) → ℚ) → ClassicalHodgeFiber V H p :=
      fun a => ∑ i, a i • b i
    let I := {a : Fin (n+1) → ℚ // ∀ i,
      |b.repr (b j - v a) i| < 1 / (n+1 : ℚ)}
    let E : I → Set S := fun a => {s | v a.1 ∈ U s}
    have hsmall : ∀ a, J.negligible (E a) := by
      intro a
      by_contra h
      exact hn ⟨v a.1, returnLaw _ h, a.2⟩
    apply happrox j
    apply J.mono _ (J.natUnion E hsmall)
    rintro s ⟨x,hx,hP⟩
    have hvr : v (fun i => b.repr x i) = x := b.sum_repr x
    let a : I := ⟨fun i => b.repr x i, by rw [hvr]; exact hP⟩
    apply Set.mem_iUnion.mpr
    refine ⟨a,?_⟩
    change v (fun i => b.repr x i) ∈ U s
    rwa [hvr]
  have htop := finiteHilbertTolerance n b A happ
  intro x
  have hm : x ∈ AlgebraicHodgeSubspace V H p := by
    change x ∈ A
    rw [htop]
    trivial
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  exact hm

#print axioms originalX_sources_of_finite_hilbert_tolerance

section GlobalPermanentWave
open GSTPermanentGeometryReserve GSTPersistentDFold GSTPersistentDFoldGraph

/-- The whole dimensionless cosmos has ONE locally finite permanent
Sigma coefficient field. Each emergent projective chart has the
owner's recursive positive/negative ternary N-hole tower, and the
actual graph wave terminal equals its native cycle. -/
theorem simultaneous_recursive_tower_graph_waves
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (Z : (k : Chart) → codimensionCycles k.1.X k.2)
    (R N start L : ℕ) :
    ∃ (s : GlobalSigma)
      (chart : Chart → GSTGraphV2NonEuclidean.SevenAxes → Address)
      (n r D K : Chart → ℕ)
      (label : (k : Chart) → Fin (r k) → Address)
      (positive negative : Chart → ℕ → ℕ),
      ∀ k, 0 < D k ∧ Function.Injective (label k) ∧
        s.observe k = Program.holePacket (canonicalNShape (r k)) (label k)
          (fun j => (D k : ℚ)⁻¹ * ∑ t ∈ Finset.range (K k), (3:ℚ)^t *
            (GSTNCohomologyV3.towerHoleCoefficients (positive k t) (canonicalNShape (r k)) j -
             GSTNCohomologyV3.towerHoleCoefficients (negative k t) (canonicalNShape (r k)) j)) ∧
        (GraphWave.node (program k (data k.1)) (chart k) R N start L
          (s.observe k,0,0) (n k)).2.2.2 = Z k := by
  classical
  have h := fun k => every_native_cycle_is_recursive_tower_graph_wave
    k (data k.1) (Z k) R N start L
  choose chart n r D K label positive negative hD hi hw using h
  let packet (k : Chart) : PermanentSigma :=
    Program.holePacket (canonicalNShape (r k)) (label k)
      (fun j => (D k : ℚ)⁻¹ * ∑ t ∈ Finset.range (K k), (3:ℚ)^t *
        (GSTNCohomologyV3.towerHoleCoefficients (positive k t) (canonicalNShape (r k)) j -
         GSTNCohomologyV3.towerHoleCoefficients (negative k t) (canonicalNShape (r k)) j))
  refine ⟨LocallyFiniteSigma.ofPackets packet,chart,n,r,D,K,label,positive,negative,?_⟩
  intro k
  refine ⟨hD k,hi k,LocallyFiniteSigma.observe_ofPackets packet k,?_⟩
  rw [LocallyFiniteSigma.observe_ofPackets]
  exact hw k

/-- Every requested Hodge section can be observed through ONE global
permanent field if actual recurrent cardinal capacity is available in
each chart. Zero-dimensional Hodge carriers require no labels. -/
theorem oneGlobalSigma_of_chart_capacity
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (J : NegligibleWorlds S)
    (hcapacity : ∀ k : Chart,
      Subsingleton (ClassicalHodgeFiber k.1 (data k.1) k.2) ∨
      ∃ (n : ℕ)
        (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber k.1 (data k.1) k.2))
        (U : S → Submodule ℚ (ClassicalHodgeFiber k.1 (data k.1) k.2)),
        (∀ x, ¬ J.negligible {s | x ∈ U s} →
          x ∈ AlgebraicHodgeSubspace k.1 (data k.1) k.2) ∧
        3^n < Nat.card (recurrentLabels J.negligible b U))
    (alpha : (k : Chart) → ClassicalHodgeFiber k.1 (data k.1) k.2)
    (R N start L : ℕ) :
    ∃ (s : GlobalSigma)
      (chart : Chart → GSTGraphV2NonEuclidean.SevenAxes → Address)
      (n : Chart → ℕ),
      ∀ k, (data k.1).cycleClass k.2
        ((GraphWave.node (program k (data k.1)) (chart k) R N start L
          (s.observe k,0,0) (n k)).2.2.2) = (alpha k).1 := by
  classical
  have hZ (k : Chart) : ∃ Z : codimensionCycles k.1.X k.2,
      (data k.1).cycleClass k.2 Z = (alpha k).1 := by
    rcases hcapacity k with hz | ⟨n,b,U,hret,hcap⟩
    · refine ⟨0,?_⟩
      rw [hz.allEq (alpha k) 0]
      simp
    · exact originalX_sources_of_cardinal_capacity n J b U hret hcap (alpha k)
  choose Z hZ using hZ
  obtain ⟨s,chart,n,r,D,K,label,pos,neg,hw⟩ :=
    simultaneous_recursive_tower_graph_waves data Z R N start L
  exact ⟨s,chart,n,fun k => by rw [(hw k).2.2.2, hZ k]⟩

#print axioms oneGlobalSigma_of_chart_capacity

#print axioms simultaneous_recursive_tower_graph_waves

end GlobalPermanentWave

#print axioms originalX_sources_of_cardinal_capacity
#print axioms originalX_sigma_of_cardinal_capacity
#print axioms originalX_cyclic_of_cardinal_capacity
#print axioms strictPermanent_cyclic_of_cardinal_capacity

end GSTCardinalTernaryGeometryReturn
