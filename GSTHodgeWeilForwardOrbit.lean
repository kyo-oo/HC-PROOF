import GSTHodgeOneSidedOrbitBridge
import GSTQuadraticBlockOrbit
import GSTWeilSeedDiscriminator

/-! On the actual variety the forward graph is already realized by the
GST geometric cycle-class spine. The analytic pullback is used only to
read off the forward spectrum by the finite-degree identity; it need
not itself be realized by the reduced native transpose point kernel. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeAnalytificationFunctoriality GSTClassicalHodgeGeometricCycleClassSpine
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ}

/-- No new point-class compatibility for the forward graph is assumed.
Its naturality is the existing proper-pushforward identity of the
geometric spine for the original V and H. -/
noncomputable def forwardGraphCertificate
    (G : GeometricCycleClassSpine V H) (f : ComplexSchemeEndomorphism V)
    (hpush : (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible)
    (Z : codimensionCycles V.X p) : OneSidedKrylovCertificate V H p where
  correspondence := (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).geometry
  cohomologyOperator :=
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
  realizesOnPoints :=
    (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).realizes_on_points
  preservesHodge := hpush
  seedCycle := Z
  seedHodge := G.algebraic_is_hodge p Z

/-- Land a cyclic graph in the exact GST weight p, once the canonical
finite-degree comparison, pullback blocks and actual native seed are given. -/
theorem forwardGraph_weight_discharge
    (G : GeometricCycleClassSpine V H) (f : ComplexSchemeEndomorphism V)
    (Z : codimensionCycles V.X p)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (b e : ClassicalHodgeFiber V H p) (D l u v : ℚ)
    (hD : D ≠ 0) (hl : l ≠ 0) (hv : v ≠ 0)
    (hdegree : ∀ a : ClassicalHodgeFiber V H p,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
        (T a).1 = D • a.1)
    (hseed : H.cycleClass p Z = (b + e).1)
    (hb : T b = l • b)
    (he : T (T e) = u • T e + v • e)
    (hgap : l * l - u * l - v ≠ 0)
    (hcover : Submodule.span ℚ ({b, e, T e} : Set (ClassicalHodgeFiber V H p)) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  have hT := GSTQuadraticBlockOrbit.surjective_of_eigen_quadratic_blocks
    T b e l u v hl hv hb he hcover
  have hpush : (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).HodgeCompatible := by
    intro a
    obtain ⟨z, hz⟩ := hT a
    change (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
      a.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)
    have hz' := congrArg (fun w : ClassicalHodgeFiber V H p =>
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator w.1) hz
    rw [← hz', hdegree z]
    exact (rationalHodgeSubspace (H.hodgeBigrading p)).smul_mem D z.2
  let K := forwardGraphCertificate G f hpush Z
  have hKS : ∀ a, K.hodgeOperator (T a) = D • a := by
    intro a
    apply Subtype.ext
    exact hdegree a
  have hKZ : K.seed = b + e := Subtype.ext hseed
  have hcyclic : K.IsKrylovCyclic := by
    exact GSTQuadraticBlockOrbit.span_of_forward_degree_dual
      K.hodgeOperator T K.hodgeOrbit b e D l u v hD hl hv hKS
      (fun _ => rfl) hKZ hb he hgap hcover
  exact ⟨singletonCertificate K, (singleton_cyclic_iff K).mpr hcyclic⟩

/-- Original-X forward graph with an arbitrary nonzero exceptional
component in the seed, rather than the preselected vector e. The source
and canonical graph degree comparison must still be constructed on X. -/
theorem forwardGraph_weight_discharge_mixed_seed
    (G : GeometricCycleClassSpine V H) (f : ComplexSchemeEndomorphism V)
    (Z : codimensionCycles V.X p)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (ambient e : ClassicalHodgeFiber V H p) (a b c : ℚ)
    (ha : a ≠ 0) (hbc : b ≠ 0 ∨ c ≠ 0)
    (hdegree : ∀ x : ClassicalHodgeFiber V H p,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
        (T x).1 = (625 : ℚ) • x.1)
    (hseed : H.cycleClass p Z = (a • ambient + (b • e + c • T e)).1)
    (hambient : T ambient = (25 : ℚ) • ambient)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({ambient, e, T e} : Set
      (ClassicalHodgeFiber V H p)) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  let x := b • e + c • T e
  have hambient' : T (a • ambient) = (25 : ℚ) • (a • ambient) := by
    rw [map_smul, hambient, smul_smul, smul_smul, mul_comm a]
  have hx : T (T x) = (-14 : ℚ) • T x + (-625 : ℚ) • x := by
    simp only [x, map_add, map_smul, he]
    module
  exact forwardGraph_weight_discharge G f Z T (a • ambient) x
    625 25 (-14) (-625) (by norm_num) (by norm_num) (by norm_num)
    hdegree hseed hambient' hx (by norm_num)
    (GSTWeilSeedDiscriminator.mixed_channel_cover T ambient e a b c ha hbc he hcover)

#print axioms forwardGraph_weight_discharge_mixed_seed
#print axioms forwardGraph_weight_discharge

end GSTHodgeProofSpine

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- Rank-one (or zero) native Hodge weights need no nontrivial correspondence.
The zero word already has a spanning orbit when its initial native class
spans. This constructs the exact existing certificate, not a Chow analogue. -/
theorem weight_of_spanning_native_seed
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hspan : Submodule.span ℚ
      ({⟨H.cycleClass p Z, hZ⟩} : Set (ClassicalHodgeFiber V H p)) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    { zeroWordCertificate V H p with seedCycle := Z, seed_hodge := hZ }
  refine ⟨C, ?_⟩
  unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  intro x hx
  have hx' : x = (⟨H.cycleClass p Z, hZ⟩ : ClassicalHodgeFiber V H p) :=
    Set.mem_singleton_iff.mp hx
  exact ⟨0, hx'.symm⟩

/-- Classical algebraic source closure of the middle Weil block, followed
by the original GST forward-graph cyclicity. The source theorem is deliberately
a separate input: this lemma does not assert Floccari--Fu on arbitrary X. -/
theorem forwardGraph_weight_of_algebraic_weil_pair
    (G : GeometricCycleClassSpine V H) (f : ComplexSchemeEndomorphism V)
    (Zb Ze : codimensionCycles V.X p)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (b e : ClassicalHodgeFiber V H p)
    (hZb : H.cycleClass p Zb = b.1)
    (hZe : H.cycleClass p Ze = e.1)
    (hdegree : ∀ x : ClassicalHodgeFiber V H p,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
        (T x).1 = (625 : ℚ) • x.1)
    (hb : T b = (25 : ℚ) • b)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({b, e, T e} : Set (ClassicalHodgeFiber V H p)) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  apply forwardGraph_weight_discharge G f (Zb + Ze) T b e
    625 25 (-14) (-625) (by norm_num) (by norm_num) (by norm_num) hdegree
  · rw [map_add, hZb, hZe] <;> rfl
  · exact hb
  · exact he
  · norm_num
  · exact hcover

/-- On a fourfold with the three-channel middle spectrum, close ALL weights
using independently constructed rank-one extremal seeds and a single
exceptional cycle. This lands the unchanged original GST law. -/
theorem gst_of_weil_middle_and_extremal_seeds
    (hMid : ∃ C : RealizedCorrespondenceKrylovCertificate V H 2, C.IsKrylovCyclic)
    (hExt : ∀ p : ℕ, p ≠ 2 →
      ∃ (Z : codimensionCycles V.X p)
        (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)),
        Submodule.span ℚ
          ({⟨H.cycleClass p Z, hZ⟩} : Set (ClassicalHodgeFiber V H p)) = ⊤) :
    GSTHodgeSingleHypothesisConditional.NativeGSTSingleFoldOrbitLaw V H := by
  intro p
  by_cases hp : p = 2
  · subst p
    exact hMid
  · obtain ⟨Z, hZ, hspan⟩ := hExt p hp
    exact weight_of_spanning_native_seed Z hZ hspan

#print axioms weight_of_spanning_native_seed
#print axioms forwardGraph_weight_of_algebraic_weil_pair
#print axioms gst_of_weil_middle_and_extremal_seeds

end GSTHodgeProofSpine
