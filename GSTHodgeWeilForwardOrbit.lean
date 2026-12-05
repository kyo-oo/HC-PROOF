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
