import GSTHodgeOneSidedOrbitBridge
import GSTQuadraticBlockOrbit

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

#print axioms forwardGraph_weight_discharge

end GSTHodgeProofSpine
