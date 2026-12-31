import GSTNativeGeometricPerturbBank
import GSTNativeProjectiveScalar
import GSTNativeActualPointScalar
import GSTNativeActualHomogeneousLength

/-! Full jets of the genuine fixed off-bank perturbation family, with
both scalar structure and point evaluation supplied by actual morphisms
over the prescribed base field, not imposed as separate receipts. -/
noncomputable section
namespace GSTNativeActualOffBankJets
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeEmbeddedProjectiveJets GSTNativeAffineDerivationJets
open GSTNativeGeometricPerturbBank GSTNativeGlobalPerturbBank
open GSTNativeProjectiveScalar GSTNativeActualPointScalar GSTNativeSchemeLocalUnitPulse
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {σ K : Type} [Field K] [Fintype σ] [DecidableEq σ]
variable {X : Scheme.{0}} {e : X ⟶ Proj (grade (σ:=σ) (K:=K))} {B : Finset X}

abbrev standardChart (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e] (a : σ) : X.affineOpens :=
  ⟨embeddedU X e a, (Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X K a) zero_lt_one).preimage e⟩

theorem standard_scalar_compatibility
    (g : X ⟶ Spec (.of K)) (hover : e ≫ projectiveBase = g) (a : σ) :
    (actualChartMap X e a).comp (GSTNativeProjectiveChartGeneration.chartScalar a) =
      nativeAffineScalar g (embeddedU X e a) := by
  exact actual_scalar_compatibility X e g hover (MvPolynomial.X a) (isHomogeneous_X K a)

theorem standard_eval_compatibility [IsClosedImmersion e]
    (g : X ⟶ Spec (.of K)) (p : Spec (.of K) ⟶ X) (hp : p ≫ g = 𝟙 _)
    (a : σ) (hx : p (IsLocalRing.closedPoint K) ∈ embeddedU X e a) :
    letI : Algebra K (embeddedA X e a) := (nativeAffineScalar g (embeddedU X e a)).toAlgebra
    (pointAlgHom g p hp (standardChart e a) hx).toRingHom =
      GSTNativeNormalizedGenerator.rationalEval p (embeddedU X e a) hx := by
  rfl

theorem actual_off_bank_full_jets [IsClosedImmersion e]
    (G : GeometricBank X e B) (N : ℕ) (hN : ∀ i, 4*G.d i+1 ≤ N)
    (g : X ⟶ Spec (.of K)) (hover : e ≫ projectiveBase = g)
    (a : σ) (p : Spec (.of K) ⟶ X) (hp : p ≫ g = 𝟙 _)
    (hx : p (IsLocalRing.closedPoint K) ∈ embeddedU X e a)
    (hB : p (IsLocalRing.closedPoint K) ∉ (⋃ b ∈ B, closure ({b} : Set X))) :
    letI : Algebra K (embeddedA X e a) := (nativeAffineScalar g (embeddedU X e a)).toAlgebra
    let ev := pointAlgHom g p hp (standardChart e a) hx
    letI : Algebra (embeddedA X e a) K := ev.toRingHom.toAlgebra
    letI : IsScalarTower K (embeddedA X e a) K :=
      IsScalarTower.of_algebraMap_eq fun k => (ev.commutes k).symm
    ∀ (v : K) (φ : Tangent (K:=K) (A:=embeddedA X e a) →ₗ[K] K),
      let s : BankIdx (I:=↥G.equations) (σ:=σ) → embeddedA X e a := fun j =>
        actualFrac X e a N (sectionAt G.g G.d N j)
          (sectionAt_homogeneous G.g G.d N G.homogeneous hN j)
      ∃ t : BankIdx (I:=↥G.equations) (σ:=σ) → K,
        (∑ j, t j * ev (s j)) = v ∧
        ∀ D : Tangent (K:=K) (A:=embeddedA X e a), φ D = ∑ j, t j * D (s j) := by
  dsimp only
  letI : Algebra K (embeddedA X e a) := (nativeAffineScalar g (embeddedU X e a)).toAlgebra
  let ev := pointAlgHom g p hp (standardChart e a) hx
  letI : Algebra (embeddedA X e a) K := ev.toRingHom.toAlgebra
  letI : IsScalarTower K (embeddedA X e a) K :=
    IsScalarTower.of_algebraMap_eq fun k => (ev.commutes k).symm
  intro v φ
  exact G.off_bank_full_jets N hN a p hx hB (standard_scalar_compatibility g hover a)
    (standard_eval_compatibility g p hp a hx) v φ

end GSTNativeActualOffBankJets
#print axioms GSTNativeActualOffBankJets.standard_scalar_compatibility
#print axioms GSTNativeActualOffBankJets.standard_eval_compatibility
#print axioms GSTNativeActualOffBankJets.actual_off_bank_full_jets
