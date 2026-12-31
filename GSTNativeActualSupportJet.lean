import GSTNativeActualPencilScreen
import GSTNativeActualPointScalar
import GSTNativeLinearAxisJacobianSheaf
import GSTNativeTangentJacobianScreen

/-! Exact geometric bridge from a rational point in a genuine native
Jacobian ideal sheaf to affine value and tangent jet conditions. -/
noncomputable section
namespace GSTNativeActualSupportJet
open AlgebraicGeometry CategoryTheory GSTNativeActualPencilScreen
open GSTNativeLinearAxisJacobianSheaf GSTNativeJacobianSmoothGlue
open GSTNativeProjectiveOverlapJacobian
variable {X : Scheme.{0}} {K : Type} [Field K]

theorem actual_zeroLocus_iff (p : Spec (.of K) ⟶ X) (U : X.affineOpens)
    (h : p (IsLocalRing.closedPoint K) ∈ U.1) (I : Ideal Γ(X,U.1)) :
    p (IsLocalRing.closedPoint K) ∈ X.zeroLocus (U := U.1) I ↔
      I ≤ RingHom.ker (actualPointEval p U h) := by
  let hU : (⊤ : (Spec (.of K) : Scheme).Opens) ≤ p ⁻¹ᵁ U.1 := by
    intro x hx
    have he : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    change p x ∈ U.1
    rw [he]
    exact h
  have hbasic (s : Γ(X,U.1)) :
      (p (IsLocalRing.closedPoint K) ∉ X.basicOpen s) ↔
        actualPointEval p U h s = 0 := by
    have h' := Scheme.basicOpen_appLE p ⊤ U.1 hU s
    rw [top_inf_eq] at h'
    rw [basicOpen_eq_of_affine'] at h'
    change PrimeSpectrum.basicOpen (actualPointEval p U h s) =
      p ⁻¹ᵁ X.basicOpen s at h'
    have hs : IsLocalRing.closedPoint K ∈ PrimeSpectrum.basicOpen (actualPointEval p U h s) ↔
        p (IsLocalRing.closedPoint K) ∈ X.basicOpen s := by
      rw [h']
      rfl
    rw [← hs]
    simp [PrimeSpectrum.mem_basicOpen, IsLocalRing.closedPoint, Ideal.eq_bot_of_prime]
  rw [Scheme.mem_zeroLocus_iff]
  constructor
  · intro hz x hx
    exact (hbasic x).mp (hz x hx)
  · intro hz x hx
    exact (hbasic x).mpr (hz hx)

/-- Actual smooth affine-chart support tested by genuine rational-point jets. -/
theorem actual_chart_jets (g : X ⟶ Spec (.of K)) [Smooth g]
    (p : Spec (.of K) ⟶ X) (hp : p ≫ g = 𝟙 _) (U : X.affineOpens)
    (h : p (IsLocalRing.closedPoint K) ∈ U.1) (f : Γ(X,U.1)) :
    letI : Algebra K Γ(X,U.1) := sectionAlgebra (baseScalar g) U.1
    let e := GSTNativeActualPointScalar.pointAlgHom g p hp U h
    letI : Algebra Γ(X,U.1) K := e.toRingHom.toAlgebra
    letI : IsScalarTower K Γ(X,U.1) K := IsScalarTower.of_algebraMap_eq fun k =>
      (e.commutes k).symm
    p (IsLocalRing.closedPoint K) ∈ X.zeroLocus (U := U.1)
      (chartJac (baseScalar g) U f) ↔ e f = 0 ∧
      ∀ d : Derivation K Γ(X,U.1) K, d f = 0 := by
  letI : Algebra K Γ(X,U.1) := sectionAlgebra (baseScalar g) U.1
  let e := GSTNativeActualPointScalar.pointAlgHom g p hp U h
  letI : Algebra Γ(X,U.1) K := e.toRingHom.toAlgebra
  letI : IsScalarTower K Γ(X,U.1) K := IsScalarTower.of_algebraMap_eq fun k =>
    (e.commutes k).symm
  letI : Algebra.Smooth K Γ(X,U.1) := (scalarMap_smooth g U).toAlgebra
  letI : Algebra.FormallySmooth K Γ(X,U.1) := (scalarMap_smooth g U).formallySmooth.toAlgebra
  letI hproj : Module.Projective Γ(X,U.1) (KaehlerDifferential K Γ(X,U.1)) := Algebra.FormallySmooth.projective_kaehlerDifferential
  rw [actual_zeroLocus_iff p U h]
  exact @GSTNativeTangentJacobianScreen.eval_intrinsic_jacobian_iff K Γ(X,U.1) _ _ (sectionAlgebra (baseScalar g) U.1) hproj e f

attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial GSTNativeLinearAxisChart

/-- In a genuine projective chart the support of the globally glued
native Jacobian sheaf is precisely the zero of the actual value and
all affine tangent derivatives at the rational point. -/
theorem native_support_iff_jets [X.IsSeparated] {σ : Type}
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    {J : Type} [Finite J] (a : J → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)
    (g : X ⟶ Spec (.of K)) [Smooth g] (n : ℕ) (f : MvPolynomial σ K)
    (hf : f.IsHomogeneous n) (i : J)
    (p : Spec (.of K) ⟶ X) (hp : p ≫ g = 𝟙 _)
    (hx : p (IsLocalRing.closedPoint K) ∈ (chart e a ha i).1) :
    letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
    let ev := GSTNativeActualPointScalar.pointAlgHom g p hp (chart e a ha i) hx
    letI : Algebra Γ(X,(chart e a ha i).1) K := ev.toRingHom.toAlgebra
    letI : IsScalarTower K Γ(X,(chart e a ha i).1) K :=
      IsScalarTower.of_algebraMap_eq fun k => (ev.commutes k).symm
    p (IsLocalRing.closedPoint K) ∈ (nativeJacobianSheaf e a ha g n f hf).support ↔
      ev (localSection e a ha i n f hf) = 0 ∧
      ∀ d : Derivation K Γ(X,(chart e a ha i).1) K,
        d (localSection e a ha i n f hf) = 0 := by
  letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
  let ev := GSTNativeActualPointScalar.pointAlgHom g p hp (chart e a ha i) hx
  letI : Algebra Γ(X,(chart e a ha i).1) K := ev.toRingHom.toAlgebra
  letI : IsScalarTower K Γ(X,(chart e a ha i).1) K :=
    IsScalarTower.of_algebraMap_eq fun k => (ev.commutes k).symm
  rw [nativeJacobianSheaf_support e a ha g n f hf i _ hx]
  exact actual_chart_jets g p hp (chart e a ha i) hx (localSection e a ha i n f hf)

#print axioms native_support_iff_jets
end GSTNativeActualSupportJet
