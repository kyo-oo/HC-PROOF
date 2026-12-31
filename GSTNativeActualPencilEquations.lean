import GSTNativeActualSupportJet
import GSTNativeProjectiveScalar

/-! # Actual homogeneous pencil equations

A true global ideal-sheaf support point pays the exact affine linear
value and derivative equations for the fixed common perturbation bank.
All chart values and derivations are on the original scheme. -/
noncomputable section
namespace GSTNativeActualPencilEquations
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeLinearAxisJacobianSheaf
open GSTNativeJacobianSmoothGlue GSTNativeProjectiveScalar
open GSTNativeActualSupportJet
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ K B : Type} [Field K] [Fintype B] {X : Scheme.{0}}

def pencil (F : MvPolynomial σ K) (P : B → MvPolynomial σ K) (t : B → K) :
    MvPolynomial σ K := F + ∑ j, C (t j) * P j

theorem pencil_homogeneous {N : ℕ} (F : MvPolynomial σ K) (hF : F.IsHomogeneous N)
    (P : B → MvPolynomial σ K) (hP : ∀ j, (P j).IsHomogeneous N)
    (t : B → K) : (pencil F P t).IsHomogeneous N := by
  unfold pencil
  apply hF.add
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  simpa using (isHomogeneous_C σ (t i)).mul (hP i)

variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
variable {J : Type} [Finite J] (a : J → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)
variable (g : X ⟶ Spec (.of K)) (hg : e ≫ projectiveBase = g)

def sectionEval (i : J) : MvPolynomial σ K →+* Γ(X,(chart e a ha i).1) :=
  (GSTNativeEmbeddedLinearAxisPencil.actualChartMap X e (a i) (ha i)).comp
    (chartEval (a i) (ha i))

set_option backward.isDefEq.respectTransparency false in
theorem sectionEval_eq (i : J) (N : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous N) :
    sectionEval e a ha i f = localSection e a ha i N f hf := by
  change GSTNativeEmbeddedLinearAxisPencil.actualChartMap X e (a i) (ha i)
    (chartEval (a i) (ha i) f) = _
  rw [chartEval_homogeneous (a i) (ha i) N f hf]
  rfl

include hg in
set_option backward.isDefEq.respectTransparency false in
theorem sectionEval_C (i : J) (t : K) :
    letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
    sectionEval e a ha i (C t) = algebraMap K Γ(X,(chart e a ha i).1) t := by
  letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
  change GSTNativeEmbeddedLinearAxisPencil.actualChartMap X e (a i) (ha i)
    (chartEval (a i) (ha i) (C t)) = _
  rw [chartEval, MvPolynomial.eval₂Hom_C]
  exact DFunLike.congr_fun (actual_scalar_compatibility X e g hg (a i) (ha i)) t

include hg in
set_option backward.isDefEq.respectTransparency false in
theorem section_pencil (i : J) {N : ℕ} (F : MvPolynomial σ K) (hF : F.IsHomogeneous N)
    (P : B → MvPolynomial σ K) (hP : ∀ j, (P j).IsHomogeneous N) (t : B → K) :
    letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
    localSection e a ha i N (pencil F P t) (pencil_homogeneous F hF P hP t) =
      localSection e a ha i N F hF + ∑ j, t j • localSection e a ha i N (P j) (hP j) := by
  letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
  simp_rw [← sectionEval_eq, pencil, map_add, map_sum, map_mul, sectionEval_C e a ha g hg,
    Algebra.smul_def]

include hg in
/- At any actual rational point in any genuine chart, whole global support
is equivalent to an affine value equation and all affine tangent equations. -/
set_option backward.isDefEq.respectTransparency false in
theorem support_iff_pencil_equations [Smooth g] [X.IsSeparated] (i : J)
    {N : ℕ} (F : MvPolynomial σ K) (hF : F.IsHomogeneous N)
    (P : B → MvPolynomial σ K) (hP : ∀ j, (P j).IsHomogeneous N)
    (p : Spec (.of K) ⟶ X) (hp : p ≫ g = 𝟙 _)
    (hx : p (IsLocalRing.closedPoint K) ∈ (chart e a ha i).1) (t : B → K) :
    letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
    let ev := GSTNativeActualPointScalar.pointAlgHom g p hp (chart e a ha i) hx
    letI : Algebra Γ(X,(chart e a ha i).1) K := ev.toRingHom.toAlgebra
    letI : IsScalarTower K Γ(X,(chart e a ha i).1) K :=
      IsScalarTower.of_algebraMap_eq fun k => (ev.commutes k).symm
    p (IsLocalRing.closedPoint K) ∈
      (nativeJacobianSheaf e a ha g N (pencil F P t) (pencil_homogeneous F hF P hP t)).support ↔
      (∑ j, ev (localSection e a ha i N (P j) (hP j)) * t j) =
        -ev (localSection e a ha i N F hF) ∧
      ∀ d : Derivation K Γ(X,(chart e a ha i).1) K,
        (∑ j, d (localSection e a ha i N (P j) (hP j)) * t j) =
          -d (localSection e a ha i N F hF) := by
  letI : Algebra K Γ(X,(chart e a ha i).1) := sectionAlgebra (baseScalar g) (chart e a ha i).1
  let ev := GSTNativeActualPointScalar.pointAlgHom g p hp (chart e a ha i) hx
  letI : Algebra Γ(X,(chart e a ha i).1) K := ev.toRingHom.toAlgebra
  letI : IsScalarTower K Γ(X,(chart e a ha i).1) K :=
    IsScalarTower.of_algebraMap_eq fun k => (ev.commutes k).symm
  have h := native_support_iff_jets e a ha g N (pencil F P t)
    (pencil_homogeneous F hF P hP t) i p hp hx
  change _ ↔ ev _ = 0 ∧ ∀ d : Derivation K Γ(X,(chart e a ha i).1) K, d _ = 0 at h
  rw [h]
  rw [section_pencil e a ha g hg i F hF P hP t]
  simp_rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm (t _), add_eq_zero_iff_eq_neg']
  constructor
  · rintro ⟨hv,hd⟩
    refine ⟨hv,?_⟩
    intro d
    have hd' := hd d
    simpa only [Derivation.map_smul, smul_eq_mul, mul_comm (t _)] using hd'
  · rintro ⟨hv,hd⟩
    refine ⟨hv,?_⟩
    intro d
    have hd' := hd d
    simpa only [Derivation.map_smul, smul_eq_mul, mul_comm (t _)] using hd'

#print axioms support_iff_pencil_equations
end GSTNativeActualPencilEquations
