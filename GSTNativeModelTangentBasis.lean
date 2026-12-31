import GSTNativeAffineDerivationJets
import Mathlib.RingTheory.Flat.IsBaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A genuine finite relation matrix has a field-descended kernel basis;
its scalar extension spans the entire actual tangent kernel. -/
noncomputable section
namespace GSTNativeModelTangentBasis
open scoped BigOperators
open Algebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

def extendCoords : (ι → F) →ₗ[F] (ι → E) :=
  (Algebra.linearMap F E).compLeft ι

theorem extendCoords_baseChange : IsBaseChange E (extendCoords (F:=F) (E:=E) (ι:=ι)) := by
  exact IsBaseChange.finitePow ι (IsBaseChange.linearMap F E)

def extendKernel (J : Matrix σ ι F) :
    LinearMap.ker J.mulVecLin →ₗ[F]
      LinearMap.ker (J.map (algebraMap F E)).mulVecLin where
  toFun x := ⟨extendCoords x.1, by
    rw [LinearMap.mem_ker] at *
    ext s
    change (∑ i, algebraMap F E (J s i) * algebraMap F E (x.1 i)) = 0
    have hx : (∑ i, J s i * x.1 i) = 0 := congrFun x.2 s
    simpa only [map_sum, map_mul, map_zero] using congrArg (algebraMap F E) hx⟩
  map_add' _ _ := by ext; simp [extendCoords]
  map_smul' _ _ := by ext; simp [extendCoords, Algebra.smul_def]

theorem extendKernel_baseChange (J : Matrix σ ι F) :
    IsBaseChange E (extendKernel (E:=E) J) := by
  apply IsBaseChange.of_left_exact E (extendKernel J)
    (extendCoords (F:=F) (E:=E) (ι:=ι)) (extendCoords (F:=F) (E:=E) (ι:=σ))
    (f:= (LinearMap.ker J.mulVecLin).subtype) (g:=J.mulVecLin)
    (f':=(LinearMap.ker (J.map (algebraMap F E)).mulVecLin).subtype)
    (g':=(J.map (algebraMap F E)).mulVecLin)
  · rfl
  · ext x s
    simp [extendCoords, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite]
  · exact extendCoords_baseChange
  · exact extendCoords_baseChange
  · exact LinearMap.exact_subtype_ker_map _
  · exact Subtype.val_injective
  · exact LinearMap.exact_subtype_ker_map _
  · exact Subtype.val_injective

theorem descended_kernel_basis (J : Matrix σ ι F) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) E
      (LinearMap.ker (J.map (algebraMap F E)).mulVecLin)),
      ∀ j i, ∃ x : F, (b j).1 i = algebraMap F E x := by
  let b := Module.finBasis F (LinearMap.ker J.mulVecLin)
  let bE := (extendKernel_baseChange (E:=E) J).basis b
  refine ⟨_, bE, ?_⟩
  intro j i
  refine ⟨(b j).1 i, ?_⟩
  rw [show bE j = extendKernel J (b j) by exact IsBaseChange.basis_apply _ _ _]
  rfl

end GSTNativeModelTangentBasis

namespace GSTNativeModelTangentBasis
open scoped BigOperators
open Algebra MvPolynomial GSTNativeAffineDerivationJets
variable {E A : Type*} [Field E] [CommRing A] [Algebra E A] [Algebra A E]
  [IsScalarTower E A E] [SMulCommClass A E E]
variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

variable (P : Algebra.Presentation E A ι σ)

def scalarEval : MvPolynomial ι E →+* E :=
  (algebraMap A E).comp (MvPolynomial.aeval P.val).toRingHom

def directionEval (v : ι → E) (f : MvPolynomial ι E) : E :=
  ∑ i, scalarEval P (pderiv i f) * v i

theorem directionEval_C (v : ι → E) (c : E) : directionEval P v (C c) = 0 := by
  simp [directionEval]

theorem directionEval_X (v : ι → E) (i : ι) : directionEval P v (X i) = v i := by
  simp [directionEval, pderiv_X, Pi.single_apply, apply_ite]

theorem directionEval_add (v : ι → E) (f g : MvPolynomial ι E) :
    directionEval P v (f+g) = directionEval P v f + directionEval P v g := by
  simp only [directionEval, map_add, add_mul, Finset.sum_add_distrib]

theorem directionEval_mul (v : ι → E) (f g : MvPolynomial ι E) :
    directionEval P v (f*g) =
      scalarEval P f * directionEval P v g + scalarEval P g * directionEval P v f := by
  simp only [directionEval, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

def relationJacobian : Matrix σ ι E := fun j i =>
  scalarEval P (pderiv i (P.relation j))

theorem derivation_chain (D : Tangent (K:=E) (A:=A)) (f : MvPolynomial ι E) :
    D (aeval P.val f) = directionEval P (fun i => D (P.val i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [directionEval_C]
  | add p q hp hq => rw [map_add, map_add, hp,hq,directionEval_add]
  | mul_X p i hp =>
    rw [map_mul, D.leibniz, directionEval_mul, hp, directionEval_X]
    simp [scalarEval, Algebra.smul_def]

theorem directionEval_kernel (v : LinearMap.ker (relationJacobian P).mulVecLin)
    (f : MvPolynomial ι E) (hf : aeval P.val f = 0) : directionEval P v.1 f = 0 := by
  have hrel : ∀ i, directionEval P v.1 (P.relation i) = 0 := by
    intro i
    exact congrFun v.2 i
  have hf' : f ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker]
    exact hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem p hp => obtain ⟨j,rfl⟩ := hp; exact hrel j
  | zero => simp [directionEval]
  | add p q hp hq hdp hdq => rw [directionEval_add, hdp, hdq, add_zero]
  | smul r p hp hdp =>
    have hz : aeval P.val p = 0 := by
      change p ∈ Ideal.span (Set.range P.relation) at hp
      rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker] at hp
      exact hp
    simp [smul_eq_mul, directionEval_mul, hdp, scalarEval, hz]

theorem directionEval_const_of_equal (v : LinearMap.ker (relationJacobian P).mulVecLin)
    (f g : MvPolynomial ι E) (h : aeval P.val f = aeval P.val g) :
    directionEval P v.1 f = directionEval P v.1 g := by
  have := directionEval_kernel P v (f-g) (by simp [h])
  simp only [directionEval, map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at this
  exact this

@[simp] theorem surjInv_eval (x : A) :
    aeval P.val (Function.surjInv P.aeval_val_surjective x) = x :=
  Function.rightInverse_surjInv P.aeval_val_surjective x

@[simp] theorem scalarEval_C (c : E) : scalarEval P (C c) = c := by
  change algebraMap A E (aeval P.val (C c)) = c
  rw [aeval_C]
  rw [← IsScalarTower.algebraMap_apply E A E, Algebra.algebraMap_self, RingHom.id_apply]

def liftDirection (v : LinearMap.ker (relationJacobian P).mulVecLin) :
    Tangent (K:=E) (A:=A) where
  toFun x := directionEval P v.1 (Function.surjInv P.aeval_val_surjective x)
  map_add' x y := by
    rw [← directionEval_add]
    apply directionEval_const_of_equal P v
    simp only [map_add, surjInv_eval]
  map_smul' c x := by
    change _ = c * _
    rw [← show scalarEval P (C c) = c by exact scalarEval_C P c, ← add_zero
      (scalarEval P (C c) * directionEval P v.1 (Function.surjInv P.aeval_val_surjective x)),
      ← mul_zero (scalarEval P (Function.surjInv P.aeval_val_surjective x)),
      ← directionEval_C P v.1 c, ← directionEval_mul]
    apply directionEval_const_of_equal P v
    simp [Function.rightInverse_surjInv P.aeval_val_surjective, Algebra.smul_def]
  map_one_eq_zero' := by
    change directionEval P v.1 _ = 0
    rw [← directionEval_C P v.1 1]
    apply directionEval_const_of_equal P v
    simp [surjInv_eval]
  leibniz' x y := by
    simp only [Algebra.smul_def]
    change directionEval P v.1 (Function.surjInv P.aeval_val_surjective (x*y)) =
      algebraMap A E x * directionEval P v.1 (Function.surjInv P.aeval_val_surjective y) + algebraMap A E y * directionEval P v.1 (Function.surjInv P.aeval_val_surjective x)
    rw [← show scalarEval P (Function.surjInv P.aeval_val_surjective x) = algebraMap A E x by
      simp [scalarEval, surjInv_eval],
      ← show scalarEval P (Function.surjInv P.aeval_val_surjective y) = algebraMap A E y by
      simp [scalarEval, surjInv_eval], ← directionEval_mul]
    apply directionEval_const_of_equal P v
    simp [surjInv_eval]

theorem liftDirection_eval (v : LinearMap.ker (relationJacobian P).mulVecLin)
    (f : MvPolynomial ι E) : liftDirection P v (aeval P.val f) = directionEval P v.1 f := by
  apply directionEval_const_of_equal P v
  exact Function.rightInverse_surjInv P.aeval_val_surjective _

def tangentCoordinates :
    Tangent (K:=E) (A:=A) ≃ₗ[E] LinearMap.ker (relationJacobian P).mulVecLin := by
  let T : Tangent (K:=E) (A:=A) →ₗ[E] LinearMap.ker (relationJacobian P).mulVecLin :=
    (evalCoordinates (K:=E) P.val).codRestrict _ (by
      intro D
      rw [LinearMap.mem_ker]
      ext j
      change directionEval P (fun i => D (P.val i)) (P.relation j) = 0
      rw [← derivation_chain P D, P.aeval_val_relation, map_zero])
  refine LinearEquiv.ofBijective T ⟨?_,?_⟩
  · intro D D' h
    apply coordinates_injective (K:=E) P.val (by rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]; exact P.aeval_val_surjective)
    exact congrArg Subtype.val h
  · intro v
    refine ⟨liftDirection P v, ?_⟩
    ext i
    change liftDirection P v (P.val i) = v.1 i
    rw [← aeval_X (R:=E) P.val i, liftDirection_eval, directionEval_X]

theorem tangentCoordinates_apply (D : Tangent (K:=E) (A:=A)) (i : ι) :
    (tangentCoordinates P D).1 i = D (P.val i) := rfl

end GSTNativeModelTangentBasis

namespace GSTNativeModelTangentBasis
open scoped BigOperators
open Algebra MvPolynomial GSTNativeAffineDerivationJets
variable {F E A : Type*} [Field F] [Field E] [Algebra F E]
  [CommRing A] [Algebra E A] [Algebra A E] [IsScalarTower E A E]
  [SMulCommClass A E E] [Algebra F A] [IsScalarTower F E A] [IsScalarTower F E E]
variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
variable (P : Algebra.Presentation E A ι σ) [P.HasCoeffs F]

theorem scalarEval_map (z : ι → F)
    (hz : ∀ i, algebraMap F E (z i) = algebraMap A E (P.val i))
    (f : MvPolynomial ι F) :
    scalarEval P (MvPolynomial.map (algebraMap F E) f) =
      algebraMap F E (aeval z f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [scalarEval_C]
  | add f g h1 h2 => simp [h1,h2]
  | mul_X f i hf =>
    rw [map_mul, map_X, map_mul, hf, map_mul, aeval_X]
    rw [map_mul, hz]
    congr 1
    simp [scalarEval]

def modelRelationJacobian (z : ι → F) : Matrix σ ι F := fun j i =>
  aeval z (pderiv i (P.relationOfHasCoeffs F j))

theorem actual_relationJacobian_map (z : ι → F)
    (hz : ∀ i, algebraMap F E (z i) = algebraMap A E (P.val i)) :
    relationJacobian P = (modelRelationJacobian P z).map (algebraMap F E) := by
  ext j i
  change scalarEval P (pderiv i (P.relation j)) =
    algebraMap F E (aeval z (pderiv i (P.relationOfHasCoeffs F j)))
  rw [← P.map_relationOfHasCoeffs F j, pderiv_map, scalarEval_map P z hz]

theorem actual_descended_tangent_basis (z : ι → F)
    (hz : ∀ i, algebraMap F E (z i) = algebraMap A E (P.val i)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) E (Tangent (K:=E) (A:=A))),
      ∀ j i, ∃ x : F, b j (P.val i) = algebraMap F E x := by
  have h := descended_kernel_basis (E:=E) (modelRelationJacobian P z)
  rw [← actual_relationJacobian_map P z hz] at h
  obtain ⟨n,b,hb⟩ := h
  refine ⟨n,b.map (tangentCoordinates P).symm,?_⟩
  intro j i
  simpa only [Module.Basis.map_apply, ← tangentCoordinates_apply P,
    LinearEquiv.apply_symm_apply] using hb j i

end GSTNativeModelTangentBasis
#print axioms GSTNativeModelTangentBasis.actual_descended_tangent_basis
