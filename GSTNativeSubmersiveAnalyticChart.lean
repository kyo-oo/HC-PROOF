import GSTNativePolynomialAnalyticJet
import GSTNativeImplicitAnalyticTangent
import GSTNativeSubmersivePointMinor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual analytic chart at every complex point of a submersive affine
algebra presentation. The underlying local space is the polynomial zero
locus with its induced complex topology. No identification with an arbitrary
supplied AnalytificationData topology is assumed. -/
noncomputable section
open scoped BigOperators
open Filter Topology MvPolynomial
namespace GSTNativeSubmersiveAnalyticChart
open GSTNativePolynomialAnalyticJet GSTNativeImplicitAnalyticTangent GSTNativeSubmersivePointMinor

variable {ι σ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
 [CommRing A] [Algebra ℂ A]
variable (P : Algebra.SubmersivePresentation ℂ A ι σ) (e : A →ₐ[ℂ] ℂ)

abbrev FreeIndex := {i : ι // i ∉ Set.range P.map}

def splitIndex : FreeIndex P ⊕ σ ≃ ι := by
  classical
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective P.map P.map_inj)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i : ι => i ∈ Set.range P.map)))

@[simp] theorem splitIndex_inl (i : FreeIndex P) :
    splitIndex P (Sum.inl i) = i.val := rfl

@[simp] theorem splitIndex_inr (j : σ) :
    splitIndex P (Sum.inr j) = P.map j := rfl

def assemble : ((FreeIndex P → ℂ) × (σ → ℂ)) ≃L[ℂ] (ι → ℂ) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (FreeIndex P) σ (fun _ => ℂ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ι => ℂ) (splitIndex P))

@[simp] theorem assemble_inl (v : (FreeIndex P → ℂ) × (σ → ℂ)) (i : FreeIndex P) :
    assemble P v i.val = v.1 i := by
  change (assemble P v) (splitIndex P (Sum.inl i)) = _
  change (Equiv.piCongrLeft (fun _ => ℂ) (splitIndex P)
    ((Equiv.sumPiEquivProdPi (fun _ : FreeIndex P ⊕ σ => ℂ)).symm v))
      (splitIndex P (Sum.inl i)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

@[simp] theorem assemble_inr (v : (FreeIndex P → ℂ) × (σ → ℂ)) (j : σ) :
    assemble P v (P.map j) = v.2 j := by
  change (assemble P v) (splitIndex P (Sum.inr j)) = _
  change (Equiv.piCongrLeft (fun _ => ℂ) (splitIndex P)
    ((Equiv.sumPiEquivProdPi (fun _ : FreeIndex P ⊕ σ => ℂ)).symm v))
      (splitIndex P (Sum.inr j)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

def coordinates : (FreeIndex P → ℂ) × (σ → ℂ) :=
  (assemble P).symm (pointCoordinates P e)

def relations (v : (FreeIndex P → ℂ) × (σ → ℂ)) : σ → ℂ :=
  fun j => eval (assemble P v) (P.relation j)

theorem polynomial_contDiff (f : MvPolynomial ι ℂ) :
    ContDiff ℂ 1 (fun x : ι → ℂ => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (contDiff_const : ContDiff ℂ 1 (fun _ : ι → ℂ => c))
  | add f g hf hg => simpa only [map_add] using hf.add hg
  | mul_X f i hf => simpa only [map_mul,eval_X] using (hf.mul (contDiff_apply ℂ ℂ i))

theorem relations_contDiff : ContDiff ℂ 1 (relations P) := by
  exact contDiff_pi.mpr fun j =>
    (polynomial_contDiff (P.relation j)).comp (assemble P).toContinuousLinearMap.contDiff

theorem relation_deriv (v : (FreeIndex P → ℂ) × (σ → ℂ)) :
    fderiv ℂ (relations P) (coordinates P e) v =
      relationJet P.relation (pointCoordinates P e) (assemble P v) := by
  have h := (relations_haveFDerivAt P.relation
     (assemble P (coordinates P e))).comp (coordinates P e)
       (assemble P).toContinuousLinearMap.hasFDerivAt
  change HasFDerivAt (relations P) _ _ at h
  rw [h.fderiv]
  simp [coordinates, ContinuousLinearMap.comp_apply]

theorem dependent_minor_apply (b : σ → ℂ) (j : σ) :
    fderiv ℂ (relations P) (coordinates P e) (0,b) j =
      (Matrix.mulVec (fun j i => eval (pointCoordinates P e)
        (pderiv (P.map i) (P.relation j)) : Matrix σ σ ℂ) b) j := by
  classical
  rw [relation_deriv, relationJet_apply, ← (splitIndex P).sum_comp]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem dependent_isInvertible :
    ((fderiv ℂ (relations P) (coordinates P e)).comp
      (ContinuousLinearMap.inr ℂ (FreeIndex P → ℂ) (σ → ℂ))).IsInvertible := by
  let M : Matrix σ σ ℂ := fun j i => eval (pointCoordinates P e)
    (pderiv (P.map i) (P.relation j))
  have hU : IsUnit M := M.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (pointMinor P e))
  let L := (fderiv ℂ (relations P) (coordinates P e)).comp
    (ContinuousLinearMap.inr ℂ (FreeIndex P → ℂ) (σ → ℂ))
  have hL : (L : (σ → ℂ) → (σ → ℂ)) = M.mulVec := by
    funext b j
    exact dependent_minor_apply P e b j
  have hb : Function.Bijective L := by
    rw [hL]
    exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hU,
      Matrix.mulVec_surjective_iff_isUnit.mpr hU⟩
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv, ?_⟩
  ext b j
  rfl

theorem relations_zero :
    relations P (coordinates P e) = 0 := by
  ext j
  simp only [relations, coordinates, ContinuousLinearEquiv.apply_symm_apply, pointEval]
  simp [P.aeval_val_relation]

/-- The genuine relations determine the graph of a local analytic map near
the actual point. Its tangent is exactly the full algebraic relation
Jacobian kernel. -/
theorem actual_submersive_analytic_chart :
    ∃ (ψ : (FreeIndex P → ℂ) → (σ → ℂ))
      (D : (FreeIndex P → ℂ) →L[ℂ] (σ → ℂ)),
      ψ (coordinates P e).1 = (coordinates P e).2 ∧
      (∀ᶠ v in 𝓝 (coordinates P e), (∀ j, eval (assemble P v) (P.relation j) = 0) ↔
         ψ v.1 = v.2) ∧
      (∀ᶠ a in 𝓝 (coordinates P e).1, ∀ j,
        eval (assemble P (a,ψ a)) (P.relation j) = 0) ∧
      HasFDerivAt ψ D (coordinates P e).1 ∧
      (∀ v, (∀ j, ∑ i, eval (pointCoordinates P e)
         (pderiv i (P.relation j)) * assemble P v i = 0) ↔ D v.1 = v.2) := by
  obtain ⟨ψ,D,hself,hnear,hlevel,hder,hker⟩ :=
    implicit_tangent_model (relations P) (coordinates P e)
      (relations_contDiff P).contDiffAt (dependent_isInvertible P e)
  refine ⟨ψ,D,hself,?_,?_,hder,?_⟩
  · rw [relations_zero] at hnear
    filter_upwards [hnear] with v hv
    simpa only [relations, funext_iff, Pi.zero_apply] using hv
  · rw [relations_zero] at hlevel
    filter_upwards [hlevel] with v hv
    exact fun j => congrFun hv j
  · intro v
    have h := hker v.1 v.2
    rw [relation_deriv] at h
    simpa [funext_iff, relationJet_apply] using h

#print axioms dependent_isInvertible
#print axioms actual_submersive_analytic_chart
end GSTNativeSubmersiveAnalyticChart
