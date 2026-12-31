import GSTNativeAffineDerivationJets
import GSTNativeClosedPointScreen
import GSTNativeUniformJetScreen
import GSTNativeFaithfulChartDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import GSTNativeIntrinsicPointDimension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace GSTNativeActualPencilScreen
open Cardinal Algebra
open scoped IntermediateField.algebraAdjoinAdjoin

theorem actual_model_eval_field_trdeg_bound {k E A : Type} [Field k] [Field E]
    [Algebra k E] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (ev : A →ₐ[k] E) (n : ℕ) (hd : ringKrullDim A ≤ n) :
    trdeg k (IntermediateField.adjoin k (Set.range ev)) ≤ (n : Cardinal) := by
  have hR : Algebra.adjoin k (Set.range ev) = ev.range := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro a ha
      exact ha
    · intro a ha
      exact Algebra.subset_adjoin ha
  have hD : ringKrullDim ev.range ≤ n := by
    rw [← ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange ev).toRingEquiv]
    exact (ringKrullDim_quotient_le _).trans hd
  letI : Algebra.FiniteType k ev.range :=
    Algebra.FiniteType.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  have h := GSTNativeIntrinsicPointDimension.finite_type_domain_trdeg_bound (k := k) n hD
  rw [← trdeg_add_eq k (Algebra.adjoin k (Set.range ev)),
    trdeg_eq_zero (R := Algebra.adjoin k (Set.range ev)), add_zero, hR]
  exact h
end GSTNativeActualPencilScreen

noncomputable section
namespace GSTNativeActualPencilScreen
open Cardinal Algebra AlgebraicGeometry CategoryTheory
open scoped TensorProduct BigOperators

variable {X : Scheme.{0}} {k E : Type} [Field k] [Field E] [Algebra k E]

set_option backward.isDefEq.respectTransparency.types false in
def actualPointEval (p : Spec (.of E) ⟶ X) (U : X.affineOpens)
    (h : p (IsLocalRing.closedPoint E) ∈ (U : X.Opens)) : Γ(X,U) →+* E :=
  ((p.appLE U ⊤ (by
    intro x hx
    have he : x = IsLocalRing.closedPoint E := Subsingleton.elim _ _
    simpa [he] using h)) ≫ (Scheme.ΓSpecIso (.of E)).hom).hom

/-- The model is authenticated by an actual tensor/base-change chart equivalence,
    actual chart membership, and scalar agreement at the genuine point. -/
structure ActualPointModel (p : Spec (.of E) ⟶ X) where
  U : X.affineOpens
  hU : p (IsLocalRing.closedPoint E) ∈ (U : X.Opens)
  (A : Type)
  [commRing : CommRing A]
  [alg : Algebra k A]
  [finType : Algebra.FiniteType k A]
  chartIso : (A ⊗[k] E) ≃+* Γ(X,U)
  scalarAgree : ∀ a : k, actualPointEval p U hU
    (chartIso (algebraMap A (A ⊗[k] E) (algebraMap k A a))) = algebraMap k E a

attribute [instance] ActualPointModel.commRing ActualPointModel.alg ActualPointModel.finType

def ActualPointModel.eval {p : Spec (.of E) ⟶ X} (M : ActualPointModel (k := k) p) :
    M.A →ₐ[k] E :=
  { toRingHom := (actualPointEval p M.U M.hU).comp
      (M.chartIso.toRingHom.comp (algebraMap M.A (M.A ⊗[k] E)))
    commutes' := M.scalarAgree }

def ActualPointModel.pointField {p : Spec (.of E) ⟶ X}
    (M : ActualPointModel (k := k) p) : IntermediateField k E :=
  IntermediateField.adjoin k (Set.range M.eval)

theorem ActualPointModel.field_dimension {p : Spec (.of E) ⟶ X}
    (M : ActualPointModel (k := k) p) (n : ℕ) (hd : topologicalKrullDim X ≤ n) :
    trdeg k M.pointField ≤ (n : Cardinal) := by
  apply actual_model_eval_field_trdeg_bound M.eval n
  exact (GSTNativeFaithfulChartDimension.actual_chart_model_dimension_lower k E M.A _ M.chartIso).trans
      ((GSTNativeIntrinsicPointDimension.actual_affine_chart_dimension X M.U).trans hd)

/-- An actual evaluated coefficient can always be regarded as belonging to
    the point field; no independently guessed coefficient field is required. -/
theorem ActualPointModel.eval_mem_pointField {p : Spec (.of E) ⟶ X}
    (M : ActualPointModel (k := k) p) (a : M.A) : M.eval a ∈ M.pointField :=
  IntermediateField.subset_adjoin _ _ ⟨a,rfl⟩

theorem no_bad_jet_of_nonsing_pivot {m n r : ℕ} (t : Fin m → E)
    (ht : GSTNativeUniformJetScreen.UniformScreen (k := k) m t)
    (F : IntermediateField k E) (hn : trdeg k F ≤ (n : Cardinal))
    (σ : Fin (n+1) ⊕ Fin r ≃ Fin m)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (b : Fin (n+1) → F) (B : Fin (n+1) → Fin r → F)
    (hdet : A.det ≠ 0)
    (heq : ∀ i, (∑ j, (A i j : E) * t (σ (Sum.inl j))) =
      (b i : E) + ∑ j, (B i j : E) * t (σ (Sum.inr j))) : False := by
  have hleft : ∀ i j, ∑ l, A⁻¹ i l * A l j = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) F => M i j)
      (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet))
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  obtain ⟨i, hi⟩ := ht F n r σ hn A (fun i j => A⁻¹ i j) b B hleft
  exact hi (heq i)

end GSTNativeActualPencilScreen

namespace GSTNativeActualPencilScreen
open scoped BigOperators

/-- Full native evaluated row rank supplies an actual square pivot:
    the pivot partition is derived, never prescribed globally. -/
theorem exists_nonsingular_pivot {D : Type} [Field D] {m q : ℕ}
    (W : Matrix (Fin q) (Fin m) D) (hs : Function.Surjective W.mulVec) :
    ∃ (r : ℕ) (σ : Fin q ⊕ Fin r ≃ Fin m),
      Matrix.det (fun i j => W i (σ (Sum.inl j)) : Matrix (Fin q) (Fin q) D) ≠ 0 := by
  classical
  have hs' : Submodule.span D (Set.range W.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact hs
  obtain ⟨κ,a,hai,hsp,hli⟩ := exists_linearIndependent' D W.col
  rw [hs'] at hsp
  letI : Fintype κ := Fintype.ofInjective a hai
  have hc : Fintype.card κ = q := by
    have hc' := finrank_span_eq_card hli
    rw [hsp, finrank_top, Module.finrank_fin_fun] at hc'
    exact hc'.symm
  let e : Fin q ≃ κ := Fintype.equivOfCardEq (by simp [hc])
  let r := Fintype.card { i : Fin m // i ∉ Set.range a }
  let e' : Fin r ≃ { i : Fin m // i ∉ Set.range a } := (Fintype.equivFin _).symm
  let σ : Fin q ⊕ Fin r ≃ Fin m :=
    (Equiv.sumCongr (e.trans (Equiv.ofInjective a hai)) e').trans
      (Equiv.sumCompl (· ∈ Set.range a))
  let V : Matrix (Fin q) (Fin q) D := fun i j => W i (σ (Sum.inl j))
  have hV : V.col = W.col ∘ a ∘ e := by rfl
  have hVs : Submodule.span D (Set.range V.col) = ⊤ := by
    rw [hV, ← Function.comp_assoc, Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ]
    exact hsp
  have hsu : Function.Surjective V.mulVec := by
    change Function.Surjective V.mulVecLin
    rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
    exact hVs
  exact ⟨r,σ,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hsu))⟩
end GSTNativeActualPencilScreen

namespace GSTNativeActualPencilScreen
open Cardinal Algebra
open scoped BigOperators
variable {k E : Type} [Field k] [Field E] [Algebra k E]

/-- Descend the pivot determinant from the actual E-valued full jet map to
    its independently authenticated coefficient field. -/
theorem no_bad_jet_of_actual_full_rank {m n : ℕ} (t : Fin m → E)
    (ht : GSTNativeUniformJetScreen.UniformScreen (k := k) m t)
    (F : IntermediateField k E) (hn : trdeg k F ≤ (n : Cardinal))
    (W : Matrix (Fin (n+1)) (Fin m) F) (b : Fin (n+1) → F)
    (hs : Function.Surjective (W.map F.val).mulVec)
    (heq : ∀ i, (∑ j, (W i j : E) * t j) = (b i : E)) : False := by
  classical
  obtain ⟨r,σ,hdet⟩ := exists_nonsingular_pivot (W.map F.val) hs
  let A : Matrix (Fin (n+1)) (Fin (n+1)) F := fun i j => W i (σ (Sum.inl j))
  have hdet' : A.det ≠ 0 := by
    intro hzero
    apply hdet
    change Matrix.det (F.val.toRingHom.mapMatrix A) = 0
    rw [← F.val.toRingHom.map_det, hzero, map_zero]
  apply no_bad_jet_of_nonsing_pivot t ht F hn σ A b
    (fun i j => -(W i (σ (Sum.inr j)))) hdet'
  intro i
  have htotal := (σ.sum_comp (fun j => (W i j : E) * t j)).trans (heq i)
  rw [Fintype.sum_sum_type] at htotal
  change (∑ j, (W i (σ (Sum.inl j)) : E) * t (σ (Sum.inl j))) = _
  rw [eq_sub_of_add_eq htotal]
  simp only [sub_eq_add_neg, IntermediateField.coe_neg, neg_mul, Finset.sum_neg_distrib]

end GSTNativeActualPencilScreen

noncomputable section
namespace GSTNativeActualPencilScreen
open AlgebraicGeometry CategoryTheory Cardinal Algebra
open scoped BigOperators
variable {X : Scheme.{0}} {k E : Type} [Field k] [Field E] [Algebra k E]

theorem ActualPointModel.local_field_dimension {p : Spec (.of E) ⟶ X}
    (M : ActualPointModel (k := k) p) (n : ℕ)
    (hd : ringKrullDim Γ(X,M.U) ≤ n) :
    trdeg k M.pointField ≤ (n : Cardinal) := by
  apply actual_model_eval_field_trdeg_bound M.eval n
  exact (GSTNativeFaithfulChartDimension.actual_chart_model_dimension_lower k E M.A _ M.chartIso).trans hd

/-- The actual padded-jet response must be certified over the model-point
    field; an arbitrary E-valued derivative coordinate change is not admitted.
    The local dimension receipt is chart-specific and hence may vary from
    component to component. -/
structure ActualJetReceipt (m : ℕ) (p : Spec (.of E) ⟶ X) where
  model : ActualPointModel (k := k) p
  n : ℕ
  localDim : ringKrullDim Γ(X,model.U) ≤ n
  W : Matrix (Fin (n+1)) (Fin m) model.pointField
  b : Fin (n+1) → model.pointField
  fullJet : Function.Surjective (W.map model.pointField.val).mulVec

/-- Common perturbation of every sampled pencil level, simultaneously at all
    genuine E-points outside a closed bank and thus on the entire closed bad
    support.  The receipt at a point and sample is fixed before the bank t;
    its affine equations must follow from the actual bad support membership.
    No finiteness is needed of the sample set if all coefficient receipts
    already descend to the same countable field. -/
theorem simultaneous_fixed_pencil
    [Countable k] [IsAlgClosed E] [Uncountable E]
    (f : X ⟶ Spec (.of E)) [LocallyOfFiniteType f]
    {S : Type} (m : ℕ)
    (B : Set X) (hB : IsClosed B)
    (J : S → (Fin m → E) → Set X)
    (hJ : ∀ s t, IsClosed (J s t))
    (hjet : ∀ (p : Spec (.of E) ⟶ X), p ≫ f = 𝟙 _ →
      p (IsLocalRing.closedPoint E) ∉ B → ∀ s : S,
      ∃ R : ActualJetReceipt (k := k) m p,
      ∀ t, p (IsLocalRing.closedPoint E) ∈ J s t →
        ∀ i, (∑ j, (R.W i j : E) * t j) = (R.b i : E)) :
    ∃ t : Fin m → E, AlgebraicIndependent k t ∧ ∀ s, J s t ⊆ B := by
  obtain ⟨t,hind,hs⟩ := GSTNativeUniformJetScreen.exists_uniform_screen (k := k) (E := E) m
  refine ⟨t,hind,?_⟩
  intro s
  apply GSTNativeClosedPointScreen.support_le_bank_of_K_point_screen f _ B (hJ s t) hB
  intro p hp hj
  by_contra hb
  obtain ⟨R,hR⟩ := hjet p hp hb s
  exact no_bad_jet_of_actual_full_rank t hs R.model.pointField
    (R.model.local_field_dimension R.n R.localDim)
    R.W R.b R.fullJet (hR t hj)

end GSTNativeActualPencilScreen

#print axioms GSTNativeActualPencilScreen.actual_model_eval_field_trdeg_bound
#print axioms GSTNativeActualPencilScreen.ActualPointModel.local_field_dimension
#print axioms GSTNativeActualPencilScreen.exists_nonsingular_pivot
#print axioms GSTNativeActualPencilScreen.no_bad_jet_of_actual_full_rank
#print axioms GSTNativeActualPencilScreen.simultaneous_fixed_pencil

noncomputable section
namespace GSTNativeActualPencilScreen
open scoped BigOperators
open GSTNativeAffineDerivationJets
variable {k E A : Type} [Field k] [Field E] [Algebra k E]
  [CommRing A] [Algebra E A] [Algebra A E] [IsScalarTower E A E] [SMulCommClass A E E]

/-- Build the point-field jet matrix from actual affine section values and
    actual derivations, with independently authenticated membership in F.
    This does not assume the matrix has full rank. -/
def actualRestrictedJetMatrix {m n : ℕ} (F : IntermediateField k E)
    (g : Fin m → A) (D : Module.Basis (Fin n) E (Tangent (K := E) (A := A)))
    (hvalue : ∀ j, algebraMap A E (g j) ∈ F)
    (hderiv : ∀ i j, D i (g j) ∈ F) :
    Matrix (Fin (n+1)) (Fin m) F :=
  fun i j => Fin.cases ⟨algebraMap A E (g j), hvalue j⟩
    (fun l => ⟨D l (g j), hderiv l j⟩) i

/-- Actual value+covector surjectivity begets the full jet matrix, without
    any extra rank premise. The membership receipts exclude a non-descended
    arbitrary E-basis from being silently used. -/
theorem actualRestrictedJetMatrix_full {m n : ℕ} (F : IntermediateField k E)
    (g : Fin m → A) (D : Module.Basis (Fin n) E (Tangent (K := E) (A := A)))
    (hvalue : ∀ j, algebraMap A E (g j) ∈ F)
    (hderiv : ∀ i j, D i (g j) ∈ F)
    (hjets : ∀ v : E, ∀ φ : Tangent (K := E) (A := A) →ₗ[E] E,
      ∃ c : Fin m → E, (∑ j, c j * algebraMap A E (g j)) = v ∧
        ∀ d, φ d = ∑ j, c j * d (g j)) :
    Function.Surjective (actualRestrictedJetMatrix F g D hvalue hderiv |>.map F.val).mulVec := by
  intro y
  let φ : Tangent (K := E) (A := A) →ₗ[E] E := D.constr E (fun i => y i.succ)
  obtain ⟨c,hv,hφ⟩ := hjets (y 0) φ
  refine ⟨c, ?_⟩
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · change (∑ j, algebraMap A E (g j) * c j) = y 0
    simpa only [mul_comm] using hv
  · change (∑ j, D l (g j) * c j) = y l.succ
    have h := hφ (D l)
    rw [show φ (D l) = y l.succ by simp [φ]] at h
    simpa only [mul_comm] using h.symm

end GSTNativeActualPencilScreen
#print axioms GSTNativeActualPencilScreen.actualRestrictedJetMatrix_full

namespace GSTNativeActualPencilScreen
open GSTNativeAffineDerivationJets
variable {k E A C : Type} [Field k] [Field E] [Algebra k E]
  [CommRing A] [Algebra k A] [CommRing C] [Algebra E C] [Algebra C E]
  [IsScalarTower E C E] [SMulCommClass C E E]

/-- Only generator-level derivative descent needs checking. Every polynomial
    combination in the finite coefficient model inherits field membership. -/
theorem model_derivative_mem_of_generators {σ : Type}
    (F : IntermediateField k E) (f : A →+* C) (z : σ → A)
    (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (hscalar : ∀ c, f (algebraMap k A c) =
      algebraMap E C (algebraMap k E c))
    (hval : ∀ a, algebraMap C E (f a) ∈ F)
    (D : Tangent (K := E) (A := C))
    (hgen : ∀ i, D (f (z i)) ∈ F)
    (a : A) : D (f a) ∈ F := by
  have ha : a ∈ Algebra.adjoin k (Set.range z) := by rw [hz]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hgen i
  | algebraMap r =>
      rw [hscalar, D.map_algebraMap]
      exact F.zero_mem
  | add x y hx hy hdx hdy =>
      rw [map_add, map_add]
      exact F.add_mem hdx hdy
  | mul x y hx hy hdx hdy =>
      rw [map_mul, D.leibniz]
      simp only [Algebra.smul_def]
      exact F.add_mem (F.mul_mem (hval x) hdy) (F.mul_mem (hval y) hdx)

end GSTNativeActualPencilScreen
#print axioms GSTNativeActualPencilScreen.model_derivative_mem_of_generators
