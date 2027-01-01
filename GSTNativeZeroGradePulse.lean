import GSTNativeActualHomogeneousLength
import GSTNativeActualPrimeBank
import GSTNativeAugmentedAxisCover
import GSTNativePrimeJetBank
import Mathlib.RingTheory.KrullDimension.Zero

/-! Grade zero uses genuine zero/nonzero local field values rather than
a length-two jump. There is one finite bank of all coheight-zero points. -/
noncomputable section
namespace GSTNativeZeroGradePulse
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeActualPrimeBank GSTNativeAugmentedAxisCover
open GSTNativeLinearAxisJacobianSheaf GSTNativePulseCycleAssembly
open GSTNativeJacobianPulse GSTNativeProjectiveOverlapJacobian
open TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq Classical.propDecidable
universe u

theorem coheight_zero_generic {X : Scheme.{u}} (x : X)
    (hx : Order.coheight x = 0) : x ∈ genericPoints X := by
  have hmax : IsMax x := Order.coheight_eq_zero.mp hx
  show closure ({x} : Set X) ∈ irreducibleComponents X
  refine ⟨IsIrreducible.closure isIrreducible_singleton, ?_⟩
  intro W hWirr hleW
  obtain ⟨γ, hγ⟩ : ∃ γ : X, IsGenericPoint γ (closure (W : Set X)) :=
    QuasiSober.sober (IsIrreducible.closure hWirr) isClosed_closure
  have hxW : x ∈ closure (W : Set X) :=
    subset_closure (hleW (subset_closure (Set.mem_singleton x)))
  have hxγ : x ≤ γ := hγ.specializes hxW
  have hγx : γ ≤ x := hmax hxγ
  have hxeq : x = γ := (inseparable_iff_eq).mp
    (le_antisymm (show nhds x ≤ nhds γ from hγx) (show nhds γ ≤ nhds x from hxγ))
  have hclos : closure (W : Set X) = closure ({x} : Set X) := by
    rw [hxeq]
    exact hγ.def.symm
  exact subset_closure.trans (by rw [hclos])

theorem finite_coheight_zero (X : Scheme.{u}) [IsNoetherian X] :
    {x : X | Order.coheight x = 0}.Finite :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).subset
    (fun x hx => coheight_zero_generic x hx)

/-- One affine function vanishes precisely on the selected primes. -/
theorem finite_prime_zero_mask {R I : Type*} [CommRing R] [Fintype I]
    (P : I → Ideal R) (hp : ∀ i, (P i).IsPrime)
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (keep : I → Prop) :
    ∃ v : R, ∀ i, v ∈ P i ↔ keep i := by
  obtain ⟨u,hu,hcross⟩ := GSTNativePrimeJetBank.finite_prime_separators P hp hincomp
  refine ⟨∑ j ∈ Finset.univ.filter (fun j => ¬ keep j), u j, ?_⟩
  intro i
  by_cases hi : keep i
  · simp only [hi, iff_true]
    apply Submodule.sum_mem
    intro j hj
    exact hcross j i (fun he => (Finset.mem_filter.mp hj).2 (he.symm ▸ hi))
  · simp only [hi, iff_false]
    intro hz
    apply hu i
    have hmem : i ∈ Finset.univ.filter (fun j => ¬ keep j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hother : (∑ j ∈ (Finset.univ.filter (fun j => ¬ keep j)).erase i, u j) ∈ P i := by
      apply Submodule.sum_mem
      intro j hj
      exact hcross j i (Finset.mem_erase.mp hj).1
    rw [← Finset.sum_erase_add _ _ hmem] at hz
    simpa using (P i).sub_mem hz hother

/-- A finite family of incomparable prime ideals admits a single affine
function vanishing at exactly one designated prime. -/
theorem finite_prime_zero_selector {R I : Type*} [CommRing R] [Fintype I]
    (P : I → Ideal R) (hp : ∀ i, (P i).IsPrime)
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (w : I) :
    ∃ v : R, ∀ i, v ∈ P i ↔ i = w :=
  finite_prime_zero_mask P hp hincomp (fun i => i = w)

/-- In a genuine local field, a zero normalized function yields unit length;
a nonzero function gives the unit ideal and zero length. -/
theorem field_jacobian_length {K R : Type u} [Field K] [CommRing R]
    [IsLocalRing R] [Algebra K R] (hf : IsField R) (v : R) :
    Module.length R (R ⧸ intrinsicJacobian (K:=K) v) =
      if v = 0 then 1 else 0 := by
  by_cases hv : v = 0
  · subst v
    simp only [if_pos rfl]
    have hJ : intrinsicJacobian (K:=K) (0 : R) = ⊥ := by
      apply le_antisymm _ bot_le
      apply Ideal.span_le.mpr
      intro x hx
      rcases hx with hx | ⟨d,rfl⟩
      · simpa using hx
      · simp
    rw [hJ, ← IsLocalRing.isField_iff_maximalIdeal_eq.mp hf]
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R,inferInstance,⟨LinearEquiv.refl R _⟩⟩
  · simp only [if_neg hv]
    have hJ : intrinsicJacobian (K:=K) v = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (value_mem v (fun d : Derivation K R R => d v)) (by
        apply (IsLocalRing.residue_ne_zero_iff_isUnit v).mp
        intro h
        rw [IsLocalRing.residue_eq_zero_iff,
          IsLocalRing.isField_iff_maximalIdeal_eq.mp hf] at h
        exact hv h)
    rw [hJ]
    exact Module.length_eq_zero

/-- A nilpotent cannot have a unit derivative over a characteristic-zero
field. Differentiate its least vanishing power and cancel actual units. -/
theorem nilpotent_derivative_not_unit {K R : Type u} [Field K] [CharZero K]
    [CommRing R] [Nontrivial R] [Algebra K R] (δ : Derivation K R R)
    {x : R} (hx : IsNilpotent x) : ¬ IsUnit (δ x) := by
  intro hd
  let N := Nat.find hx
  have hN : x ^ N = 0 := Nat.find_spec hx
  have hp : 0 < N := by
    by_contra! h
    have hzero : N = 0 := by omega
    rw [hzero,pow_zero] at hN
    exact one_ne_zero hN
  have h := congrArg (fun z => δ z) hN
  rw [δ.leibniz_pow, map_zero, smul_eq_mul, nsmul_eq_mul] at h
  have hu : IsUnit (N : R) := by
    have hk : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simpa using hk.isUnit.map (algebraMap K R)
  have hmul : (x ^ (N-1)) * ((N:R) * δ x) = 0 := by
    rw [show x^(N-1)*((N:R)*δ x) = (N:R)*(x^(N-1)*δ x) by ring]
    exact h
  have hzero : x ^ (N-1) = 0 := (hu.mul hd).mul_left_inj.mp
    (by simpa using hmul : x ^ (N-1) * ((N:R)*δ x) = 0 * ((N:R)*δ x))
  have hn : N-1 < Nat.find hx := by
    change N-1 < N
    omega
  exact (Nat.find_min hx hn) hzero

open IsLocalRing in
/-- The native normal-derivative construction itself forces any dimensional
zero smooth characteristic-zero local ring to be a field. No separate
reducedness receipt is required. -/
theorem smooth_zero_local_field {K R : Type u} [Field K] [CharZero K]
    [CommRing R] [Algebra K R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra.EssFiniteType K R] [Algebra.FormallySmooth K R]
    [Ring.KrullDimLE 0 R] : IsField R := by
  obtain ⟨x,δ,hspan,hδ⟩ :=
    GSTNativeSmoothLocalUnitPulse.native_normal_parameters_derivations (K:=K) (R:=R)
  have hnone : ∀ i : Fin (Module.finrank (ResidueField R) (CotangentSpace R)), False := by
    intro i
    have hx : x i ∈ maximalIdeal R := by rw [← hspan]; exact Ideal.subset_span ⟨i,rfl⟩
    have hnil := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr hx
    have hD : IsUnit (δ i (x i)) := (residue_ne_zero_iff_isUnit _).mp (by rw [hδ i i]; simp)
    exact nilpotent_derivative_not_unit (δ i) hnil hD
  apply IsLocalRing.isField_iff_maximalIdeal_eq.mpr
  rw [← hspan]
  apply le_antisymm _ bot_le
  apply Ideal.span_le.mpr
  rintro z ⟨i,rfl⟩
  exact (hnone i).elim

end GSTNativeZeroGradePulse

namespace GSTNativeZeroGradePulse
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeActualPrimeBank GSTNativeAugmentedAxisCover
open GSTNativeLinearAxisJacobianSheaf GSTNativePulseCycleAssembly
open GSTNativeJacobianPulse GSTNativeProjectiveOverlapJacobian
open GSTNativeActualHomogeneousLength GSTNativeSchemeLocalUnitPulse
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq Classical.propDecidable
universe v
variable {K : Type v} [Field K] [CharZero K]
variable {X : Scheme.{v}}

theorem actual_zero_grade_local_field (g : X ⟶ Spec (.of K)) [Smooth g]
    (x : X) (hx : Order.coheight x = 0) : IsField (X.presheaf.stalk x) := by
  letI : Algebra K (X.presheaf.stalk x) := (nativeStalkScalar g x).toAlgebra
  obtain ⟨ht,hs,hn,hl⟩ := nativeStalkScalar_properties g x
  letI : Algebra.EssFiniteType K (X.presheaf.stalk x) := RingHom.essFiniteType_algebraMap.mp ht
  letI : Algebra.FormallySmooth K (X.presheaf.stalk x) := RingHom.formallySmooth_algebraMap.mp hs
  letI : IsNoetherianRing (X.presheaf.stalk x) := hn
  letI : IsLocalRing (X.presheaf.stalk x) := hl
  have hdim : ringKrullDim (X.presheaf.stalk x) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight x,hx]
    rfl
  letI : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  exact smooth_zero_local_field (K:=K)

theorem actual_zero_grade_chart_field (g : X ⟶ Spec (.of K)) [Smooth g]
    {U : X.Opens} (hU : IsAffineOpen U) (x : U) (hx : Order.coheight (x : X) = 0) :
    IsField (Localization.AtPrime (chartPrime hU x)) :=
  (primeStalkEquiv hU x).toRingEquiv.isField (actual_zero_grade_local_field g x hx)

theorem zero_grade_chart_value {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    (hfield : IsField (Localization.AtPrime (chartPrime hU x))) (v : Γ(X,U)) :
    algebraMap Γ(X,U) (Localization.AtPrime (chartPrime hU x)) v = 0 ↔
      v ∈ chartPrime hU x := by
  have he := IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
  rw [← Ideal.mem_bot, ← he]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _

/-- Finitely many ordinary affine axes cover the actual projective
scheme; this pays global finiteness without a separate Neotherian premise. -/
theorem actual_projective_noetherian {σ : Type v} [Fintype σ] [Infinite K]
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (g : X ⟶ Spec (.of K)) [Smooth g] : IsNoetherian X := by
  let U : σ → X.Opens := fun a => embeddedU X e (MvPolynomial.X a)
  have hU : ∀ a, IsAffineOpen (U a) := fun a =>
    (Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X K a) zero_lt_one).preimage e
  have hcover : (⋃ a, (U a : Set X)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    exact actual_standard_axis_exists e x
  letI : CompactSpace X := ⟨by rw [← hcover]; exact isCompact_iUnion (fun a => (hU a).isCompact)⟩
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  exact { }

/-- Realize every selection of generic components in one homogeneous pulse. -/
theorem actual_zero_grade_mask {σ : Type v} [Fintype σ] [Infinite K]
    [X.IsSeparated]
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (g : X ⟶ Spec (.of K)) [Smooth g]
    (keep : X → Prop) :
    ∃ (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1)
      (N : ℕ) (F : MvPolynomial σ K) (hF : F.IsHomogeneous N),
      ∀ x : X, Order.coheight x = 0 →
        stalkLength (nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N F hF) x =
          if keep x then 1 else 0 := by
  classical
  letI : IsNoetherian X := actual_projective_noetherian e g
  let B := {x : X // Order.coheight x = 0}
  letI : Finite B := Set.finite_coe_iff.mp (finite_coheight_zero X)
  letI : Fintype B := Fintype.ofFinite _
  obtain ⟨a,ha,hbank⟩ := actual_bank_common_axis X e (fun b : B => (b : X))
  let U := embeddedU X e a
  let hU : IsAffineOpen U :=
    (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let y : B → U := fun b => ⟨b,hbank b⟩
  let P : B → Ideal Γ(X,U) := fun b => chartPrime hU (y b)
  have hinc (i j : B) (hij : i ≠ j) : ¬ P j ≤ P i :=
    chartPrime_incomparable hU (y j) (y i) j.2 i.2
      (fun h => hij (Subtype.ext (congrArg Subtype.val h).symm))
  obtain ⟨v,hv⟩ := finite_prime_zero_mask P (fun b => inferInstanceAs (P b).IsPrime) hinc (fun i => keep (i : X))
  obtain ⟨N,hN⟩ := actual_linear_axis_pencil X e a ha v 0
  obtain ⟨F,G,hF,hG,hFv,_,_⟩ := hN N le_rfl
  refine ⟨a,ha,N,F,hF,?_⟩
  intro x hx
  let b : B := ⟨x,hx⟩
  let Q : PrimeSpectrum Γ(X,U) := hU.primeIdealOf (y b)
  have HQ : hU.fromSpec Q = x := hU.fromSpec_primeIdealOf (y b)
  have hfield : IsField (Localization.AtPrime Q.asIdeal) :=
    actual_zero_grade_chart_field g hU (y b) hx
  have he : ((chart e (axes a) (axes_homogeneous a ha) none).2.fromSpec Q) = x := HQ
  rw [← he, homogeneous_stalkLength e (axes a) (axes_homogeneous a ha) g N F hF none Q,
    localSection_eq_actualFrac]
  letI : Algebra K Γ(X,U) := (nativeAffineScalar g U).toAlgebra
  change Module.length (Localization.AtPrime Q.asIdeal)
      ((Localization.AtPrime Q.asIdeal) ⧸ intrinsicJacobian (K:=K)
        (algebraMap Γ(X,U) (Localization.AtPrime Q.asIdeal) (actualFrac X e a ha N F hF))) =
    if keep (hU.fromSpec Q) then 1 else 0
  rw [hFv,field_jacobian_length hfield,HQ]
  have hvalue : algebraMap Γ(X,U) (Localization.AtPrime Q.asIdeal) v = 0 ↔ keep x := by
    change algebraMap Γ(X,U) (Localization.AtPrime (chartPrime hU (y b))) v = 0 ↔ keep x
    rw [zero_grade_chart_value hU (y b) hfield]
    change v ∈ P b ↔ keep x
    exact hv b
  by_cases h : keep x
  · rw [if_pos h, if_pos (hvalue.mpr h)]
  · rw [if_neg h, if_neg (fun hv => h (hvalue.mp hv))]

/-- Homogeneous numerator selection at all actual generic component points
on any noetherian original smooth projective scheme. The actual grade-zero
Jacobian length of the resulting section is one at the specified component
and zero at every other grade-zero point. No pure support condition at
higher-grade points is asserted or needed. -/
theorem actual_zero_grade_pulse {σ : Type v} [Fintype σ] [Infinite K]
    [X.IsSeparated]
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (g : X ⟶ Spec (.of K)) [Smooth g]
    (w : X) (hw : Order.coheight w = 0) :
    ∃ (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1)
      (N : ℕ) (F : MvPolynomial σ K) (hF : F.IsHomogeneous N),
      ∀ x : X, Order.coheight x = 0 →
        stalkLength (nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N F hF) x =
          if x = w then 1 else 0 :=
  actual_zero_grade_mask e g (fun x => x = w)

/-- Exact genuine codimension-zero atom from the whole finite
coheight-zero section of an actual global homogeneous Jacobian pulse.
All generic component coefficients are measured true stalk lengths. -/
theorem actual_zero_grade_atom {σ : Type v} [Fintype σ] [Infinite K]
    [X.IsSeparated]
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (g : X ⟶ Spec (.of K)) [Smooth g]
    (w : X) (hw : Order.coheight w = 0) :
    ∃ (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1)
      (N : ℕ) (F : MvPolynomial σ K) (hF : F.IsHomogeneous N) (S : Finset X),
      (∀ x : X, x ∈ S ↔ Order.coheight x = 0) ∧
      pulseCycle (nativeJacobianSheaf e (axes ell) (axes_homogeneous ell hell) g N F hF) S =
        Function.locallyFinsuppWithin.single w (1 : ℚ) := by
  classical
  obtain ⟨ell,hell,N,F,hF,hweights⟩ := actual_zero_grade_pulse e g w hw
  letI : IsNoetherian X := actual_projective_noetherian e g
  let S : Finset X := (finite_coheight_zero X).toFinset
  have hS : ∀ x : X, x ∈ S ↔ Order.coheight x = 0 := by
    intro x
    exact Set.Finite.mem_toFinset _
  refine ⟨ell,hell,N,F,hF,S,hS,?_⟩
  ext x
  change bankCycle S _ x = Function.locallyFinsuppWithin.single w (1 : ℚ) x
  rw [bankCycle_apply]
  by_cases hx : x ∈ S
  · rw [if_pos hx,hweights x ((hS x).mp hx)]
    by_cases h : x = w
    · subst x
      simp
    · simp [h]
  · have hn : x ≠ w := fun h => hx (h ▸ (hS w).mpr hw)
    simp [hx, hn, Ne.symm hn]

#print axioms actual_zero_grade_atom
#print axioms finite_coheight_zero
#print axioms finite_prime_zero_selector
#print axioms field_jacobian_length
#print axioms smooth_zero_local_field
#print axioms actual_zero_grade_pulse
end GSTNativeZeroGradePulse
