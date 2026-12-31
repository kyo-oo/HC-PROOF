import GSTNativeResidueSection
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Derivation.Basic

/-! Targeted native coefficient-field lift preserves independently
chosen square-zero transcendence lifts. This creates true field
derivations with prescribed tangent coordinate values, not formal rows. -/
noncomputable section
namespace GSTNativeChosenTangentLift
open GSTNativeResidueSection GSTNativeRationalSelector GSTNativeResidueRootLift
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

section Rational
variable {K Q F ι : Type*} [Field K] [CommRing Q] [Field F]
    [Algebra K Q] [Algebra K F]
theorem lift_native_rational_field_chosen (q : Q →ₐ[K] F) (hq : Function.Surjective q)
    (hn : (RingHom.ker q.toRingHom)^2 = ⊥)
    (t : ι → F) (ht : AlgebraicIndependent K t) (a : ι→Q) (ha : ∀i,q (a i)=t i) :
    ∃ j : IntermediateField.adjoin K (Set.range t) →+* Q,
      q.toRingHom.comp j = (IntermediateField.adjoin K (Set.range t)).val.toRingHom ∧
      (∀ k : K, j (algebraMap K _ k) = algebraMap K Q k) ∧
      ∀ i, j (algebraMap (Algebra.adjoin K (Set.range t)) (IntermediateField.adjoin K (Set.range t)) (ht.aevalEquiv (MvPolynomial.X i))) = a i := by
  classical
  let A := Algebra.adjoin K (Set.range t)
  let E := IntermediateField.adjoin K (Set.range t)
  let g : A →ₐ[K] Q := (MvPolynomial.aeval a).comp ht.repr
  have hg (z : A) : q (g z) = (z : F) := by
    change q (MvPolynomial.aeval a (ht.repr z)) = _
    rw [MvPolynomial.comp_aeval_apply]
    have he : (fun i => q (a i)) = t := funext ha
    rw [he,ht.aeval_repr]
  have hu (z : nonZeroDivisors A) : IsUnit (g z) := by
    apply unit_of_nonzero_reduced q.toRingHom hq hn
    change q (g z) ≠ 0
    rw [hg]
    exact fun h => nonZeroDivisors.coe_ne_zero z (Subtype.ext h)
  let j : E →+* Q := IsLocalization.lift (g := g.toRingHom) hu
  refine ⟨j, ?_, ?_, ?_⟩
  · apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext z
    change q (j (algebraMap A E z)) = (z : F)
    rw [show j (algebraMap A E z) = g z from IsLocalization.lift_eq hu z]
    exact hg z
  · intro k
    rw [IsScalarTower.algebraMap_apply K A E]
    rw [show j (algebraMap A E (algebraMap K A k)) = g (algebraMap K A k)
      from IsLocalization.lift_eq hu _]
    exact g.commutes k
  · intro i
    rw [show j (algebraMap A E (ht.aevalEquiv (MvPolynomial.X i))) = g (ht.aevalEquiv (MvPolynomial.X i)) from IsLocalization.lift_eq hu _]
    change MvPolynomial.aeval a (ht.repr (ht.aevalEquiv (MvPolynomial.X i))) = a i
    rw [show ht.repr (ht.aevalEquiv (MvPolynomial.X i)) = MvPolynomial.X i from ht.aevalEquiv.symm_apply_apply _, MvPolynomial.aeval_X]
end Rational
section CoefficientField
variable {K Q F : Type*} [Field K] [CharZero K] [CommRing Q] [Field F]
    [Algebra K Q] [Algebra K F] [Algebra.EssFiniteType K F]
theorem native_coefficient_field_section_chosen (q : Q →ₐ[K] F) (hq : Function.Surjective q)
    (hn : (RingHom.ker q.toRingHom)^2 = ⊥) {ι : Type*}
    (t : ι→F) (hB : IsTranscendenceBasis K t) (a : ι→Q) (ha : ∀i,q (a i)=t i) :
    ∃ s : F →ₐ[K] Q, q.comp s = AlgHom.id K F ∧ ∀ i,s (t i)=a i := by
  classical
  let E := IntermediateField.adjoin K (Set.range t)
  letI : Algebra.IsAlgebraic E F := hB.isAlgebraic_field
  letI : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  letI : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  letI : Algebra.IsSeparable E F := inferInstance
  obtain ⟨j,hj,hjK,hjA⟩ := lift_native_rational_field_chosen q hq hn t hB.1 a ha
  let pb := Field.powerBasisOfFiniteOfSeparable E F
  let f := minpoly E pb.gen
  let target : AdjoinRoot f ≃ₐ[E] F := AdjoinRoot.equiv' f pb
    (by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])
    (minpoly.aeval _ _)
  have htbase : target.toRingEquiv.toRingHom.comp (AdjoinRoot.of f) = algebraMap E F := by
    ext e
    change target (AdjoinRoot.of f e) = algebraMap E F e
    rw [← AdjoinRoot.algebraMap_eq]
    exact target.commutes e
  have hjbase : q.toRingHom.comp j =
      target.toRingEquiv.toRingHom.comp (AdjoinRoot.of f) := by
    rw [htbase]
    exact hj
  obtain ⟨s,hs,hse⟩ := native_separable_root_section q.toRingHom hq hn f j
    target.toRingEquiv hjbase (Algebra.IsSeparable.isSeparable E pb.gen)
  rw [htbase] at hse
  let s' : F →ₐ[K] Q :=
    { __ := s
      commutes' := by
        intro k
        rw [IsScalarTower.algebraMap_apply K E F]
        exact (RingHom.congr_fun hse (algebraMap K E k)).trans (hjK k) }
  refine ⟨s',?_,?_⟩
  · ext x
    exact RingHom.congr_fun hs x
  · intro i
    let A := Algebra.adjoin K (Set.range t)
    let e : E := algebraMap A E (hB.1.aevalEquiv (MvPolynomial.X i))
    have he : algebraMap E F e = t i := by
      dsimp only [e]
      rw [← IsScalarTower.algebraMap_apply A E F, hB.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
    rw [←he]
    exact (RingHom.congr_fun hse e).trans (hjA i)
end CoefficientField

section Derivative
variable {K F ι : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
theorem native_chosen_tangent_derivation (t:ι→F) (ht:IsTranscendenceBasis K t) (b:ι→F) :
    ∃ D:Derivation K F F, ∀ i,D (t i)=b i := by
  let q := TrivSqZeroExt.fstHom K F F
  let a : ι→TrivSqZeroExt F F := fun i=>⟨t i,b i⟩
  have hq : Function.Surjective q := fun y=>⟨TrivSqZeroExt.inl y,rfl⟩
  have hn : (RingHom.ker q.toRingHom)^2=⊥ := TrivSqZeroExt.kerIdeal_sq F F
  obtain ⟨s,hs,hsA⟩:=native_coefficient_field_section_chosen q hq hn t ht a (fun _=>rfl)
  have hs' (x:F) : (s x).fst=x := congrArg (fun g:F→ₐ[K] F=>g x) hs
  let D : Derivation K F F :=
    { toLinearMap := {toFun := fun x => (s x).snd
                      map_add' := by intro x y; rw [map_add,TrivSqZeroExt.snd_add]
                      map_smul' := by
                        intro k x
                        change (s (k • x)).snd = k • (s x).snd
                        rw [Algebra.smul_def,map_mul,s.commutes,TrivSqZeroExt.snd_mul,TrivSqZeroExt.algebraMap_eq_inl']
                        simp [Algebra.smul_def]}
      map_one_eq_zero' := by simp
      leibniz' := by
        intro x y
        change (s (x*y)).snd=x • (s y).snd+y • (s x).snd
        rw [map_mul,TrivSqZeroExt.snd_mul,hs',hs']
        simp [smul_eq_mul, mul_comm, op_smul_eq_smul] }
  refine ⟨D,?_⟩
  intro i
  change (s (t i)).snd=b i
  rw [hsA i]
  rfl
end Derivative
#print axioms lift_native_rational_field_chosen
#print axioms native_coefficient_field_section_chosen
#print axioms native_chosen_tangent_derivation
end GSTNativeChosenTangentLift
