import GSTNativeResidueRootLift
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Native coefficient field in a square-zero quotient via rational
transcendence-coordinate lifts and native finite nilpotent root correction. -/
namespace GSTNativeResidueSection
open GSTNativeRationalSelector GSTNativeResidueRootLift
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin
section Square
variable {Q F : Type*} [CommRing Q] [Field F]
theorem unit_of_nonzero_reduced (q : Q →+* F) (hq : Function.Surjective q)
    (hn : (RingHom.ker q)^2 = ⊥) (a : Q) (ha : q a ≠ 0) : IsUnit a := by
  obtain ⟨b,hb⟩ := hq ((q a)⁻¹)
  let e := 1-a*b
  have he : e ∈ RingHom.ker q := by
    change q (1-a*b)=0
    rw [map_sub,map_one,map_mul,hb,mul_inv_cancel₀ ha,sub_self]
  have hm := Ideal.mul_mem_mul he he
  rw [← pow_two,hn] at hm
  have hz : e*e = 0 := by simpa [pow_two] using hm
  apply isUnit_iff_exists_inv.mpr
  refine ⟨b*(1+e),?_⟩
  dsimp [e] at hz ⊢
  linear_combination -hz
end Square
section Rational
variable {K Q F ι : Type*} [Field K] [CommRing Q] [Field F]
    [Algebra K Q] [Algebra K F]
theorem lift_native_rational_field (q : Q →ₐ[K] F) (hq : Function.Surjective q)
    (hn : (RingHom.ker q.toRingHom)^2 = ⊥)
    (t : ι → F) (ht : AlgebraicIndependent K t) :
    ∃ j : IntermediateField.adjoin K (Set.range t) →+* Q,
      q.toRingHom.comp j = (IntermediateField.adjoin K (Set.range t)).val.toRingHom ∧
      ∀ k : K, j (algebraMap K _ k) = algebraMap K Q k := by
  classical
  choose a ha using fun i => hq (t i)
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
  refine ⟨j, ?_, ?_⟩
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
end Rational
section PolynomialReceipt
variable {R S : Type*} [CommRing R] [CommRing S]
theorem diagonal_delta (x : R) (n : ℕ) :
    deltaPow x x n = (n : R)*x^(n-1) := by
  induction n with
  | zero => simp [deltaPow]
  | succ n ih =>
    cases n with
    | zero => simp [deltaPow]
    | succ n =>
      rw [deltaPow,ih]
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring
theorem native_diagonal_derivative (f : Polynomial R) (i : R →+* S) (x : S) :
    difference f.natDegree (fun j => i (f.coeff j)) x x = f.derivative.eval₂ i x := by
  unfold difference
  rw [Finset.sum_range_succ']
  have hz : i (f.coeff 0) * deltaPow x x 0 = 0 := by simp [deltaPow]
  rw [hz,add_zero]
  by_cases h : f.natDegree = 0
  · simp [h, Polynomial.derivative_of_natDegree_zero h]
  · rw [Polynomial.eval₂_eq_sum_range' i (Polynomial.natDegree_derivative_lt h) x]
    apply Finset.sum_congr rfl
    intro j _
    rw [diagonal_delta, Polynomial.coeff_derivative, map_mul]
    simp only [Nat.add_sub_cancel, Nat.cast_succ, map_add, map_one, map_natCast]
    ring
theorem map_native_eval {T : Type*} [CommRing T]
    (f : Polynomial R) (i : R →+* S) (q : S →+* T) (x : S) :
    q (f.eval₂ i x) = f.eval₂ (q.comp i) (q x) := by
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval₂_eq_sum_range]
  simp [map_mul,map_pow,RingHom.comp_apply]
end PolynomialReceipt
section Algebraic
variable {E Q F : Type*} [Field E] [CommRing Q] [Field F]
theorem native_separable_root_section (q : Q →+* F) (hq : Function.Surjective q)
    (hn : (RingHom.ker q)^2 = ⊥) (f : Polynomial E) (i : E →+* Q)
    (target : AdjoinRoot f ≃+* F)
    (hbase : q.comp i = target.toRingHom.comp (AdjoinRoot.of f))
    (hsep : f.Separable) :
    ∃ s : F →+* Q, q.comp s = RingHom.id F ∧
      s.comp (target.toRingHom.comp (AdjoinRoot.of f)) = i := by
  let t := target.toRingHom.comp (AdjoinRoot.of f)
  let α := target (AdjoinRoot.root f)
  have hr : f.eval₂ t α = 0 := by
    change f.eval₂ (target.toRingHom.comp (AdjoinRoot.of f)) (target.toRingHom (AdjoinRoot.root f)) = 0
    rw [← map_native_eval f (AdjoinRoot.of f) target.toRingHom (AdjoinRoot.root f)]
    rw [AdjoinRoot.eval₂_root,map_zero]
  have hd : f.derivative.eval₂ t α ≠ 0 := by
    intro hd
    obtain ⟨u,v,huv⟩ := hsep
    have he := congrArg (fun p : Polynomial E => p.eval₂ t α) huv
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul,hr,hd] at he
  obtain ⟨x,hx⟩ := hq α
  obtain ⟨v,hv⟩ := hq ((f.derivative.eval₂ t α)⁻¹)
  have hfx : f.eval₂ i x ∈ RingHom.ker q := by
    change q (f.eval₂ i x) = 0
    rw [map_native_eval,hbase,hx]
    exact hr
  have hdx : q (difference f.natDegree (fun j => i (f.coeff j)) x x) =
      f.derivative.eval₂ t α := by
    rw [native_diagonal_derivative,map_native_eval,hbase,hx]
  have hvr : 1-v*difference f.natDegree (fun j => i (f.coeff j)) x x ∈ RingHom.ker q := by
    change q (1-v*difference f.natDegree (fun j => i (f.coeff j)) x x) = 0
    rw [map_sub,map_one,map_mul,hv,hdx,inv_mul_cancel₀ hd,sub_self]
  obtain ⟨L,hL,hLr⟩ := native_adjoin_root_lift f i (RingHom.ker q) 2 x v hn hfx hvr
  have hqL : q.comp L = target.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,hL,hbase]
    · change q (L (AdjoinRoot.root f)) = target (AdjoinRoot.root f)
      change q (L (AdjoinRoot.root f)-x) = 0 at hLr
      rw [map_sub, sub_eq_zero] at hLr
      exact hLr.trans hx
  refine ⟨L.comp target.symm.toRingHom, ?_, ?_⟩
  · ext z
    change q (L (target.symm z)) = z
    have he := congrArg (fun g : AdjoinRoot f →+* F => g (target.symm z)) hqL
    exact he.trans (target.apply_symm_apply z)
  · ext z
    change L (target.symm (target (AdjoinRoot.of f z))) = i z
    rw [target.symm_apply_apply]
    exact congrArg (fun g : E →+* Q => g z) hL
end Algebraic
section CoefficientField
variable {K Q F : Type*} [Field K] [CharZero K] [CommRing Q] [Field F]
    [Algebra K Q] [Algebra K F] [Algebra.EssFiniteType K F]
theorem native_coefficient_field_section (q : Q →ₐ[K] F) (hq : Function.Surjective q)
    (hn : (RingHom.ker q.toRingHom)^2 = ⊥) :
    ∃ s : F →ₐ[K] Q, q.comp s = AlgHom.id K F := by
  classical
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis K F
  let t : B → F := Subtype.val
  let E := IntermediateField.adjoin K (Set.range t)
  letI : Algebra.IsAlgebraic E F := hB.isAlgebraic_field
  letI : Algebra.EssFiniteType E F := Algebra.EssFiniteType.of_comp K E F
  letI : Module.Finite E F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  letI : Algebra.IsSeparable E F := inferInstance
  obtain ⟨j,hj,hjK⟩ := lift_native_rational_field q hq hn t hB.1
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
  refine ⟨s',?_⟩
  ext x
  exact RingHom.congr_fun hs x
end CoefficientField
section Local
open IsLocalRing
variable (K R : Type*) [Field K] [CharZero K] [CommRing R] [Algebra K R]
    [IsLocalRing R] [Algebra.EssFiniteType K R]
def actualReducedQ2 : (R ⧸ maximalIdeal R ^ 2) →ₐ[K] ResidueField R :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by decide : 2 ≠ 0))
theorem actualReducedQ2_surjective : Function.Surjective (actualReducedQ2 K R) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_self (by decide : 2 ≠ 0))
theorem actualReducedQ2_kernel_square :
    (RingHom.ker (actualReducedQ2 K R).toRingHom)^2 = ⊥ := by
  rw [show (RingHom.ker (actualReducedQ2 K R).toRingHom)^2 =
    RingHom.ker (actualReducedQ2 K R).toRingHom * RingHom.ker (actualReducedQ2 K R).toRingHom from pow_two _,
    eq_bot_iff,Ideal.mul_le]
  intro a ha b hb
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk (maximalIdeal R) x = 0 at ha
  change Ideal.Quotient.mk (maximalIdeal R) y = 0 at hb
  change Ideal.Quotient.mk (maximalIdeal R^2) x *
    Ideal.Quotient.mk (maximalIdeal R^2) y ∈ ⊥
  rw [← map_mul,Ideal.mem_bot,Ideal.Quotient.eq_zero_iff_mem,pow_two]
  exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    (Ideal.Quotient.eq_zero_iff_mem.mp hb)
theorem native_actual_local_residue_section :
    ∃ s : ResidueField R →ₐ[K] (R ⧸ maximalIdeal R ^ 2),
      (actualReducedQ2 K R).comp s = AlgHom.id K _ :=
  by
    letI : Algebra.EssFiniteType K (ResidueField R) :=
      Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ K (maximalIdeal R)) Ideal.Quotient.mk_surjective
    exact native_coefficient_field_section (actualReducedQ2 K R)
      (actualReducedQ2_surjective K R) (actualReducedQ2_kernel_square K R)
end Local
end GSTNativeResidueSection
