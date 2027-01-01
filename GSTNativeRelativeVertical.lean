import GSTNativeVerticalPhasePulse
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The native normal/tangent family over its actual polynomial parameter
base. Derivations are genuinely relative to that base; the full
relative Jacobian ideal is the original maximal ideal plus every
parameter variable, with no chosen surrogate derivative rows. -/
noncomputable section
namespace GSTNativeRelativeVertical
open MvPolynomial TrivSqZeroExt GSTNativeJacobianPulse IsLocalRing
open scoped BigOperators
attribute [local instance] MvPolynomial.algebraMvPolynomial Classical.decEq Classical.propDecidable
variable {K R σ : Type*} [Field K] [CharZero K] [CommRing R] [Algebra K R]
abbrev A := MvPolynomial σ R
abbrev B := MvPolynomial σ K

def coeffDual (d:Derivation K R R) : R→+*TrivSqZeroExt (A (σ:=σ) (R:=R)) (A (σ:=σ) (R:=R)) where
  toFun a := ⟨C a,C (d a)⟩
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' := by
    intro x y
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change C (d (x+y)) = C (d x)+C (d y)
      rw [map_add,map_add]
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change C (d (x*y)) = _
      rw [d.leibniz]
      simp only [smul_eq_mul,map_add,map_mul,TrivSqZeroExt.snd_mul,op_smul_eq_smul]
      change C x * C (d y) + C y * C (d x) = (C x : A (σ:=σ) (R:=R)) • C (d y) + (MulOpposite.op (C y : A (σ:=σ) (R:=R))) • C (d x)
      simp [smul_eq_mul,op_smul_eq_smul,mul_comm]

def dualMap (d:Derivation K R R) : A (σ:=σ) (R:=R)→+*TrivSqZeroExt (A (σ:=σ) (R:=R)) (A (σ:=σ) (R:=R)) :=
  MvPolynomial.eval₂Hom (coeffDual (σ:=σ) d) (fun i=>TrivSqZeroExt.inl (X i))

theorem dual_fst (d:Derivation K R R) (f:A (σ:=σ) (R:=R)) : (dualMap d f).fst=f := by
  have h : (TrivSqZeroExt.fstHom (A (σ:=σ) (R:=R)) (A (σ:=σ) (R:=R)) (A (σ:=σ) (R:=R))).toRingHom.comp (dualMap d) = RingHom.id (A (σ:=σ) (R:=R)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [dualMap]; rfl
    · intro i; simp [dualMap]
  exact DFunLike.congr_fun h f

theorem dual_base (d:Derivation K R R) (s:B (σ:=σ) (K:=K)) :
    dualMap d (algebraMap (B (σ:=σ) (K:=K)) (A (σ:=σ) (R:=R)) s) = TrivSqZeroExt.inl (algebraMap (B (σ:=σ) (K:=K)) (A (σ:=σ) (R:=R)) s) := by
  have h : (dualMap d).comp (algebraMap (B (σ:=σ) (K:=K)) (A (σ:=σ) (R:=R))) = (TrivSqZeroExt.inlHom _ _).comp (algebraMap (B (σ:=σ) (K:=K)) (A (σ:=σ) (R:=R))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change dualMap d (MvPolynomial.map (algebraMap K R) (C a)) = TrivSqZeroExt.inl (MvPolynomial.map (algebraMap K R) (C a))
      rw [MvPolynomial.map_C]
      simp [dualMap]
      change (⟨C (algebraMap K R a),C (d (algebraMap K R a))⟩ : TrivSqZeroExt (A (σ:=σ) (R:=R)) (A (σ:=σ) (R:=R))) = _
      rw [d.map_algebraMap,map_zero]
      rfl
    · intro i
      change dualMap d (MvPolynomial.map (algebraMap K R) (X i)) = TrivSqZeroExt.inl (MvPolynomial.map (algebraMap K R) (X i))
      rw [MvPolynomial.map_X]
      simp [dualMap]
  exact DFunLike.congr_fun h s

def liftRelative (d:Derivation K R R) : Derivation (B (σ:=σ) (K:=K)) (A (σ:=σ) (R:=R)) (A (σ:=σ) (R:=R)) where
  toLinearMap := {toFun := fun f => (dualMap d f).snd
                  map_add' := by intro x y; rw [map_add,TrivSqZeroExt.snd_add]
                  map_smul' := by intro s f; change (dualMap d (s • f)).snd = s • (dualMap d f).snd; rw [Algebra.smul_def,map_mul,dual_base]; simp [Algebra.smul_def]}
  map_one_eq_zero' := by simp
  leibniz' := by intro x y; change (dualMap d (x*y)).snd = x • (dualMap d y).snd + y • (dualMap d x).snd; rw [map_mul,TrivSqZeroExt.snd_mul,dual_fst,dual_fst,op_smul_eq_smul]

@[simp] theorem liftRelative_C (d:Derivation K R R) (a:R) : liftRelative (σ:=σ) d (C a)=C (d a) := by
  change (dualMap d (C a)).snd = _; simp [dualMap]; rfl
@[simp] theorem liftRelative_X (d:Derivation K R R) (i:σ) : liftRelative (σ:=σ) d (X i)=0 := by
  change (dualMap d (X i)).snd = _; simp [dualMap]

section Potential
variable [IsLocalRing R] {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
abbrev V := MvPolynomial (Option J) R
abbrev S := MvPolynomial (Option J) K

def relPotential (z:I→R) (y:J→R) : V (R:=R) (J:=J) :=
  (∑ i,(C (z i))^2)+X none+∑ j,X (some j)*C (y j)

theorem kill_X (D:Derivation (S (K:=K) (J:=J)) (V (R:=R) (J:=J)) (V (R:=R) (J:=J))) (i:Option J) :
    D (X i)=0 := by
  have h := D.map_algebraMap (X i)
  change D (MvPolynomial.map (algebraMap K R) (X i))=0 at h
  rwa [MvPolynomial.map_X] at h

theorem rel_deriv_formula (D:Derivation (S (K:=K) (J:=J)) (V (R:=R) (J:=J)) (V (R:=R) (J:=J)))
    (z:I→R) (y:J→R) :
    D (relPotential z y) = (∑ i, (2:V (R:=R) (J:=J))*C (z i)*D (C (z i)))+∑ j,X (some j)*D (C (y j)) := by
  simp only [relPotential,map_add,map_sum,pow_two,Derivation.leibniz,smul_eq_mul,kill_X,mul_zero,zero_mul,add_zero,zero_add,two_mul,add_mul]

theorem relative_vertical_ideal (z:I→R) (y:J→R) (d:I→Derivation K R R) (e:J→Derivation K R R)
    (hspan:Ideal.span (Set.range z)=maximalIdeal R)
    (hd:∀ i k,d i (z k)=if i=k then 1 else 0) (hdy:∀ i j,d i (y j)=0)
    (hex:∀ j i,e j (z i)=0) (he:∀ j k,e j (y k)=if j=k then 1 else 0) :
    jacIdeal (relPotential z y) (fun D:Derivation (S (K:=K) (J:=J)) (V (R:=R) (J:=J)) (V (R:=R) (J:=J))=>D (relPotential z y)) =
      (maximalIdeal R).map (C (σ:=Option J)) ⊔ Ideal.span (Set.range (X (R:=R) (σ:=Option J))) := by
  let f:=relPotential z y
  let T:=jacIdeal f (fun D:Derivation (S (K:=K) (J:=J)) (V (R:=R) (J:=J)) (V (R:=R) (J:=J))=>D f)
  let M:Ideal (V (R:=R) (J:=J)) := (maximalIdeal R).map C
  let U:Ideal (V (R:=R) (J:=J)) := Ideal.span (Set.range X)
  let L:=M⊔U
  have hCz (i:I) : C (z i)∈L := (show M≤L from le_sup_left) (Ideal.mem_map_of_mem C (by rw [←hspan]; exact Ideal.subset_span ⟨i,rfl⟩))
  have hX (j:Option J) : X j∈L := (show U≤L from le_sup_right) (Ideal.subset_span ⟨j,rfl⟩)
  have hTle:T≤L := by
    apply Ideal.span_le.mpr
    rintro _ (hf|⟨D,rfl⟩)
    · obtain rfl:=Set.mem_singleton_iff.mp hf
      unfold f relPotential
      refine L.add_mem (L.add_mem ?_ (hX none)) ?_
      · apply Submodule.sum_mem
        intro i _
        rw [pow_two]
        exact L.mul_mem_right _ (hCz i)
      · apply Submodule.sum_mem
        intro j _
        exact L.mul_mem_right _ (hX (some j))
    · change D (relPotential z y) ∈ L
      rw [rel_deriv_formula]
      apply L.add_mem
      · apply Submodule.sum_mem
        intro i _
        exact L.mul_mem_right _ (L.mul_mem_left _ (hCz i))
      · apply Submodule.sum_mem
        intro j _
        exact L.mul_mem_right _ (hX (some j))
  have hn (i:I) : (liftRelative (σ:=Option J) (d i)) f = (2:V (R:=R) (J:=J))*C (z i) := by
    unfold f
    rw [rel_deriv_formula]
    simp only [liftRelative_C,hd,hdy,map_zero,mul_zero,Finset.sum_const_zero,add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have ht (j:J) : (liftRelative (σ:=Option J) (e j)) f = X (some j) := by
    unfold f
    rw [rel_deriv_formula]
    simp only [liftRelative_C,hex,he,map_zero,mul_zero,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have htwo : IsUnit (2:V (R:=R) (J:=J)) := by
    rw [←map_ofNat (algebraMap K (V (R:=R) (J:=J))) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2:K)≠0)).map _
  have hzT (i:I) : C (z i)∈T := by
    apply (Ideal.unit_mul_mem_iff_mem T htwo).mp
    rw [←hn i]
    exact row_mem _ _ (liftRelative (σ:=Option J) (d i))
  have hxT (j:J) : X (some j)∈T := by
    rw [←ht j]
    exact row_mem _ _ (liftRelative (σ:=Option J) (e j))
  have hMT : M≤T := by
    unfold M
    rw [←hspan,Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact hzT i
  have hzeroT:X none∈T := by
    have hval:f∈T := value_mem _ _
    have hsq: (∑ i,(C (z i):V (R:=R) (J:=J))^2)∈T := by
      apply Submodule.sum_mem
      intro i _
      rw [pow_two]
      exact T.mul_mem_right _ (hzT i)
    have hs: (∑ j,X (some j)*C (y j))∈T := by
      apply Submodule.sum_mem
      intro j _
      exact T.mul_mem_right _ (hxT j)
    have hh:=T.sub_mem (T.sub_mem hval hsq) hs
    change X none ∈ T
    have ee:f-(∑ i,(C (z i):V (R:=R) (J:=J))^2)-(∑ j,X (some j)*C (y j))=X none := by unfold f relPotential; abel
    rwa [ee] at hh
  have hUT:U≤T := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | none => exact hzeroT
    | some j => exact hxT j
  exact le_antisymm hTle (sup_le hMT hUT)

#print axioms liftRelative_C
#print axioms relative_vertical_ideal
end Potential
end GSTNativeRelativeVertical
