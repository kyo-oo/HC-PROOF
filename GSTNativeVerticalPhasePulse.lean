import GSTNativeSmoothLocalUnitPulse
import GSTNativeNormalDerivationRegularity
import GSTNativeSimultaneousSharpBank
import Mathlib.RingTheory.LocalRing.Length

/-! Intrinsic native Jacobian phase extinction. A genuine maximal-stalk
pulse is a creation event, not merely a multiplicity switch: adding any
nonzero base scalar kills its entire local quotient. An independently
present tangent-coordinate bank extends this to arbitrary simultaneous
scalar phases. No canonical Hodge class read is asserted. -/
noncomputable section
namespace GSTNativeVerticalPhasePulse
open GSTNativeJacobianPulse GSTNativeSmoothLocalUnitPulse
open IsLocalRing
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
universe u
variable {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R] [IsLocalRing R]

abbrev jac (f:R) : Ideal R := jacIdeal f (fun d:Derivation K R R=>d f)

theorem maximal_scalar_extinction (f:R) (h:jac (K:=K) f=maximalIdeal R) (t:K) :
    jac (K:=K) (f+algebraMap K R t)=if t=0 then maximalIdeal R else ⊤ := by
  classical
  by_cases ht:t=0
  · simp [ht,h]
  · rw [if_neg ht]
    have hf:f∈maximalIdeal R := by
      rw [←h]
      exact value_mem f (fun d:Derivation K R R=>d f)
    have hr : residue R f=0 := (residue_eq_zero_iff f).mpr hf
    have hn : residue R (f+algebraMap K R t)≠0 := by
      rw [map_add,hr,zero_add]
      exact (map_ne_zero ((residue R).comp (algebraMap K R))).2 ht
    have hu : IsUnit (f+algebraMap K R t) := (residue_ne_zero_iff_isUnit _).mp hn
    exact Ideal.eq_top_of_isUnit_mem _ (value_mem _ _) hu

theorem maximal_scalar_length (f:R) (h:jac (K:=K) f=maximalIdeal R) (t:K) :
    Module.length R (R ⧸ jac (K:=K) (f+algebraMap K R t))=if t=0 then 1 else 0 := by
  rw [maximal_scalar_extinction f h t]
  by_cases ht:t=0
  · rw [if_pos ht,if_pos ht]
    have hu := jacobian_length_one_of_maximal f (fun d:Derivation K R R=>d f) h
    change Module.length R (R ⧸ jac (K:=K) f)=1 at hu
    rwa [h] at hu
  · rw [if_neg ht,if_neg ht]
    exact Module.length_eq_zero


theorem maximal_of_length_one (f:R) (h:Module.length R (R ⧸ jac (K:=K) f)=1) :
    jac (K:=K) f=maximalIdeal R := by
  letI : IsSimpleModule R (R ⧸ jac (K:=K) f) := Module.length_eq_one_iff.mp h
  have hm := IsSimpleModule.annihilator_isMaximal (R:=R) (M:=R ⧸ jac (K:=K) f)
  rw [Ideal.annihilator_quotient] at hm
  exact (IsLocalRing.isMaximal_iff R).mp hm

theorem actual_unit_scalar_extinction (f:R) (h:Module.length R (R ⧸ jac (K:=K) f)=1) (t:K) :
    Module.length R (R ⧸ jac (K:=K) (f+algebraMap K R t))=if t=0 then 1 else 0 :=
  maximal_scalar_length f (maximal_of_length_one f h) t

section Tangent
variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def phasePotential (x:I→R) (y:J→R) (s:K) (t:J→K) : R :=
  (∑ i,x i^2)+algebraMap K R s+∑ j,algebraMap K R (t j)*y j

theorem phasePotential_normal (x:I→R) (y:J→R) (d:I→Derivation K R R)
    (hd:∀ i k,d i (x k)=if i=k then 1 else 0) (hy:∀ i j,d i (y j)=0)
    (s:K) (t:J→K) (i:I) : d i (phasePotential x y s t)=2*x i := by
  unfold phasePotential
  simp only [map_add,map_sum,Derivation.map_algebraMap,add_zero,pow_two,Derivation.leibniz,
    smul_eq_mul,hy,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,hd]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem phasePotential_tangent (x:I→R) (y:J→R) (d:J→Derivation K R R)
    (hx:∀ j i,d j (x i)=0) (hd:∀ j k,d j (y k)=if j=k then 1 else 0)
    (s:K) (t:J→K) (j:J) : d j (phasePotential x y s t)=algebraMap K R (t j) := by
  unfold phasePotential
  simp only [map_add,map_sum,Derivation.map_algebraMap,add_zero,pow_two,Derivation.leibniz,
    smul_eq_mul,hx,hd,mul_zero,zero_mul,add_zero,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- At the origin a genuine normal local pulse survives. Every other
parameter vector is geometrically extinguished, either through a
tangential derivative row or through the value generator itself. -/
theorem exact_multiaxis_extinction
    (x:I→R) (y:J→R) (d:I→Derivation K R R) (e:J→Derivation K R R)
    (hspan:Ideal.span (Set.range x)=maximalIdeal R)
    (hd:∀ i k,d i (x k)=if i=k then 1 else 0) (hdy:∀ i j,d i (y j)=0)
    (hex:∀ j i,e j (x i)=0) (he:∀ j k,e j (y k)=if j=k then 1 else 0)
    (s:K) (t:J→K) :
    jac (K:=K) (phasePotential x y s t)=if s=0 ∧ t=0 then maximalIdeal R else ⊤ := by
  classical
  have htwo : IsUnit (2:R) := by
    have h : IsUnit (2:K) := isUnit_iff_ne_zero.mpr (by norm_num)
    rw [←map_ofNat (algebraMap K R) 2]
    exact h.map _
  have h0 : jac (K:=K) (phasePotential x y (0:K) (0:J→K))=maximalIdeal R := by
    have hxm (i:I) : x i∈maximalIdeal R := by rw [←hspan]; exact Ideal.subset_span ⟨i,rfl⟩
    have hq : (∑ i,x i^2)∈maximalIdeal R := by
      apply Submodule.sum_mem
      intro i _
      rw [pow_two]
      exact (maximalIdeal R).mul_mem_right _ (hxm i)
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ (hz|⟨δ,rfl⟩)
      · obtain rfl:=Set.mem_singleton_iff.mp hz
        simpa [phasePotential] using hq
      · simp only [phasePotential,Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,add_zero,map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [pow_two,δ.leibniz]
        simp only [smul_eq_mul]
        exact (maximalIdeal R).add_mem ((maximalIdeal R).mul_mem_right _ (hxm i)) ((maximalIdeal R).mul_mem_right _ (hxm i))
    · rw [←hspan]
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (Ideal.unit_mul_mem_iff_mem _ htwo).mp
      rw [←phasePotential_normal x y d hd hdy (0:K) (0:J→K) i]
      exact row_mem _ _ (d i)
  by_cases ht:t=0
  · subst t
    by_cases hs:s=0
    · subst s; simpa using h0
    · rw [if_neg (by simp [hs])]
      have hq : phasePotential x y s (0:J→K) = phasePotential x y (0:K) (0:J→K) + algebraMap K R s := by simp [phasePotential]
      rw [hq,maximal_scalar_extinction _ h0,if_neg hs]
  · rw [if_neg (by simp [ht])]
    obtain ⟨j,hj⟩ : ∃ j,t j≠0 := by
      by_contra h
      push_neg at h
      exact ht (funext h)
    have hu : IsUnit (algebraMap K R (t j)) := (isUnit_iff_ne_zero.mpr hj).map _
    refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
    rw [←phasePotential_tangent x y e hex he s t j]
    exact row_mem _ _ (e j)

end Tangent

#print axioms maximal_of_length_one
#print axioms actual_unit_scalar_extinction
#print axioms exact_multiaxis_extinction
end GSTNativeVerticalPhasePulse
