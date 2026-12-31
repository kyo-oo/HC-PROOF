import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-! Exact finite marked-point first jets, using a native cubic selector
whose value and derivative vanish to second order at the opposite
marks. Genuine affine sections may then be homogenized without loss. -/
noncomputable section
namespace GSTNativeMarkedFirstJet
open scoped BigOperators
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def selector (u:R) : R := 3*u^2 - 2*u^3

theorem selector_zero (P:Ideal R) (u:R) (hu:u∈P) : selector u∈P^2 := by
  have h : u^2∈P^2 := Ideal.pow_mem_pow hu 2
  unfold selector
  exact (P^2).sub_mem ((P^2).mul_mem_left 3 h)
    ((P^2).mul_mem_left 2 (by simpa [pow_succ] using (P^2).mul_mem_right u h))

theorem selector_one (P:Ideal R) (u:R) (hu:u-1∈P) : selector u-1∈P^2 := by
  have h : (u-1)^2∈P^2 := Ideal.pow_mem_pow hu 2
  have he : selector u-1=(u-1)^2*(-2*u-1) := by unfold selector; ring
  rw [he]
  exact (P^2).mul_mem_right _ h

theorem exact_marked_jets (P:I→Ideal R) (u f:I→R)
    (hdiag:∀ i,u i-1∈P i) (hcross:∀ i j,i≠j→u i∈P j) :
    ∃ F:R,∀ i,F-f i∈(P i)^2 := by
  classical
  refine ⟨∑ j, selector (u j)*f j,?_⟩
  intro i
  have hself : (selector (u i)-1)*f i∈(P i)^2 :=
    ((P i)^2).mul_mem_right _ (selector_one (P i) (u i) (hdiag i))
  have hothers : (∑ j ∈ Finset.univ.erase i,selector (u j)*f j)∈(P i)^2 := by
    apply Submodule.sum_mem
    intro j hj
    exact ((P i)^2).mul_mem_right _ (selector_zero (P i) (u j) (hcross j i (Finset.mem_erase.mp hj).1))
  have he : (∑ j,selector (u j)*f j)-f i =
      (∑ j ∈ Finset.univ.erase i,selector (u j)*f j)+(selector (u i)-1)*f i := by
    rw [← Finset.sum_erase_add Finset.univ (fun j=>selector (u j)*f j) (Finset.mem_univ i)]
    ring
  rw [he]
  exact ((P i)^2).add_mem hothers hself

end GSTNativeMarkedFirstJet
#print axioms GSTNativeMarkedFirstJet.exact_marked_jets
noncomputable section
namespace GSTNativeMarkedFirstJet
open scoped BigOperators
variable {R I K : Type*} [CommRing R] [Field K] [Fintype I] [DecidableEq I]
variable (ev:I→R→+*K) (c:K→+*R) (hc:∀ i x,ev i (c x)=x)
include hc in
theorem normalized_separators
    (hsep:∀ i j,i≠j→∃ v:R,ev i v≠ev j v) :
    ∃ u:I→R,(∀ i,ev i (u i)=1)∧(∀ i j,i≠j→ev j (u i)=0) := by
  classical
  have hex : ∀ i j,∃ w:R,ev i w=1∧(i≠j→ev j w=0) := by
    intro i j
    by_cases h : i=j
    · exact ⟨1,map_one _,fun hn=>(hn h).elim⟩
    · obtain ⟨v,hv⟩:=hsep i j h
      refine ⟨(v-c (ev j v))*c ((ev i v-ev j v)⁻¹),?_,?_⟩
      · rw [map_mul,map_sub,hc,hc,mul_inv_cancel₀ (sub_ne_zero.mpr hv)]
      · intro _
        rw [map_mul,map_sub,hc,sub_self,zero_mul]
  choose w hw using hex
  let u:I→R := fun i=>∏ j,w i j
  refine ⟨u,?_,?_⟩
  · intro i
    change ev i (∏ j,w i j)=1
    simp only [map_prod]
    simp [fun j => (hw i j).1]
  · intro i j hij
    change ev j (∏ k,w i k)=0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hw i j).2 hij)
end GSTNativeMarkedFirstJet
#print axioms GSTNativeMarkedFirstJet.normalized_separators
namespace GSTNativeMarkedFirstJet
variable {R I K : Type*} [CommRing R] [Field K] [Fintype I] [DecidableEq I]
theorem exact_evaluated_first_jets (ev:I→R→+*K) (c:K→+*R) (hc:∀ i x,ev i (c x)=x)
    (hsep:∀ i j,i≠j→∃ v:R,ev i v≠ev j v) (f:I→R) :
    ∃ F:R,∀ i,F-f i∈(RingHom.ker (ev i))^2 := by
  obtain ⟨u,hu,hcross⟩:=normalized_separators ev c hc hsep
  apply exact_marked_jets (fun i=>RingHom.ker (ev i)) u f
  · intro i
    change ev i (u i-1)=0
    rw [map_sub,hu,map_one,sub_self]
  · intro i j hij
    exact hcross i j hij
#print axioms exact_evaluated_first_jets
end GSTNativeMarkedFirstJet
