import GSTNativeMarkedFirstJet
import Mathlib.Algebra.Ring.GeomSum
noncomputable section
namespace GSTNativeMarkedFiniteJet
open GSTNativeMarkedFirstJet
open scoped BigOperators
variable {R I:Type*} [CommRing R] [Fintype I] [DecidableEq I]
/-- A finite-order native selector, exact to order m at both marks. -/
def wave (m:ℕ) (u:R) : R := 1-(1-u^m)^m

theorem wave_zero (P:Ideal R) (m:ℕ) (u:R) (hu:u∈P) : wave m u∈P^m := by
  have hdiv : u^m∣1-(1-u^m)^m := by
    simpa only [sub_sub_cancel,one_pow] using sub_dvd_pow_sub_pow (1:R) (1-u^m) m
  exact (P^m).mem_of_dvd hdiv (Ideal.pow_mem_pow hu m)

theorem wave_one (P:Ideal R) (m:ℕ) (u:R) (hu:u-1∈P) : wave m u-1∈P^m := by
  have hP : 1-u∈P := by
    have hh:=P.neg_mem hu
    simpa only [neg_sub] using hh
  have hdiv : 1-u∣1-u^m := by simpa only [one_pow] using sub_dvd_pow_sub_pow (1:R) u m
  have hpow := Ideal.pow_mem_pow (P.mem_of_dvd hdiv hP) m
  unfold wave
  have he : 1-(1-u^m)^m-1= -((1-u^m)^m) := by ring
  rw [he]
  exact (P^m).neg_mem hpow

/-- All prescribed finite-order affine section jets can be realized
simultaneously.  Unlike a unit-weighted jet bank, this preserves each
prescribed signed read modulo its exact power of the mark ideal. -/
theorem exact_jets (P:I→Ideal R) (m:ℕ) (u f:I→R)
    (hdiag:∀ i,u i-1∈P i) (hcross:∀ i j,i≠j→u i∈P j) :
    ∃ F:R,∀ i,F-f i∈(P i)^m := by
  classical
  refine ⟨∑ j,wave m (u j)*f j,?_⟩
  intro i
  have hself : (wave m (u i)-1)*f i∈(P i)^m :=
    ((P i)^m).mul_mem_right _ (wave_one (P i) m (u i) (hdiag i))
  have hothers : (∑ j ∈ Finset.univ.erase i,wave m (u j)*f j)∈(P i)^m := by
    apply Submodule.sum_mem
    intro j hj
    exact ((P i)^m).mul_mem_right _ (wave_zero (P i) m (u j) (hcross j i (Finset.mem_erase.mp hj).1))
  have he : (∑ j,wave m (u j)*f j)-f i =
      (∑ j ∈ Finset.univ.erase i,wave m (u j)*f j)+(wave m (u i)-1)*f i := by
    rw [← Finset.sum_erase_add Finset.univ (fun j=>wave m (u j)*f j) (Finset.mem_univ i)]
    ring
  rw [he]
  exact ((P i)^m).add_mem hothers hself

theorem exact_evaluated_jets {K:Type*} [Field K] (ev:I→R→+*K) (c:K→+*R)
    (hc:∀ i x,ev i (c x)=x)
    (hsep:∀ i j,i≠j→∃ v:R,ev i v≠ev j v) (m:ℕ) (f:I→R) :
    ∃ F:R,∀ i,F-f i∈(RingHom.ker (ev i))^m := by
  obtain ⟨u,hu,hcross⟩:=normalized_separators ev c hc hsep
  apply exact_jets (fun i=>RingHom.ker (ev i)) m u f
  · intro i
    change ev i (u i-1)=0
    rw [map_sub,hu,map_one,sub_self]
  · intro i j hij
    exact hcross i j hij

#print axioms exact_jets
#print axioms exact_evaluated_jets
end GSTNativeMarkedFiniteJet
