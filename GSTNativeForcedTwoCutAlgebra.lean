import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic
namespace GSTNativeForcedTwoCutAlgebra
open Matrix
open scoped BigOperators
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {n : ℕ}
noncomputable def residuals (a : Fin n → K) (r : Fin n → R) : Fin n → R :=
  fun i => ∑ j, algebraMap K R (a j ^ (i:ℕ)) * r j

theorem residual_ideal_eq (a : Fin n → K) (ha : Function.Injective a) (r : Fin n → R) :
    Ideal.span (Set.range (residuals a r)) = Ideal.span (Set.range r) := by
  classical
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    let A : Matrix (Fin n) (Fin n) K := (Matrix.vandermonde a).transpose
    have hA : IsUnit A.det := by
      apply isUnit_iff_ne_zero.mpr
      simpa [A] using Matrix.det_vandermonde_ne_zero_iff.mpr ha
    let B := A⁻¹
    have hB : B*A=1 := Matrix.nonsing_inv_mul _ hA
    have hid : (∑ k, algebraMap K R (B j k) * residuals a r k) = r j := by
      unfold residuals
      simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum]
      have hentry (l : Fin n) : (∑ k, B j k * a l ^ (k:ℕ)) = if j=l then 1 else 0 := by
        have hh := congrFun (congrFun hB j) l
        simpa [Matrix.mul_apply, A, Matrix.vandermonde, Matrix.one_apply] using hh
      simp_rw [hentry]
      simp
    rw [← hid]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k,rfl⟩)
end GSTNativeForcedTwoCutAlgebra

namespace GSTNativeForcedTwoCutAlgebra
open scoped BigOperators
variable {R : Type*} [CommRing R] {n : ℕ}
def signFactor (x a u : R) (b : Bool) : R :=
  if b then (x+a)*u else 1-(x+a)*u

theorem signFactor_idempotent (x a u : R) (h : x*x=a*a) (hu : (2*a)*u=1) (b:Bool) :
    signFactor x a u b * signFactor x a u b = signFactor x a u b := by
  have he : ((x+a)*u) * ((x+a)*u) = (x+a)*u := by
    calc
      _ = ((x*x-a*a)*u + (x+a)*((2*a)*u))*u := by ring
      _ = _ := by rw [h,sub_self,zero_mul,zero_add,hu,mul_one]
  cases b <;> simp [signFactor] at *
  · linear_combination he
  · exact he

theorem signFactor_orthogonal (x a u : R) (h : x*x=a*a) (hu : (2*a)*u=1)
    {b c : Bool} (hbc : b≠c) : signFactor x a u b * signFactor x a u c = 0 := by
  have he := signFactor_idempotent x a u h hu true
  cases b <;> cases c <;> simp [signFactor] at *
  · linear_combination -he
  · linear_combination -he

theorem signFactor_eigen (x a u : R) (h : x*x=a*a) (hu : (2*a)*u=1) (b:Bool) :
    x * signFactor x a u b = (if b then a else -a) * signFactor x a u b := by
  have he : (x-a)*((x+a)*u)=0 := by linear_combination u * h
  have he' : (x+a)*(1-(x+a)*u)=0 := by
    calc
      _ = (x+a)*(1-(2*a)*u) - (x*x-a*a)*u := by ring
      _ = 0 := by rw [hu, h, sub_self, mul_zero, sub_self, zero_mul, sub_zero]
  cases b <;> simp [signFactor] at *
  · linear_combination he'
  · linear_combination he

def signPacket (x a u : Fin n → R) (s : Fin n → Bool) : R :=
  ∏ i, signFactor (x i) (a i) (u i) (s i)

theorem packet_idempotent (x a u : Fin n → R) (h : ∀ i,x i*x i=a i*a i)
    (hu : ∀ i,(2*a i)*u i=1) (s:Fin n→Bool) :
    signPacket x a u s * signPacket x a u s=signPacket x a u s := by
  unfold signPacket
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => signFactor_idempotent _ _ _ (h i) (hu i) _

theorem packet_orthogonal (x a u : Fin n → R) (h : ∀ i,x i*x i=a i*a i)
    (hu : ∀ i,(2*a i)*u i=1) {s t:Fin n→Bool} (hst:s≠t) :
    signPacket x a u s * signPacket x a u t=0 := by
  classical
  unfold signPacket
  rw [← Finset.prod_mul_distrib]
  have hh : ∃ i,s i≠t i := by
    by_contra hn
    push Not at hn
    exact hst (funext hn)
  obtain ⟨i,hi⟩ := hh
  exact Finset.prod_eq_zero (Finset.mem_univ i) (signFactor_orthogonal _ _ _ (h i) (hu i) hi)

theorem packet_sum (x a u : Fin n→R) : (∑ s:Fin n→Bool, signPacket x a u s)=1 := by
  classical
  unfold signPacket
  rw [← Fintype.prod_sum]
  simp [Fintype.sum_bool,signFactor]

theorem packet_eigen (x a u : Fin n→R) (h : ∀ i,x i*x i=a i*a i)
    (hu : ∀ i,(2*a i)*u i=1) (s:Fin n→Bool) (j:Fin n) :
    x j * signPacket x a u s = (if s j then a j else -a j) * signPacket x a u s := by
  classical
  unfold signPacket
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [← mul_assoc,← mul_assoc, signFactor_eigen _ _ _ (h j) (hu j) _]


theorem signFactor_eval (a u : R) (hu : (2*a)*u=1) (b c:Bool) :
    signFactor (if b then a else -a) a u c = if b=c then 1 else 0 := by
  cases b <;> cases c <;> simp [signFactor, ← two_mul, hu]

theorem packet_eval (a u : Fin n→R) (hu : ∀ i,(2*a i)*u i=1)
    (s t : Fin n→Bool) :
    signPacket (fun i => if t i then a i else -a i) a u s = if t=s then 1 else 0 := by
  classical
  unfold signPacket
  simp_rw [signFactor_eval _ _ (hu _) ]
  split_ifs with h
  · subst s
    simp
  · have hh : ∃ i,t i≠s i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

#print axioms residual_ideal_eq
#print axioms signFactor_idempotent
#print axioms signFactor_orthogonal
#print axioms signFactor_eigen
#print axioms packet_idempotent
#print axioms packet_orthogonal
#print axioms packet_sum
#print axioms packet_eigen

end GSTNativeForcedTwoCutAlgebra

namespace GSTNativeForcedTwoCutAlgebra
open scoped BigOperators
variable {R : Type*} [CommRing R] {n : ℕ}

def quadIdeal (x a:Fin n→R) : Ideal R :=
  Ideal.span (Set.range fun i=>x i*x i-a i*a i)

def signIdeal (x a:Fin n→R) (s:Fin n→Bool) : Ideal R :=
  Ideal.span (Set.range fun i=>x i-(if s i then a i else -a i))

theorem split_quadIdeal (x a u:Fin n→R) (hu:∀ i,(2*a i)*u i=1) :
    quadIdeal x a = ⨅ s:Fin n→Bool, signIdeal x a s := by
  classical
  apply le_antisymm
  · refine le_iInf fun s => ?_
    rw [quadIdeal,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    have hi : x i-(if s i then a i else -a i) ∈ signIdeal x a s :=
      Ideal.subset_span ⟨i,rfl⟩
    have hm := Ideal.mul_mem_left (signIdeal x a s) (x i+(if s i then a i else -a i)) hi
    convert hm using 1 <;> cases h:s i <;> simp [h] <;> ring
  · intro z hz
    let J := quadIdeal x a
    let f : R→+* R⧸J := Ideal.Quotient.mk J
    let X : Fin n → R⧸J := fun i=>f (x i)
    let A : Fin n → R⧸J := fun i=>f (a i)
    let U : Fin n → R⧸J := fun i=>f (u i)
    have hX : ∀ i,X i*X i=A i*A i := by
      intro i
      apply sub_eq_zero.mp
      change f (x i)*f (x i)-f (a i)*f (a i)=0
      rw [← map_mul,← map_mul,← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    have hU : ∀ i,(2*A i)*U i=1 := by
      intro i
      have hf := congrArg f (hu i)
      change f ((2*a i)*u i) = f 1 at hf
      simpa only [map_mul,map_ofNat,map_one,X,A,U] using hf
    let E := signPacket X A U
    have hzE : ∀ s, f z * E s = 0 := by
      intro s
      have hz' : z∈signIdeal x a s := Ideal.mem_iInf.mp hz s
      clear hz
      induction hz' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i,rfl⟩ := hw
        have he := packet_eigen X A U hX hU s i
        change f (x i-(if s i then a i else -a i)) * E s=0
        rw [map_sub,sub_mul]
        cases h:s i <;> simp [h] at he ⊢
        · change X i * E s + A i*E s=0
          linear_combination he
        · change X i * E s - A i*E s=0
          linear_combination he
      | zero => simp
      | add v w hv hw ihv ihw => rw [map_add, add_mul,ihv,ihw,zero_add]
      | smul c w hw ih => 
        change f (c*w)*E s=0
        rw [map_mul,mul_assoc,ih,mul_zero]
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change f z = 0
    calc
      f z = f z*(∑ s,E s) := by rw [packet_sum, mul_one]
      _ = 0 := by rw [Finset.mul_sum]; simp [hzE]

theorem signIdeals_coprime (x a u:Fin n→R) (hu:∀ i,(2*a i)*u i=1) :
    Pairwise (fun s t : Fin n→Bool => IsCoprime (signIdeal x a s) (signIdeal x a t)) := by
  classical
  intro s t hst
  have hh : ∃ i,s i≠t i := by
    by_contra hn
    push Not at hn
    exact hst (funext hn)
  obtain ⟨i,hi⟩ := hh
  apply Ideal.isCoprime_iff_exists.mpr
  have hs : x i-(if s i then a i else -a i) ∈ signIdeal x a s := Ideal.subset_span ⟨i,rfl⟩
  have ht : x i-(if t i then a i else -a i) ∈ signIdeal x a t := Ideal.subset_span ⟨i,rfl⟩
  cases hs' : s i <;> cases ht' : t i <;> simp [hs',ht'] at hi hs ht
  · refine ⟨u i*(x i+a i),Ideal.mul_mem_left _ _ hs, -(u i)*(x i-a i),Ideal.mul_mem_left _ _ ht,?_⟩
    linear_combination hu i
  · refine ⟨-(u i)*(x i-a i),Ideal.mul_mem_left _ _ hs, u i*(x i+a i),Ideal.mul_mem_left _ _ ht,?_⟩
    linear_combination hu i

noncomputable def quadCRT (x a u:Fin n→R) (hu:∀ i,(2*a i)*u i=1) :
    (R⧸quadIdeal x a) ≃+* ∀ s:Fin n→Bool,R⧸signIdeal x a s :=
  (Ideal.quotEquivOfEq (split_quadIdeal x a u hu)).trans
    (Ideal.quotientInfRingEquivPiQuotient _ (signIdeals_coprime x a u hu))

#print axioms split_quadIdeal
#print axioms signIdeals_coprime
#print axioms quadCRT
end GSTNativeForcedTwoCutAlgebra
