import GSTNativeJetResidue
import Mathlib.Algebra.Polynomial.Derivative
open scoped BigOperators
noncomputable section
namespace GSTNativeJetSimpleRootReceipt
open GSTNativeRationalSelector GSTNativeFiniteJetQuotient GSTNativeJetResidue GSTNativeJetNilpotence
open Polynomial MvPolynomial

theorem delta_diag {R:Type*} [CommRing R] (x:R) (n:ℕ) :
    deltaPow x x n=(n:R)*x^(n-1) := by
  induction n with
  | zero => simp [deltaPow]
  | succ n ih =>
    cases n with
    | zero => simp [deltaPow]
    | succ n =>
      rw [deltaPow,ih]
      simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ]
      ring

theorem difference_derivative {R J:Type*} [CommRing R] [CommRing J]
    (p:R[X]) (i:R→+*J) (x:J) :
    difference p.natDegree (fun j=>i (p.coeff j)) x x=p.derivative.eval₂ i x := by
  unfold difference
  rw [Polynomial.derivative_apply,Polynomial.eval₂_sum,Polynomial.sum_over_range _ (by intro n; simp)]
  apply Finset.sum_congr rfl
  intro n _
  rw [delta_diag]
  simp [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X,mul_assoc]

variable {σ K:Type*} [Field K]
theorem actual_simple_root (D:ℕ) (p:Polynomial (MvPolynomial σ K)) (root0:K)
    (hp:p.eval₂ MvPolynomial.constantCoeff root0=0)
    (hd:p.derivative.eval₂ MvPolynomial.constantCoeff root0≠0) :
    ∃! y:MvPolynomial σ K ⧸ jetIdeal D, read0 D y=root0 ∧ p.eval₂ (jetMap D) y=0 := by
  let x₀ : MvPolynomial σ K ⧸ jetIdeal D := jetMap D (MvPolynomial.C root0)
  let v : MvPolynomial σ K ⧸ jetIdeal D := jetMap D (MvPolynomial.C ((p.derivative.eval₂ MvPolynomial.constantCoeff root0)⁻¹))
  have hres : ∀ y:MvPolynomial σ K ⧸ jetIdeal D,
      y-x₀∈GSTNativeJetNilpotence.residual D ↔ read0 D y=root0 := by
    intro y
    rw [residual_eq_ker,RingHom.mem_ker,map_sub,sub_eq_zero]
    simp [x₀]
  have hcomp : (read0 D).comp (jetMap D)= (MvPolynomial.constantCoeff : MvPolynomial σ K→+*K) := by apply RingHom.ext; intro v; rfl
  have h1:p.eval₂ (jetMap D) x₀∈GSTNativeJetNilpotence.residual D := by
    rw [residual_eq_ker,RingHom.mem_ker,Polynomial.hom_eval₂]
    simpa [x₀,hcomp] using hp
  have h2:1-v*difference p.natDegree (fun j=>jetMap D (p.coeff j)) x₀ x₀∈GSTNativeJetNilpotence.residual D := by
    rw [difference_derivative,residual_eq_ker,RingHom.mem_ker,map_sub,map_one,map_mul,Polynomial.hom_eval₂]
    simp [x₀,v,hd,hcomp]
  obtain ⟨y,⟨hy,hp'⟩,hunique⟩:=simple_root_lift D p x₀ v h1 h2
  exact ⟨y,⟨(hres y).mp hy,hp'⟩,fun z hz=>hunique z ⟨(hres z).mpr hz.1,hz.2⟩⟩

#print axioms delta_diag
#print axioms difference_derivative
#print axioms actual_simple_root
end GSTNativeJetSimpleRootReceipt
