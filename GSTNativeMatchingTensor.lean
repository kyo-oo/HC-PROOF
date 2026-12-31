import GSTNativeMatchingWorld
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.AdjoinRoot

open scoped TensorProduct
open Algebra.TensorProduct

namespace GSTNativeMatchingTensor
variable {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]

theorem monogenic_tensor_ker (x : S) (hx : Algebra.adjoin K ({x}:Set S)=⊤) :
    RingHom.ker ((lmul' K : S ⊗[K] S →ₐ[K] S).toRingHom) =
    Ideal.span ({(x ⊗ₜ[K] 1) - (1 ⊗ₜ[K] x)} : Set (S ⊗[K] S)) := by
  let I : Ideal (S ⊗[K] S) := Ideal.span ({(x ⊗ₜ[K] 1) - (1 ⊗ₜ[K] x)} : Set (S ⊗[K] S))
  let q := Ideal.Quotient.mkₐ K I
  let μ : S ⊗[K] S →ₐ[K] S := lmul' K
  let L : S →ₐ[K] S ⊗[K] S := includeLeft
  let R : S →ₐ[K] S ⊗[K] S := includeRight
  have hgap : q (L x) = q (R x) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [L,R,I]))
  have hlegs : q.comp L = q.comp R := by
    apply AlgHom.ext_of_adjoin_eq_top hx
    intro z hz
    have hz' : z=x := Set.mem_singleton_iff.mp hz
    subst z
    exact hgap
  have hfac : q = (q.comp L).comp μ := by
    apply Algebra.TensorProduct.ext'
    intro a b
    change q (a ⊗ₜ[K] b) = q (L (μ (a ⊗ₜ[K] b)))
    rw [show μ (a ⊗ₜ[K] b)=a*b from lmul'_apply_tmul a b, map_mul, map_mul]
    rw [show a ⊗ₜ[K] b=L a*R b by
      simp [L,R,tmul_mul_tmul]]
    rw [map_mul]
    exact congrArg (q (L a) * ·) (AlgHom.congr_fun hlegs b).symm
  change RingHom.ker μ.toRingHom = I
  apply le_antisymm
  · intro y hy
    have hμ : μ y=0 := hy
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q y=0
    rw [hfac]
    change q (L (μ y)) = 0
    rw [hμ,map_zero,map_zero]
  · apply Ideal.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    change μ ((x ⊗ₜ[K] 1)-(1 ⊗ₜ[K] x))=0
    simp [μ]

end GSTNativeMatchingTensor

namespace GSTNativeMatchingTensor
open scoped TensorProduct
open Algebra.TensorProduct
variable {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]

theorem lmul_surj : Function.Surjective (lmul' K : S ⊗[K] S →ₐ[K] S) :=
  fun z => ⟨z ⊗ₜ[K] 1, by simp⟩

noncomputable def monogenic_tensor_quotient (x:S) (hx:Algebra.adjoin K ({x}:Set S)=⊤) :
    ((S ⊗[K] S) ⧸ Ideal.span ({(x ⊗ₜ[K] 1) - (1 ⊗ₜ[K] x)} : Set (S ⊗[K] S))) ≃ₐ[K] S :=
  (Ideal.quotientEquivAlgOfEq K (monogenic_tensor_ker x hx).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (lmul' K : S ⊗[K] S →ₐ[K] S))
      (lmul_surj (K:=K) (S:=S)))

set_option backward.isDefEq.respectTransparency false in
theorem monogenic_tensor_quotient_read (x:S) (hx:Algebra.adjoin K ({x}:Set S)=⊤)
    (a b:S) : monogenic_tensor_quotient x hx (Ideal.Quotient.mk _ (a ⊗ₜ[K] b))=a*b := by
  change (Ideal.quotientKerAlgEquivOfSurjective (f := (lmul' K : S ⊗[K] S →ₐ[K] S)) (lmul_surj (K:=K) (S:=S)))
    ((Ideal.quotientEquivAlgOfEq K (monogenic_tensor_ker x hx).symm) (Ideal.Quotient.mk _ (a ⊗ₜ[K] b))) = a*b
  rw [Ideal.quotientEquivAlgOfEq_mk]
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk (lmul_surj (K:=K) (S:=S)) (a ⊗ₜ[K] b)).trans (lmul'_apply_tmul a b)

theorem adjoinRoot_tensor_ker (P:Polynomial K) :
    RingHom.ker ((lmul' K : AdjoinRoot P ⊗[K] AdjoinRoot P →ₐ[K] AdjoinRoot P).toRingHom) =
    Ideal.span ({(AdjoinRoot.root P ⊗ₜ[K] 1) - (1 ⊗ₜ[K] AdjoinRoot.root P)} : Set (AdjoinRoot P ⊗[K] AdjoinRoot P)) :=
  monogenic_tensor_ker _ (AdjoinRoot.adjoinRoot_eq_top (f:=P))

theorem adjoinRoot_tensor_eval (P:Polynomial K) :
    P.eval₂ (algebraMap K (AdjoinRoot P ⊗[K] AdjoinRoot P)) (AdjoinRoot.root P ⊗ₜ[K] 1) = 0 ∧
    P.eval₂ (algebraMap K (AdjoinRoot P ⊗[K] AdjoinRoot P)) (1 ⊗ₜ[K] AdjoinRoot.root P) = 0 := by
  let L : AdjoinRoot P →ₐ[K] AdjoinRoot P ⊗[K] AdjoinRoot P := includeLeft
  let R : AdjoinRoot P →ₐ[K] AdjoinRoot P ⊗[K] AdjoinRoot P := includeRight
  have hL : L.toRingHom.comp (AdjoinRoot.of P) = algebraMap K _ := by
    ext a
    exact L.commutes a
  have hR : R.toRingHom.comp (AdjoinRoot.of P) = algebraMap K _ := by
    ext a
    exact R.commutes a
  constructor
  · have h := Polynomial.hom_eval₂ P (AdjoinRoot.of P) L.toRingHom (AdjoinRoot.root P)
    rw [AdjoinRoot.eval₂_root,map_zero,hL] at h
    exact h.symm
  · have h := Polynomial.hom_eval₂ P (AdjoinRoot.of P) R.toRingHom (AdjoinRoot.root P)
    rw [AdjoinRoot.eval₂_root,map_zero,hR] at h
    exact h.symm


theorem actual_matching_tensor (P:Polynomial K)
    (w:AdjoinRoot P ⊗[K] AdjoinRoot P)
    (hw:w*P.derivative.eval₂ (algebraMap K _) (AdjoinRoot.root P ⊗ₜ[K] 1)=1) :
    let e := w*GSTNativeRationalSelector.difference P.natDegree
      (fun j=>algebraMap K _ (P.coeff j)) (AdjoinRoot.root P ⊗ₜ[K] 1) (1 ⊗ₜ[K] AdjoinRoot.root P)
    e*e=e ∧ (lmul' K : AdjoinRoot P ⊗[K] AdjoinRoot P →ₐ[K] AdjoinRoot P) e=1 ∧
      RingHom.ker ((lmul' K : AdjoinRoot P ⊗[K] AdjoinRoot P →ₐ[K] AdjoinRoot P).toRingHom) = Ideal.span ({1-e}:Set _) := by
  dsimp only
  let A:=AdjoinRoot P
  let T:=A ⊗[K] A
  let u:T:=AdjoinRoot.root P ⊗ₜ[K] 1
  let v:T:=1 ⊗ₜ[K] AdjoinRoot.root P
  let e:T := w*GSTNativeRationalSelector.difference P.natDegree (fun j=>algebraMap K T (P.coeff j)) u v
  let μ : T →ₐ[K] A := lmul' K
  change e*e=e ∧ μ e=1 ∧ RingHom.ker μ.toRingHom=Ideal.span ({1-e}:Set T)
  obtain ⟨hu,hv⟩:=adjoinRoot_tensor_eval P
  have h := GSTNativeMatchingWorld.polynomial_matching P (algebraMap K T) u v w hu hv hw
  change e*e=e ∧ (u-v)*e=0 ∧ Ideal.span ({u-v}:Set T)=Ideal.span ({1-e}:Set T) at h
  obtain ⟨he,_,hI⟩:=h
  have hker:RingHom.ker μ.toRingHom=Ideal.span ({1-e}:Set T) := (adjoinRoot_tensor_ker P).trans hI
  have hz:1-e ∈ RingHom.ker μ.toRingHom := by rw [hker];exact Ideal.subset_span (by simp)
  change μ (1-e)=0 at hz
  rw [map_sub,map_one,sub_eq_zero] at hz
  exact ⟨he,hz.symm,hker⟩

#print axioms actual_matching_tensor
#print axioms adjoinRoot_tensor_ker
#print axioms adjoinRoot_tensor_eval
#print axioms monogenic_tensor_quotient_read
end GSTNativeMatchingTensor
