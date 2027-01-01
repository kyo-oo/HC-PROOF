import GSTNativeMatchingWorld
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! GST-native tailored root-fracture candidate. The genuine
monogenic cut is formed by imposing P(h)=0 in the actual base algebra.
The root section kernel and its complementary idempotent are actual
ring ideals. No global support-class read follows from this alone. -/
noncomputable section
namespace GSTNativeTailoredRootFracture
open GSTNativeMatchingWorld GSTNativeRationalSelector
variable {A : Type*} [CommRing A]

def rootRead (P:Polynomial A) (h:A) (hh:P.eval₂ (RingHom.id A) h=0) :
    AdjoinRoot P →+* A := AdjoinRoot.lift (RingHom.id A) h hh

theorem rootRead_base (P:Polynomial A) (h:A) (hh:P.eval₂ (RingHom.id A) h=0) :
    (rootRead P h hh).comp (AdjoinRoot.of P)=RingHom.id A :=
  AdjoinRoot.lift_comp_of hh

theorem rootRead_root (P:Polynomial A) (h:A) (hh:P.eval₂ (RingHom.id A) h=0) :
    rootRead P h hh (AdjoinRoot.root P)=h := by
  simp [rootRead]

theorem rootRead_surj (P:Polynomial A) (h:A) (hh:P.eval₂ (RingHom.id A) h=0) :
    Function.Surjective (rootRead P h hh) := by
  intro x
  exact ⟨AdjoinRoot.of P x,DFunLike.congr_fun (rootRead_base P h hh) x⟩

theorem rootRead_kernel (P:Polynomial A) (h:A) (hh:P.eval₂ (RingHom.id A) h=0) :
    RingHom.ker (rootRead P h hh)=
      Ideal.span ({AdjoinRoot.of P h-AdjoinRoot.root P}:Set (AdjoinRoot P)) := by
  let I : Ideal (AdjoinRoot P) := Ideal.span {AdjoinRoot.of P h-AdjoinRoot.root P}
  let q := Ideal.Quotient.mk I
  let μ := rootRead P h hh
  have hgap : q (AdjoinRoot.of P h)=q (AdjoinRoot.root P) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I]))
  have hfac : q = (q.comp (AdjoinRoot.of P)).comp μ := by
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,rootRead_base,RingHom.comp_id]
    · change q (AdjoinRoot.root P)=q (AdjoinRoot.of P (μ (AdjoinRoot.root P)))
      rw [rootRead_root P h hh]
      exact hgap.symm
  apply le_antisymm
  · intro z hz
    have hz' : μ z=0 := hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q z=0
    rw [hfac]
    change q (AdjoinRoot.of P (μ z))=0
    rw [hz',map_zero,map_zero]
  · apply Ideal.span_le.mpr
    rintro _ hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    change μ (AdjoinRoot.of P h-AdjoinRoot.root P)=0
    simp only [map_sub]
    rw [rootRead_root P h hh]
    exact sub_eq_zero.mpr (DFunLike.congr_fun (rootRead_base P h hh) h)

theorem tailored_matching (P:Polynomial A) (h w:A)
    (hh:P.eval₂ (RingHom.id A) h=0)
    (hw:w*P.derivative.eval₂ (RingHom.id A) h=1) :
    let e := (AdjoinRoot.of P w) *
      difference P.natDegree (fun k=>AdjoinRoot.of P (P.coeff k))
        (AdjoinRoot.of P h) (AdjoinRoot.root P)
    e*e=e ∧ rootRead P h hh e=1 ∧
      RingHom.ker (rootRead P h hh) = Ideal.span ({1-e}:Set (AdjoinRoot P)) := by
  dsimp only
  let i := AdjoinRoot.of P
  have hu : P.eval₂ i (i h)=0 := by
    have hp := Polynomial.hom_eval₂ P (RingHom.id A) i h
    rw [hh,map_zero] at hp
    simpa using hp.symm
  have hv : P.eval₂ i (AdjoinRoot.root P)=0 := AdjoinRoot.eval₂_root P
  have hi : i w * P.derivative.eval₂ i (i h)=1 := by
    have hp := Polynomial.hom_eval₂ P.derivative (RingHom.id A) i h
    have he := congrArg i hw
    rw [map_mul,map_one,hp] at he
    simpa using he
  obtain ⟨he,_,hI⟩ := polynomial_matching P i (i h) (AdjoinRoot.root P) (i w) hu hv hi
  have hk := (rootRead_kernel P h hh).trans hI
  refine ⟨he,?_,hk⟩
  have hm : 1-i w*difference P.natDegree (fun k=>i (P.coeff k)) (i h) (AdjoinRoot.root P) ∈ RingHom.ker (rootRead P h hh) := by
    rw [hk]
    exact Ideal.subset_span (by simp [i])
  change rootRead P h hh (1-i w*difference P.natDegree (fun k=>i (P.coeff k)) (i h) (AdjoinRoot.root P))=0 at hm
  rw [map_sub,map_one,sub_eq_zero] at hm
  exact hm.symm

#print axioms rootRead_kernel
#print axioms tailored_matching
end GSTNativeTailoredRootFracture

