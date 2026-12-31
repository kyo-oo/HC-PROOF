import GSTNativeContactDetNormalization
import GSTNativeContactWeightedCancellation
import GSTNativeCriticalTinyTranslation

/-! Translate literal barycentric normal equations into the augmented
matrix. This connects generic avoidance on actual facets to the signed
endpoint theorem, with no additional generic matrix premise. -/
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeAugmentedContactBridge
open GSTNativeContactDetNormalization GSTNativeContactWeightedCancellation
open GSTNativeContactEndpointCancellation GSTNativeCriticalNormalContacts GSTNativeNormalAffineSpan

def rhs {m:ℕ} (t:Fin m→ℝ) : Fin (m+1)→ℝ := Fin.cases 1 (fun r=>-t r)

theorem augmented_iff {m:ℕ} (v:Fin (m+2)→Fin m→ℝ) (t:Fin m→ℝ)
    (w:Fin (m+2)→ℝ) :
    (augRect v).mulVec w=rhs t ↔ (∑ i,w i=1) ∧ (∑ i,w i•v i)+t=0 := by
  constructor
  · intro h
    have h0:=congrFun h 0
    have hw : ∑ i,w i=1 := by simpa [Matrix.mulVec_apply_eq_sum,augRect,rhs] using h0
    refine ⟨hw,?_⟩
    ext r
    have hr:=congrFun h r.succ
    simp only [Matrix.mulVec_apply_eq_sum,augRect,rhs,Fin.cases_succ] at hr
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    simp_rw [mul_comm (w _) ]
    rw [hr,neg_add_cancel]
  · rintro ⟨hw,hv⟩
    ext i
    refine Fin.cases ?_ (fun r=>?_) i
    · simpa [Matrix.mulVec_apply_eq_sum,augRect,rhs] using hw
    · have he := congrFun hv r
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
      simp only [Matrix.mulVec_apply_eq_sum,augRect,rhs,Fin.cases_succ]
      simp_rw [mul_comm (v _ r)]
      linarith

theorem facet_contact {m:ℕ} (v:Fin (m+2)→Fin m→ℝ) (t:Fin m→ℝ)
    (w:Fin (m+2)→ℝ) (h:(augRect v).mulVec w=rhs t)
    (k:Fin (m+2)) (hk:w k=0) :
    (∑ i:Fin (m+1),w (k.succAbove i)=1) ∧
      (∑ i:Fin (m+1),w (k.succAbove i) • v (k.succAbove i))+t=0 := by
  obtain ⟨hs,hc⟩:=(augmented_iff v t w).mp h
  rw [Fin.sum_univ_succAbove _ k,hk,zero_add] at hs
  rw [Fin.sum_univ_succAbove _ k,hk,zero_smul,zero_add] at hc
  exact ⟨hs,hc⟩

/-- One actual owner translation of every critical facet simultaneously
gives the exact generic hypotheses for all (M+1)-simplex boundaries.
The result is at positive normal dimension M=m+1. -/
theorem actual_bank_generic {I:Type*} [Finite I] {m:ℕ}
    (v:I→Fin (m+3)→Fin (m+1)→ℝ) (ε:ℝ) (hε:0<ε) :
    ∃ t:Fin (m+1)→ℝ, ‖t‖<ε ∧
    (∀ i w,(augRect (v i)).mulVec w=rhs t→∀ k l,w k=0→w l=0→k=l) ∧
    (∀ i k,Hit (augRect (v i)) (rhs t) k→
      ((augRect (v i)).submatrix id k.succAbove).det≠0) := by
  classical
  let bank (ik:I×Fin (m+3)) : Fin (m+2)→Fin (m+1)→ℝ := fun j=>v ik.1 (ik.2.succAbove j)
  obtain ⟨t,ht,hdef,hfac⟩ := GSTNativeCriticalTinyTranslation.critical_tiny_translation bank ε hε
  refine ⟨t,ht,?_,?_⟩
  · intro i w hw k l hk hl
    by_contra hne
    obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    obtain ⟨hs,hc⟩:=facet_contact (v i) t w hw k hk
    exact hfac (i,k) j (fun r=>w (k.succAbove r)) hs (by rw [hj,hl]) hc
  · intro i k hh
    obtain ⟨w,hw,_,hk⟩:=hh
    obtain ⟨hs,hc⟩:=facet_contact (v i) t w hw k hk
    have hd : normalDirection (bank (i,k))=⊤ := by
      by_contra hn
      exact hdef (i,k) hn _ hs hc
    have hdet := (normalMat_det_iff (bank (i,k))).mpr hd
    have he : (augRect (v i)).submatrix id k.succAbove = aug (bank (i,k)) := by ext a b; rfl
    rw [he,aug_det]
    exact hdet

#print axioms augmented_iff
#print axioms facet_contact
#print axioms actual_bank_generic
end GSTNativeAugmentedContactBridge
