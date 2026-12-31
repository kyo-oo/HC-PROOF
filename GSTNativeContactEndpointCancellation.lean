import GSTNativeContactKernelLine
import Mathlib.Tactic
open scoped BigOperators Matrix
noncomputable section
namespace GSTNativeContactEndpointCancellation
open GSTNativeContactCofactors GSTNativeContactKernelLine

/-- Counted contacts on actual augmented affine facets: all barycentric
coordinates nonnegative; the deleted coordinate is zero. -/
def Hit {m:ℕ} (A:Matrix (Fin (m+1)) (Fin (m+2)) ℝ) (b:Fin (m+1)→ℝ)
    (k:Fin (m+2)) : Prop :=
  ∃ w:Fin (m+2)→ℝ, A.mulVec w=b ∧ (∀ i,0≤w i) ∧ w k=0

/-- The exact cofactor-normalized direction is tangent to the
barycentric sum constraint. -/
theorem tangent_sum {m:ℕ} (A:Matrix (Fin (m+1)) (Fin (m+2)) ℝ)
    (hrow:∀ j,A 0 j=1) (d:Fin (m+2)→ℝ) (hd:A.mulVec d=0) : ∑ j,d j=0 := by
  have hh := congrFun hd 0
  rw [Matrix.mulVec_apply_eq_sum] at hh
  simpa only [hrow,one_mul,Pi.zero_apply] using hh

theorem two_endpoint_contacts {m:ℕ} (A:Matrix (Fin (m+1)) (Fin (m+2)) ℝ)
    (b:Fin (m+1)→ℝ) (hrow:∀ j,A 0 j=1)
    (hgeneric:∀ w, A.mulVec w=b → ∀ k l, w k=0→w l=0→k=l)
    (k:Fin (m+2)) (w:Fin (m+2)→ℝ)
    (hk:(A.submatrix id k.succAbove).det≠0)
    (hAw:A.mulVec w=b) (hw:∀ i,0≤w i) (hwk:w k=0) :
    ∃ q, q≠k ∧ cof A q * cof A k < 0 ∧
      (∀ j,Hit A b j ↔ j=k ∨ j=q) := by
  classical
  let c := cof A
  have hc : c k ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
  let d : Fin (m+2)→ℝ := (c k)⁻¹ • c
  have hd : A.mulVec d=0 := by
    change A.mulVecLin d=0
    simp [d,c,Matrix.coe_mulVecLin,cofactor_kernel]
  have hdk : d k=1 := by
    change (c k)⁻¹*c k=1
    exact inv_mul_cancel₀ hc
  have hs : ∑ j,d j=0 := tangent_sum A hrow d hd
  have hneg : ∃ i,d i<0 := by
    by_contra! hn
    have hh := Finset.single_le_sum (s:=Finset.univ) (f:=d) (fun i _=>hn i) (Finset.mem_univ k)
    rw [hs,hdk] at hh
    norm_num at hh
  let N := Finset.univ.filter (fun i=>d i<0)
  let R := N.image (fun i=>w i/(-d i))
  have hR : R.Nonempty := by
    obtain ⟨i,hi⟩ := hneg
    exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩
  let μ := R.min' hR
  obtain ⟨q,hq,hqμ⟩ := Finset.mem_image.mp (Finset.min'_mem R hR)
  change w q / (-d q)=μ at hqμ
  have hdq : d q<0 := (Finset.mem_filter.mp hq).2
  have hqk : q≠k := by intro e; rw [e,hdk] at hdq; norm_num at hdq
  have hwq : 0<w q := by
    apply lt_of_le_of_ne (hw q)
    intro hz
    exact hqk (hgeneric w hAw q k hz.symm hwk)
  have hμ : 0<μ := by rw [←hqμ]; exact div_pos hwq (neg_pos.mpr hdq)
  have hmin : ∀ i,d i<0→μ≤w i/(-d i) := by
    intro i hi
    exact Finset.min'_le R _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  let u := w+μ•d
  have hAu : A.mulVec u=b := by
    change A.mulVecLin u=b
    simp [u,map_add,map_smul,Matrix.coe_mulVecLin,hAw,hd]
  have hu : ∀ i,0≤u i := by
    intro i
    change 0≤w i+μ*d i
    by_cases hi:0≤d i
    · exact add_nonneg (hw i) (mul_nonneg hμ.le hi)
    · have hh := (le_div_iff₀ (neg_pos.mpr (lt_of_not_ge hi))).mp (hmin i (lt_of_not_ge hi))
      linarith
  have huq : u q=0 := by
    change w q+μ*d q=0
    rw [←hqμ]
    field_simp [ne_of_lt hdq]
    <;> ring
  have hsign : c q*c k<0 := by
    have he : d q*c k=c q := by
      change ((c k)⁻¹*c q)*c k=c q
      field_simp [hc]
    rw [←he]
    have hh : 0<c k*c k := mul_self_pos.mpr hc
    nlinarith [mul_neg_of_neg_of_pos hdq hh]
  refine ⟨q,hqk,hsign,?_⟩
  intro j
  constructor
  · rintro ⟨z,hAz,hz,hzj⟩
    have hx : A.mulVec (z-w)=0 := by
      change A.mulVecLin (z-w)=0
      simp [map_sub,Matrix.coe_mulVecLin,hAz,hAw]
    have hline := cofactor_line A k hk (z-w) hx
    have hcoord : ∀ i,z i=w i+z k*d i := by
      intro i
      have hh := congrFun hline i
      change z i-w i=(z k-w k)/c k*c i at hh
      rw [hwk,sub_zero,div_eq_mul_inv,mul_assoc] at hh
      change z i=w i+z k*((c k)⁻¹*c i)
      linarith
    by_cases hz0:z k=0
    · left
      exact hgeneric z hAz j k hzj hz0
    · have hzk:0<z k := lt_of_le_of_ne (hz k) (Ne.symm hz0)
      have hjk:j≠k := by intro e; rw [e] at hzj; exact hz0 hzj
      have hwj:0<w j := lt_of_le_of_ne (hw j) (fun e=>hjk (hgeneric w hAw j k e.symm hwk))
      have hdj:d j<0 := by
        by_contra! hh
        have he := hcoord j
        rw [hzj] at he
        linarith [mul_nonneg hzk.le hh]
      have hzratio : z k=w j/(-d j) := by
        apply (eq_div_iff (ne_of_gt (neg_pos.mpr hdj))).mpr
        have he := hcoord j
        rw [hzj] at he
        linarith
      have hlow : μ≤z k := hzratio ▸ hmin j hdj
      have hhigh : z k≤μ := by
        rw [←hqμ]
        apply (le_div_iff₀ (neg_pos.mpr hdq)).mpr
        have he := hcoord q
        linarith [hz q]
      have heq : z k=μ := le_antisymm hhigh hlow
      have hzu : z=u := by
        funext i
        change z i=w i+μ*d i
        rw [←heq]
        exact hcoord i
      right
      exact hgeneric u hAu j q (hzu ▸ hzj) huq
  · rintro (rfl|rfl)
    · exact ⟨w,hAw,hw,hwk⟩
    · exact ⟨u,hAu,hu,huq⟩
#print axioms tangent_sum
#print axioms two_endpoint_contacts
end GSTNativeContactEndpointCancellation
