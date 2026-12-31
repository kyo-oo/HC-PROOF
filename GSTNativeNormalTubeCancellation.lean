import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-! A finite actual normal-sphere tube replacement ledger.
The endpoints, complementary cylinder and normal disk-volume are
genuine geometric chains, independently supplied. The native rational
wave transport closes every balanced signed contact bank without a
denominator-clearing or arbitrary unit-pair choice. No transversality
or field-dependent Hodge source is assumed. -/
namespace GSTNativeNormalTubeCancellation
open scoped BigOperators
variable {I J C D E : Type*} [Fintype I] [Fintype J]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
  [AddCommGroup E] [Module ℚ E]

def flow (a:I→ℚ) (b:J→ℚ) (i:I) (j:J) : ℚ :=
  a i * b j / (∑ j, b j)

theorem flow_row (a:I→ℚ) (b:J→ℚ) (hb:(∑ j,b j)≠0) (i:I) :
    (∑ j,flow a b i j)=a i := by
  unfold flow
  rw [←Finset.sum_div,←Finset.mul_sum]
  exact mul_div_cancel_right₀ _ hb

theorem flow_column (a:I→ℚ) (b:J→ℚ) (hb:(∑ j,b j)≠0)
    (hbal:(∑ i,a i)=(∑ j,b j)) (j:J) :
    (∑ i,flow a b i j)=b j := by
  unfold flow
  rw [←Finset.sum_div,←Finset.sum_mul,hbal,mul_comm]
  exact mul_div_cancel_right₀ _ hb

theorem flow_nonnegative (a:I→ℚ) (b:J→ℚ)
    (ha:∀ i,0≤a i) (hb:∀ j,0≤b j) (i:I) (j:J) :
    0≤flow a b i j := by
  exact div_nonneg (mul_nonneg (ha i) (hb j)) (Finset.sum_nonneg (fun j _=>hb j))

/-- Genuine normal disk bundle orientation over [0,1]:
the upper disk minus the lower disk minus the swept normal sphere.
Thus the latter enters the repaired cycle with its negative sign. -/
theorem signed_pair_replace
    (d:C→ₗ[ℚ]D) (bd:E→ₗ[ℚ]C) (hdb:d.comp bd=0)
    (rest z d₀ d₁ tube:C) (P:E)
    (hP:bd P=d₁-d₀-tube) (hz:z=rest+d₀-d₁)
    (hclosed:d z=0) (A:Submodule ℚ C) (hr:rest∈A) (ht:tube∈A) :
    ∃ z'∈A, d z'=0 ∧ z=z'+bd (-P) := by
  refine ⟨rest-tube,A.sub_mem hr ht,?_,?_⟩
  · have he:z=rest-tube+bd (-P):=by rw [hz,map_neg,hP]; abel
    rw [he,map_add] at hclosed
    have hzero:d (bd (-P))=0:=LinearMap.congr_fun hdb (-P)
    rw [hzero,add_zero] at hclosed
    exact hclosed
  · rw [hz,map_neg,hP]
    abel

/-- Exact weighted pairing of a balanced rational contact bank by one
tube and actual disk-bundle prism for each active edge. Zero weights are
allowed, and no path need be chosen for a zero flow edge (its receipt is
irrelevant). -/
theorem weighted_bank_replace
    (d:C→ₗ[ℚ]D) (bd:E→ₗ[ℚ]C) (hdb:d.comp bd=0)
    (a:I→ℚ) (b:J→ℚ) (hb:(∑ j,b j)≠0)
    (hbal:(∑ i,a i)=(∑ j,b j))
    (left:I→C) (right:J→C) (tube:I→J→C) (P:I→J→E)
    (hP:∀ i j,flow a b i j ≠ 0 → bd (P i j)=right j-left i-tube i j)
    (rest z:C) (hz:z=rest+(∑ i,a i • left i)-(∑ j,b j • right j))
    (hclosed:d z=0) (A:Submodule ℚ C) (hr:rest∈A)
    (ht:∀ i j,flow a b i j ≠ 0→tube i j∈A) :
    ∃ z'∈A, ∃ W:E, d z'=0 ∧ z=z'+bd W := by
  classical
  let t:C:=∑ i,∑ j,flow a b i j • tube i j
  let w:E:=∑ i,∑ j,flow a b i j • P i j
  have hmem:t∈A:=by
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    by_cases h:flow a b i j=0
    · simp [h]
    · exact A.smul_mem _ (ht i j h)
  have hleft:(∑ i,∑ j,flow a b i j • left i)=∑ i,a i • left i:=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.sum_smul,flow_row a b hb]
  have hright:(∑ i,∑ j,flow a b i j • right j)=∑ j,b j • right j:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←Finset.sum_smul,flow_column a b hb hbal]
  have hw:bd w=(∑ j,b j • right j)-(∑ i,a i • left i)-t:=by
    unfold w
    simp only [map_sum,map_smul]
    calc
      _ = ∑ i,∑ j,(flow a b i j • right j-flow a b i j • left i-flow a b i j • tube i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h:flow a b i j=0
        · simp [h]
        · rw [hP i j h,smul_sub,smul_sub]
      _ = _ := by
        simp only [Finset.sum_sub_distrib,hleft,hright,t]
  have he:z=rest-t+bd (-w):=by rw [hz,map_neg,hw]; abel
  refine ⟨rest-t,A.sub_mem hr hmem,-w,?_,he⟩
  rw [he,map_add] at hclosed
  have hzero:d (bd (-w))=0:=LinearMap.congr_fun hdb (-w)
  rw [hzero,add_zero] at hclosed
  exact hclosed

/-- Signed zero-total nonnegative contact bank has no active entries.
This pays the only excluded denominator case. -/
theorem zero_total_nonnegative (a:I→ℚ) (ha:∀ i,0≤a i)
    (hz:(∑ i,a i)=0) : ∀ i,a i=0 := by
  intro i
  have hle:a i≤∑ j,a j:=Finset.single_le_sum (f:=a) (fun j _=>ha j) (Finset.mem_univ i)
  rw [hz] at hle
  exact le_antisymm hle (ha i)

#print axioms flow_row
#print axioms flow_column
#print axioms signed_pair_replace
#print axioms weighted_bank_replace
#print axioms zero_total_nonnegative
end GSTNativeNormalTubeCancellation
