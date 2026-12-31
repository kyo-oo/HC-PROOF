import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
open scoped BigOperators
noncomputable section
namespace GSTNativeBarycentricComplement
variable {V : Type*} [Fintype V] [DecidableEq V]

def realization (K : Set (Finset V)) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ ∃ S ∈ K, ∀ v ∉ S, x v = 0}
def cut (B : Finset V) (x : V → ℝ) (v : V) : ℝ :=
  if v ∈ B then 0 else x v
def mass (B : Finset V) (x : V → ℝ) : ℝ := ∑ v, cut B x v

def complement (K : Set (Finset V)) (B : Finset V) : Set (V → ℝ) :=
  {x | x ∈ realization K ∧ 0 < mass B x}
def good (K : Set (Finset V)) (B : Finset V) : Set (V → ℝ) :=
  {x | x ∈ realization K ∧ ∀ v ∈ B, x v = 0}
def remap (B : Finset V) (x : V → ℝ) (v : V) := cut B x v / mass B x

theorem remap_sum (B : Finset V) (x : V → ℝ) (h : 0 < mass B x) :
    (∑ v, remap B x v) = 1 := by
  simp only [remap, ← Finset.sum_div]
  change mass B x / mass B x = 1
  exact div_self (ne_of_gt h)

theorem remap_of_bad (B : Finset V) (x : V → ℝ) (v : V) (h : v ∈ B) :
    remap B x v = 0 := by simp [remap, cut, h]

theorem remap_zero (B : Finset V) (x : V → ℝ) (v : V) (h : x v = 0) :
    remap B x v = 0 := by simp [remap,cut,h]

theorem remap_good (K : Set (Finset V)) (B : Finset V) (x : complement K B) :
    remap B x.val ∈ good K B := by
  obtain ⟨⟨hn, hs, S, hS, hz⟩,hm⟩ := x.property
  refine ⟨⟨?_, remap_sum B x.val hm, S,hS,?_⟩,remap_of_bad B x.val⟩
  · intro v
    apply div_nonneg _ hm.le
    simp only [cut]
    split_ifs
    · exact le_rfl
    · exact hn v
  · exact fun v hv => remap_zero B x.val v (hz v hv)

theorem mass_good (K : Set (Finset V)) (B : Finset V) (x : good K B) :
    mass B x.val = 1 := by
  obtain ⟨⟨_,hs,_⟩,hz⟩ := x.property
  rw [← hs]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h:v∈B
  · simp [cut,h,hz v h]
  · simp [cut,h]

theorem good_subset_complement (K : Set (Finset V)) (B : Finset V) :
    good K B ⊆ complement K B := by
  intro x hx
  refine ⟨hx.1,?_⟩
  rw [mass_good K B ⟨x,hx⟩]
  norm_num

theorem remap_fixed (K : Set (Finset V)) (B : Finset V) (x : good K B) :
    remap B x.val = x.val := by
  have hm := mass_good K B x
  funext v
  by_cases h:v∈B
  · simp [remap,cut,h,x.property.2 v h]
  · simp [remap,cut,h,hm]

def interp (B : Finset V) (t : ℝ) (x : V → ℝ) (v : V) :=
  (1-t)*x v+t*remap B x v

theorem interp_complement (K : Set (Finset V)) (B : Finset V)
    (t : ℝ) (h0:0≤t) (h1:t≤1) (x : complement K B) :
    interp B t x.val ∈ complement K B := by
  obtain ⟨⟨hn,hs,S,hS,hz⟩,hm⟩ := x.property
  have hR := remap_good K B x
  have hmR := mass_good K B (⟨remap B x.val,hR⟩ : good K B)
  refine ⟨⟨?_,?_,S,hS,?_⟩,?_⟩
  · intro v
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hn v))
      (mul_nonneg h0 (hR.1.1 v))
  · simp only [interp,Finset.sum_add_distrib,← Finset.mul_sum,hs,hR.1.2.1]
    ring
  · intro v hv
    simp [interp,hz v hv,remap_zero B x.val v (hz v hv)]
  · have hterm (v:V) : cut B (interp B t x.val) v =
        (1-t)*cut B x.val v+t*cut B (remap B x.val) v := by
      by_cases hv:v∈B <;> simp [cut,interp,hv]
    simp only [mass,hterm,Finset.sum_add_distrib,← Finset.mul_sum]
    change 0 < (1-t)*mass B x.val+t*mass B (remap B x.val)
    rw [hmR]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hm.le]

theorem interp_zero (B : Finset V) (x : V→ℝ) : interp B 0 x = x := by
  ext v
  simp [interp]
theorem interp_one (B : Finset V) (x : V→ℝ) : interp B 1 x = remap B x := by
  ext v
  simp [interp]
theorem interp_fixed (K : Set (Finset V)) (B : Finset V) (t:ℝ) (x : good K B):
    interp B t x.val = x.val := by
  ext v
  simp only [interp, remap_fixed K B x]
  ring

theorem continuous_cut (B : Finset V) (v:V) : Continuous (fun x:V→ℝ => cut B x v) := by
  by_cases hv:v∈B
  · simpa [cut,hv] using (continuous_const : Continuous (fun _ : V→ℝ => (0:ℝ)))
  · simpa [cut,hv] using (continuous_apply v : Continuous (fun x:V→ℝ => x v))
theorem continuous_mass (B : Finset V) : Continuous (mass B : (V→ℝ)→ℝ) := by
  unfold mass
  exact continuous_finsetSum _ (fun v _ => continuous_cut B v)

theorem continuous_remap (K : Set (Finset V)) (B : Finset V) :
    Continuous (fun x:complement K B => remap B x.val) := by
  apply continuous_pi
  intro v
  exact ((continuous_cut B v).comp continuous_subtype_val).div
    ((continuous_mass B).comp continuous_subtype_val) (fun x =>ne_of_gt x.property.2)

def retract (K : Set (Finset V)) (B : Finset V) : complement K B → good K B :=
  fun x => ⟨remap B x.val,remap_good K B x⟩
theorem continuous_retract (K : Set (Finset V)) (B : Finset V) : Continuous (retract K B) :=
  (continuous_remap K B).subtype_mk (fun x => remap_good K B x)

def homotopy (K : Set (Finset V)) (B : Finset V) :
    (Set.Icc (0:ℝ) 1) × complement K B → complement K B :=
  fun z => ⟨interp B z.1.val z.2.val,interp_complement K B z.1.val z.1.property.1 z.1.property.2 z.2⟩
theorem continuous_homotopy (K : Set (Finset V)) (B : Finset V) : Continuous (homotopy K B) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  let T : (Set.Icc (0:ℝ) 1) × complement K B → ℝ := fun z => z.1.val
  have hT : Continuous T := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun z:(Set.Icc (0:ℝ) 1) × complement K B => z.2.val v) :=
    (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
  have hR : Continuous (fun z:(Set.Icc (0:ℝ) 1) × complement K B => remap B z.2.val v) :=
    (continuous_apply v).comp ((continuous_remap K B).comp continuous_snd)
  exact ((continuous_const.sub hT).mul hx).add (hT.mul hR)
theorem mass_pos_iff_not_supported (K : Set (Finset V)) (B : Finset V) (x : V→ℝ)
    (hx : x ∈ realization K) :
    0 < mass B x ↔ ¬ (∀ v ∉ B, x v = 0) := by
  constructor
  · intro hm hz
    have he : mass B x = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv:v∈B <;> simp [cut,hv,hz]
    linarith
  · intro hn
    push Not at hn
    obtain ⟨v,hv,hz⟩ := hn
    have hpos : 0 < x v := lt_of_le_of_ne (hx.1 v) (Ne.symm hz)
    have hle : cut B x v ≤ mass B x := by
      unfold mass
      apply Finset.single_le_sum (f := fun i => cut B x i)
      · intro i _
        by_cases hi:i∈B <;> simp [cut,hi,hx.1 i]
      · exact Finset.mem_univ v
    rw [cut,if_neg hv] at hle
    exact hpos.trans_le hle

def inclusion (K : Set (Finset V)) (B : Finset V) : good K B → complement K B :=
  fun x => ⟨x.val,good_subset_complement K B x.property⟩

theorem continuous_include (K : Set (Finset V)) (B : Finset V) : Continuous (inclusion K B) :=
  continuous_subtype_val.subtype_mk (fun x => good_subset_complement K B x.property)

theorem retract_include (K : Set (Finset V)) (B : Finset V) (x : good K B) :
    retract K B (inclusion K B x) = x := Subtype.ext (remap_fixed K B x)

theorem homotopy_start (K : Set (Finset V)) (B : Finset V) (x : complement K B) :
    homotopy K B (⟨0,by norm_num⟩,x) = x := Subtype.ext (interp_zero B x.val)

theorem homotopy_end (K : Set (Finset V)) (B : Finset V) (x : complement K B) :
    homotopy K B (⟨1,by norm_num⟩,x) = inclusion K B (retract K B x) :=
  Subtype.ext (interp_one B x.val)

theorem homotopy_stationary (K : Set (Finset V)) (B : Finset V)
    (t : Set.Icc (0:ℝ) 1) (x : good K B) :
    homotopy K B (t,inclusion K B x) = inclusion K B x :=
  Subtype.ext (interp_fixed K B t.val x)


def restrict (K : Set (Finset V)) (B:Finset V) : Set (Finset V) :=
  {S | S∈K ∧ S⊆B}

theorem realization_restrict (K : Set (Finset V)) (B : Finset V)
    (hdown : ∀ S∈K, ∀ T⊆S,T∈K) (x : V→ℝ) :
    x ∈ realization (restrict K B) ↔ x∈realization K ∧ (∀ v∉B, x v=0) := by
  constructor
  · rintro ⟨hn,hs,S,⟨hS,hSB⟩,hz⟩
    exact ⟨⟨hn,hs,S,hS,hz⟩,fun v hv => hz v (fun h => hv (hSB h))⟩
  · rintro ⟨⟨hn,hs,S,hS,hz⟩,hb⟩
    refine ⟨hn,hs,S∩B,⟨hdown S hS (S∩B) Finset.inter_subset_left,Finset.inter_subset_right⟩,?_⟩
    intro v hv
    by_cases h:v∈S
    · exact hb v (fun hB => hv (Finset.mem_inter.mpr ⟨h,hB⟩))
    · exact hz v h

theorem complement_eq_difference (K : Set (Finset V)) (B : Finset V)
    (hdown : ∀ S∈K, ∀ T⊆S,T∈K) :
    complement K B = realization K \ realization (restrict K B) := by
  ext x
  constructor
  · rintro ⟨hx,hm⟩
    exact ⟨hx, fun h => (mass_pos_iff_not_supported K B x hx).mp hm
      ((realization_restrict K B hdown x).mp h).2⟩
  · rintro ⟨hx,hn⟩
    exact ⟨hx,(mass_pos_iff_not_supported K B x hx).mpr
      (fun h => hn ((realization_restrict K B hdown x).mpr ⟨hx,h⟩))⟩

theorem good_eq_restriction (K : Set (Finset V)) (B : Finset V)
    (hdown : ∀ S∈K, ∀ T⊆S,T∈K) :
    good K B = realization (restrict K (Finset.univ \ B)) := by
  ext x
  rw [realization_restrict K (Finset.univ \ B) hdown x]
  change x∈realization K ∧ (∀ v∈B,x v=0) ↔
    x∈realization K ∧ (∀ v∉Finset.univ \ B,x v=0)
  simp

#print axioms complement_eq_difference
#print axioms good_eq_restriction

#print axioms mass_pos_iff_not_supported
#print axioms continuous_homotopy
#print axioms homotopy_stationary
#print axioms retract_include
#print axioms remap_fixed
end GSTNativeBarycentricComplement

