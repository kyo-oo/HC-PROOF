import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Three actual contact phase bins on one coupled torsion cover.
Geometry supplies the phase coordinates at P, Q, and O; this file checks
the exact incidence counts and independent zero-bin Gram sector. -/
namespace GSTNativeTwistedPhaseGraphGram
open scoped BigOperators

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

def bin (s : R) (z : R × R) : R := z.2 + s * z.1

def binSum (s : R) (w : R × R → ℚ) (q : R) : ℚ :=
  ∑ z, if bin s z = q then w z else 0

/-- Distinct slopes with unit difference intersect in exactly one phase. -/
theorem crossBin_unique (s t q r : R) (u : Rˣ) (hu : (u : R) = s-t) :
    ∃! z : R × R, bin s z = q ∧ bin t z = r := by
  let a := (q-r) * (↑u⁻¹ : R)
  refine ⟨(a,q-s*a), ⟨?_,?_⟩, ?_⟩
  · simp [bin]
  · have ha : (s-t)*a = q-r := by
      dsimp [a]
      rw [← hu]
      calc
        (u:R)*((q-r)*↑u⁻¹) = (q-r)*((u:R)*↑u⁻¹) := by ring
        _ = q-r := by simp
    unfold bin
    change q-s*a+t*a=r
    linear_combination -ha
  · rintro ⟨b,j⟩ ⟨hs,ht⟩
    change j+s*b=q at hs
    change j+t*b=r at ht
    have hb : (s-t)*b=q-r := by linear_combination hs-ht
    have hb' : b=a := by
      rw [← hu] at hb
      have hh := congrArg (fun x:R => x*(↑u⁻¹ : R)) hb
      calc
        b = ((u:R)*b)*↑u⁻¹ := by
          calc
            b = b*((u:R)*↑u⁻¹) := by simp
            _ = ((u:R)*b)*↑u⁻¹ := by ring
        _ = a := hh
    apply Prod.ext
    · exact hb'
    · change j=q-s*a
      rw [← hb',← hs]
      ring

theorem crossBin_count (s t q r : R) (u : Rˣ) (hu : (u : R) = s-t) :
    (∑ z : R × R, if bin s z=q ∧ bin t z=r then (1:ℚ) else 0)=1 := by
  obtain ⟨z,hz,huniq⟩ := crossBin_unique s t q r u hu
  rw [Finset.sum_eq_single z]
  · simp [hz]
  · intro w _ hne
    have hnot : ¬(bin s w=q ∧ bin t w=r) := fun h=>hne (huniq w h)
    simp [hnot]
  · simp

/-- Every genuine bin has one point for each first-coordinate label. -/
theorem bin_fiber_sum (s q : R) (w : R × R → ℚ) :
    binSum s w q = ∑ a:R, w (a,q-s*a) := by
  unfold binSum
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (q-s*a)]
  · simp [bin]
  · intro j _ hne
    have hn: ¬bin s (a,j)=q := by
      intro h
      apply hne
      change j+s*a=q at h
      rw [←h]
      ring
    simp [hn]
  · simp

theorem bin_count (s q : R) :
    binSum s (fun _=>1) q = (Fintype.card R : ℚ) := by
  rw [bin_fiber_sum]
  simp

theorem binSum_total (s : R) (w : R×R→ℚ) :
    (∑ q:R,binSum s w q)=∑ z:R×R,w z := by
  unfold binSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp

/-- Pulling a value along one contact bin preserves its own bin read
up to the number of phases. -/
theorem binSum_pull_same (s q : R) (f : R→ℚ) :
    binSum s (fun z=>f (bin s z)) q=(Fintype.card R:ℚ)*f q := by
  rw [bin_fiber_sum]
  simp [bin]

/-- Distinct unit slopes mix the bin reads exactly once per label. -/
theorem binSum_pull_cross (s t q:R) (u:Rˣ) (hu:(u:R)=s-t) (f:R→ℚ) :
    binSum s (fun z=>f (bin t z)) q=∑ r:R,f r := by
  unfold binSum
  calc
    (∑ z:R×R,if bin s z=q then f (bin t z) else 0) =
        ∑ z:R×R,∑ r:R,if bin s z=q ∧ bin t z=r then f r else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz:bin s z=q <;> simp [hz,eq_comm]
    _ = ∑ r:R,∑ z:R×R,if bin s z=q ∧ bin t z=r then f r else 0 :=
      Finset.sum_comm
    _ = ∑ r:R,f r := by
      apply Finset.sum_congr rfl
      intro r _
      have he : (∑ z:R×R,if bin s z=q ∧ bin t z=r then f r else 0) =
          (∑ z:R×R,if bin s z=q ∧ bin t z=r then (1:ℚ) else 0)*f r := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz:bin s z=q ∧ bin t z=r <;> simp [hz]
      rw [he,crossBin_count s t q r u hu,one_mul]

def contact (s t u : R) (z y : R×R) : ℚ :=
  (if bin s z=bin s y then 1 else 0) +
  (if bin t z=bin t y then 1 else 0) +
  (if bin u z=bin u y then 1 else 0) -
  (if z=y then (Fintype.card R:ℚ) else 0)

def gramRead (s t u : R) (w : R×R→ℚ) (z : R×R) : ℚ :=
  ∑ y,contact s t u z y * w y

def zeroBins (s t u : R) (w : R×R→ℚ) : Prop :=
  (∀ q,binSum s w q=0) ∧ (∀ q,binSum t w q=0) ∧ ∀ q,binSum u w q=0

/-- Genuine Gram contraction: the three authenticated contact bins
account for every off-diagonal contribution. -/
theorem gramRead_bins (s t u : R) (w : R×R→ℚ) (z : R×R) :
    gramRead s t u w z =
      binSum s w (bin s z)+binSum t w (bin t z)+binSum u w (bin u z)-
      (Fintype.card R:ℚ)*w z := by
  unfold gramRead contact binSum
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have h (v:R) : (∑ y:R×R,(if bin v z=bin v y then (1:ℚ) else 0)*w y)=
      ∑ y:R×R,if bin v y=bin v z then w y else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases he:bin v y=bin v z
    · simp [he]
    · simp [he,Ne.symm he]
  rw [h,h,h]
  congr 1
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hne
    simp [Ne.symm hne]
  · simp

theorem zeroBins_total (s t u:R) (w:R×R→ℚ) (h:zeroBins s t u w) :
    ∑ z:R×R,w z=0 := by
  rw [←binSum_total s]
  simp [h.1]

theorem gramRead_zeroBins (s t u:R) (w:R×R→ℚ) (h:zeroBins s t u w) (z:R×R) :
    gramRead s t u w z=-(Fintype.card R:ℚ)*w z := by
  rw [gramRead_bins,h.1,h.2.1,h.2.2]
  ring

theorem zeroBins_detected (s t u:R) (w:R×R→ℚ) (h:zeroBins s t u w)
    (hn : ∃ z,w z≠0) :
    ∃ z,gramRead s t u w z≠0 := by
  obtain ⟨z,hz⟩ := hn
  refine ⟨z,?_⟩
  rw [gramRead_zeroBins s t u w h]
  apply mul_ne_zero _ hz
  exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem zeroBins_strict_energy (s t u:R) (w:R×R→ℚ) (h:zeroBins s t u w)
    (hn : ∃ z,w z≠0) :
    (∑ z:R×R,w z*gramRead s t u w z)<0 := by
  obtain ⟨z,hz⟩ := hn
  have hp:(0:ℚ)<(Fintype.card R:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ y:R×R,0≤(Fintype.card R:ℚ)*w y^2 :=
    fun y=>mul_nonneg hp.le (sq_nonneg _)
  have hpos : 0<∑ y:R×R,(Fintype.card R:ℚ)*w y^2 := by
    apply Finset.sum_pos' (fun y _=>hterm y)
    exact ⟨z,Finset.mem_univ z,mul_pos hp (sq_pos_of_ne_zero hz)⟩
  have he : (∑ y:R×R,w y*gramRead s t u w y) =
      -(∑ y:R×R,(Fintype.card R:ℚ)*w y^2) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [gramRead_zeroBins s t u w h]
    ring
  rw [he]
  exact neg_neg_of_pos hpos

#print axioms crossBin_unique
#print axioms crossBin_count
#print axioms bin_fiber_sum
#print axioms binSum_pull_same
#print axioms binSum_pull_cross
#print axioms gramRead_bins
#print axioms zeroBins_detected
#print axioms zeroBins_strict_energy
end GSTNativeTwistedPhaseGraphGram
