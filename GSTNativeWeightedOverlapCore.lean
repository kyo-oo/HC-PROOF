import GSTNativeDetectorCyclePairing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact owner receipt formula, isolated from the heavyweight
owner integration dependency cone. Gain constraints must be actual
measured overlap readbacks. No class or geometry is assumed to exist. -/
noncomputable section
namespace GSTNativeWeightedOverlapCore
open scoped BigOperators
variable {I J C : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C]

def receipt (M : J → I → ℚ) : (I → ℚ) →ₗ[ℚ](J → ℚ) where
  toFun c j := ∑ i, M j i * c i
  map_add' a b := by ext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' q a := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def weightedLift (c:J→C) (gain:J→ℚ) : (C→ℚ)→ₗ[ℚ](J→ℚ) where
  toFun a j := gain j*a (c j)
  map_add' a b := by ext j; simp [mul_add]
  map_smul' t a := by ext j; simp [mul_assoc,mul_left_comm,mul_comm]

theorem weighted_receipt_factor (M:J→I→ℚ) (c:J→C) (gain:J→ℚ) (s:C→J)
    (h:∀j i,M j i=gain j*M (s (c j)) i) :
    receipt M=(weightedLift c gain).comp (receipt (fun k i=>M (s k) i)) := by
  apply LinearMap.ext
  intro a
  funext j
  change (∑ i,M j i*a i) = gain j*(∑ i,M (s (c j)) i*a i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h j i]
  ring

theorem weighted_receipt_rank (M:J→I→ℚ) (c:J→C) (gain:J→ℚ) (s:C→J)
    (h:∀j i,M j i=gain j*M (s (c j)) i) :
    Module.finrank ℚ (LinearMap.range (receipt M))≤Fintype.card C := by
  have hf:=weighted_receipt_factor M c gain s h
  have hsub : LinearMap.range (receipt M)≤LinearMap.range (weightedLift c gain) := by
    rw [hf]
    rintro y ⟨x,rfl⟩
    exact ⟨receipt (fun k i=>M (s k) i) x,rfl⟩
  exact (Submodule.finrank_mono hsub).trans (by simpa using (weightedLift c gain).finrank_range_le)

inductive GainPath (V:Type*) (E:Type*) (l r:E→V) (gain:E→ℚ) : V→V→ℚ→Prop
  | id (x:V) : GainPath V E l r gain x x 1
  | fwd (e:E) : GainPath V E l r gain (l e) (r e) (gain e)
  | rev (e:E) (h:gain e≠0) : GainPath V E l r gain (r e) (l e) ((gain e)⁻¹)
  | comp {x y z:V} {a b:ℚ} : GainPath V E l r gain x y a →
      GainPath V E l r gain y z b → GainPath V E l r gain x z (b*a)

/-- Actual edge constraints, once independently measured, telescope
through arbitrary twisted native navigation paths. -/
theorem gain_path_read {V E:Type*} (l r:E→V) (gain:E→ℚ) (m:V→ℚ)
    (hedge:∀ e,m (r e)=gain e*m (l e)) {x y:V} {a:ℚ}
    (h:GainPath V E l r gain x y a) : m y=a*m x := by
  induction h with
  | id x => simp
  | fwd e => exact hedge e
  | rev e he =>
    rw [hedge e,←mul_assoc,inv_mul_cancel₀ he,one_mul]
  | comp h1 h2 ih1 ih2 =>
    rw [ih2,ih1,mul_assoc]

/-- A nontrivial coherent loop cannot create a new free read. -/
theorem nontrivial_holonomy_zero {V E:Type*} (l r:E→V) (gain:E→ℚ) (m:V→ℚ)
    (hedge:∀ e,m (r e)=gain e*m (l e)) {x:V} {a:ℚ}
    (h:GainPath V E l r gain x x a) (ha:a≠1) : m x=0 := by
  have he:=gain_path_read l r gain m hedge h
  have hm:(a-1)*m x=0 := by linear_combination -he
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr ha)

#print axioms weighted_receipt_rank
#print axioms nontrivial_holonomy_zero
end GSTNativeWeightedOverlapCore
