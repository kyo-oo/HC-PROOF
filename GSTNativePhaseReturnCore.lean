import Mathlib.Topology.LocallyFinsupp.Pushforward
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-!
# Genuine phase-return firewall
The geometric phase components in the coupled torsion source have distinct
actual generic points. If their genuine finite return map has a common
destination and common residue degree in each phase bank, every zero-sum
signed bank is killed at the raw algebraic-cycle level. The result does not
assume the existence of a detecting cycle class, nor merely assert a
coordinate-class projection. The actual Mathlib weighted-cycle map is used.
-/
noncomputable section
namespace GSTNativePhaseReturnCore
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
open Set Topology TopologicalSpace

variable {X Y I G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [PrespectralSpace Y] [Fintype I] [Fintype G]

/-- A finite signed bank of actual generic points. -/
def signedBank (x : I × G → X) (w : I × G → ℚ) : Function.locallyFinsupp X ℚ := by
  classical
  exact ∑ t, Function.locallyFinsuppWithin.single (x t) (w t)

theorem signedBank_apply (x : I × G → X) (w : I × G → ℚ) (y : X) :
    signedBank x w y = ∑ t, if y = x t then w t else 0 := by
  classical
  simp [signedBank, Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply, Pi.single_apply]

theorem signedBank_at (x : I × G → X) (hx : Function.Injective x)
    (w : I × G → ℚ) (t : I × G) :
    signedBank x w (x t) = w t := by
  classical
  rw [signedBank_apply]
  simp only [hx.eq_iff]
  simp

theorem signedBank_outside (x : I × G → X) (w : I × G → ℚ)
    (y : X) (hy : y ∉ Set.range x) : signedBank x w y = 0 := by
  classical
  rw [signedBank_apply]
  apply Finset.sum_eq_zero
  intro t ht
  exact if_neg (fun he => hy ⟨t, he.symm⟩)

/-- Exact evaluation of the genuine raw cycle pushforward on this finite
bank: no cycle-class or cohomological naturality premise enters. -/
theorem actual_return_eval (f : X → Y) (hf : IsSpectralMap f) (ω : X → ℚ)
    (x : I × G → X) (hx : Function.Injective x)
    (w : I × G → ℚ) (y : Y) :
    Function.locallyFinsupp.map f ω hf (signedBank x w) y =
      ∑ t, if f (x t) = y then
        w t * ω (x t) else 0 := by
  classical
  let g : X → ℚ := fun u => if f u = y then
    signedBank x w u * ω u else 0
  have hs : Function.support g ⊆ (Finset.univ.image x : Finset X) := by
    intro u hu
    by_contra hnot
    have houtside : u ∉ Set.range x := by
      rintro ⟨t, rfl⟩
      exact hnot (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    have hz := signedBank_outside x w u houtside
    apply hu
    simp [g, hz]
  rw [Function.locallyFinsupp.map_apply]
  change (∑ᶠ u ∈ (f) ⁻¹' {y},
      signedBank x w u * ω u) = _
  have he : (∑ᶠ u ∈ (f) ⁻¹' {y},
      signedBank x w u * ω u) = ∑ᶠ u, g u := by
    rw [finsum_mem_def]
    congr 1
  rw [he, finsum_eq_sum_of_support_subset g hs]
  rw [Finset.sum_image (fun _ _ _ _ h => hx h)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [g, signedBank_at x hx]

/-- Every zero-sum phase bank is killed by the actual geometric return
map when all phase points in each row have the same destination and
the same genuine residue-weight coefficient. Distinct rows may have
coincident destinations; the theorem remains valid. -/
theorem actual_phase_return_zero (f : X → Y) (hf : IsSpectralMap f) (ω : X → ℚ)
    (x : I × G → X) (hx : Function.Injective x)
    (w : I × G → ℚ) (dest : I → Y) (d : I → ℚ)
    (hdest : ∀ i g, f (x (i,g)) = dest i)
    (hdeg : ∀ i g, ω (x (i,g)) = d i)
    (hw : ∀ i, ∑ g, w (i,g) = 0) :
    Function.locallyFinsupp.map f ω hf (signedBank x w) = 0 := by
  classical
  ext y
  change Function.locallyFinsupp.map f ω hf (signedBank x w) y = 0
  rw [actual_return_eval f hf ω x hx w y]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_eq_zero
  intro i _
  simp only [hdest, hdeg]
  by_cases h : dest i = y
  · simp only [h, if_pos]
    rw [← Finset.sum_mul, hw, zero_mul]
  · simp [h]

/-- In particular a nonzero read of a raw return is impossible for all
same-destination, constant-degree rows, regardless of the chosen class
read. A proposed successful return must break an actual geometric row. -/
theorem actual_return_forces_geometric_phase_break (f : X → Y) (hf : IsSpectralMap f) (ω : X → ℚ)
    (x : I × G → X) (hx : Function.Injective x)
    (w : I × G → ℚ) (dest : I → Y) (d : I → ℚ)
    (hw : ∀ i, ∑ g, w (i,g) = 0)
    (q : Function.locallyFinsupp Y ℚ →+ ℚ)
    (hread : q (Function.locallyFinsupp.map f ω hf (signedBank x w)) ≠ 0) :
    (∃ i g, f (x (i,g)) ≠ dest i) ∨
      (∃ i g, ω (x (i,g)) ≠ d i) := by
  classical
  by_contra! h
  apply hread
  rw [actual_phase_return_zero f hf ω x hx w dest d h.1 h.2 hw, map_zero]

#print axioms signedBank_at
#print axioms actual_return_eval
#print axioms actual_phase_return_zero
#print axioms actual_return_forces_geometric_phase_break
end GSTNativePhaseReturnCore
