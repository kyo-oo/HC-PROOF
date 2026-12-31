import GSTNativePacketGlue
import Mathlib.Data.Finset.Card

/-! Native source navigation within an actually discovered finite bank.
A source read selects actual same-X supports, never fabricated classes. -/
noncomputable section
open AlgebraicGeometry GSTGeometricRealizationStage2D GSTNativeCodimensionCyclePresentation
open GSTNativePacketGlue
open scoped BigOperators
namespace GSTNativeBankSearch
variable {X : Scheme} {p : ℕ}
attribute [local instance] Classical.decEq

def bank (s : Finset (CodimensionPoint X p)) (w : CodimensionPoint X p → ℚ) :
    codimensionCycles X p := ∑ x ∈ s, w x • codimensionPointCycle X p x

theorem bank_split (s t : Finset (CodimensionPoint X p)) (ht : t ⊆ s)
    (w : CodimensionPoint X p → ℚ) : bank s w = bank t w + bank (s \ t) w := by
  classical
  unfold bank
  simpa only [add_comm] using (Finset.sum_sdiff ht (f := fun x => w x • codimensionPointCycle X p x)).symm

theorem read_split (r : codimensionCycles X p →ₗ[ℚ] ℚ) (s t : Finset (CodimensionPoint X p))
    (ht : t ⊆ s) (w : CodimensionPoint X p → ℚ) (hit : r (bank s w) ≠ 0) :
    r (bank t w) ≠ 0 ∨ r (bank (s \ t) w) ≠ 0 := by
  by_cases h : r (bank t w) = 0
  · right
    intro h'
    apply hit
    rw [bank_split s t ht, map_add, h, h', add_zero]
  · exact Or.inl h

theorem balanced_split (r : codimensionCycles X p →ₗ[ℚ] ℚ) (s t : Finset (CodimensionPoint X p))
    (ht : t ⊆ s) (w : CodimensionPoint X p → ℚ) (hit : r (bank s w) ≠ 0)
    (h1 : 2*t.card ≤ s.card+1) (h2 : 2*(s\t).card ≤ s.card+1) :
    ∃ u ⊆ s, 2*u.card ≤ s.card+1 ∧ r (bank u w) ≠ 0 := by
  classical
  rcases read_split r s t ht w hit with h | h
  · exact ⟨t,ht,h1,h⟩
  · exact ⟨s\t,Finset.sdiff_subset,h2,h⟩

theorem native_bank_hit_atom (r : codimensionCycles X p →ₗ[ℚ] ℚ)
    (s : Finset (CodimensionPoint X p)) (w : CodimensionPoint X p → ℚ)
    (hit : r (bank s w) ≠ 0) :
    ∃ x ∈ s, w x ≠ 0 ∧ r (codimensionPointCycle X p x) ≠ 0 := by
  classical
  by_contra h
  apply hit
  unfold bank
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases hw : w x = 0
  · simp [hw]
  · have he : r (codimensionPointCycle X p x) = 0 := by
      by_contra hn
      exact h ⟨x,hx,hw,hn⟩
    simp [he]

theorem hit_atom_of_packet_read (r : codimensionCycles X p →ₗ[ℚ] ℚ)
    (w : Packet X p) (hit : r (realizeFiniteCodimensionPresentation X p w) ≠ 0) :
    ∃ x ∈ w.support, r (codimensionPointCycle X p x) ≠ 0 := by
  classical
  by_contra h
  apply hit
  rw [linearMap_realizeFiniteCodimensionPresentation]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x hx
  have hz : r (codimensionPointCycle X p x) = 0 := by
    by_contra hn
    exact h ⟨x,hx,hn⟩
  simp [hz]

end GSTNativeBankSearch
