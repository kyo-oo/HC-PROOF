import GSTOwnerExoticMixedReceipt
import waves.GSTNCohomologyV3

/-! # Exact width of the owner's navigation-gated N-cohomology
The navigation constant may vanish on some channels. The actual surviving
hole count, not the ambient or formal cardinality, is the usable rank.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticNavigation
open GSTOwnerExoticMixedReceipt

variable (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)

abbrev Active := {i : Fin s.holes // κ i ≠ 0}

def gateMatrix : Fin s.holes → Fin s.holes → ℚ :=
  fun j i => if i=j then κ j else 0

theorem gate_receipt_apply (c : GSTNCohomologyV3.HoleCoordinates s) (j : Fin s.holes) :
    receipt (gateMatrix s κ) c j = κ j * c j := by
  change (∑ i : Fin s.holes, (if i=j then κ j else 0)*c i) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem gate_receipt_is_original_navigation (c : GSTNCohomologyV3.HoleCoordinates s) :
    receipt (gateMatrix s κ) c = GSTNCohomologyV3.navigationGatedHoles s κ c := by
  funext j
  exact gate_receipt_apply s κ c j

def activeDeposit : (Active s κ → ℚ) →ₗ[ℚ] GSTNCohomologyV3.HoleCoordinates s where
  toFun c i := if h : κ i ≠ 0 then c ⟨i,h⟩ else 0
  map_add' a b := by
    ext i
    by_cases h : κ i ≠ 0
    · simp [h]
    · have hz : κ i = 0 := not_ne_iff.mp h
      simp [hz]
  map_smul' q a := by
    ext i
    by_cases h : κ i ≠ 0
    · simp [h]
    · have hz : κ i = 0 := not_ne_iff.mp h
      simp [hz]

/-- The exact original navigation gate's usable rank equals its number
of nonextinguished N-hole channels. The proof uses actual independent
coordinates, not an assumed geometry-to-cohomology realization. -/
theorem navigation_rank_exact :
    Module.finrank ℚ (LinearMap.range (receipt (gateMatrix s κ))) =
      Fintype.card (Active s κ) := by
  classical
  let G := receipt (gateMatrix s κ)
  let F := G.rangeRestrict.comp (activeDeposit s κ)
  have hF : Function.Injective F := by
    intro a b h
    funext i
    have hi := congrArg (fun q : LinearMap.range G => q.val i.val) h
    change G (activeDeposit s κ a) i.val = G (activeDeposit s κ b) i.val at hi
    rw [gate_receipt_apply,gate_receipt_apply] at hi
    change κ i.val * (if h : κ i.val ≠ 0 then a ⟨i.val,h⟩ else 0) =
      κ i.val * (if h : κ i.val ≠ 0 then b ⟨i.val,h⟩ else 0) at hi
    simpa [i.property, mul_left_cancel₀ i.property] using (mul_left_cancel₀ i.property hi)
  have hlo := LinearMap.finrank_le_finrank_of_injective hF
  rw [Module.finrank_pi] at hlo
  let read : LinearMap.range G →ₗ[ℚ] (Active s κ → ℚ) :=
    {toFun := fun q i => q.val i.val
     map_add' := by intros; rfl
     map_smul' := by intros; rfl}
  have hread : Function.Injective read := by
    intro q t h
    apply Subtype.ext
    funext i
    by_cases hi : κ i ≠ 0
    · exact congrArg (fun f : Active s κ → ℚ => f ⟨i,hi⟩) h
    · obtain ⟨a,ha⟩ := q.property
      obtain ⟨b,hb⟩ := t.property
      rw [← ha,← hb,gate_receipt_apply,gate_receipt_apply]
      simp [show κ i = 0 from not_ne_iff.mp hi]
  have hup := LinearMap.finrank_le_finrank_of_injective hread
  rw [Module.finrank_pi] at hup
  exact le_antisymm hup hlo

#print axioms gate_receipt_is_original_navigation
#print axioms navigation_rank_exact
end GSTOwnerExoticNavigation
