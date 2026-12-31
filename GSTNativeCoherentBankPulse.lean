import GSTNativeCoherentIdealPulse
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Order.KrullDimension

/-! Finite common-grade bank: actual closed subsets, not abstract labels. -/
noncomputable section
open AlgebraicGeometry TopologicalSpace
namespace GSTNativeCoherentIdealPulse

theorem eq_of_same_grade_mem_closure (X : Scheme) (p : ℕ) (x y : X)
    (hx : Order.coheight x = p) (hy : Order.coheight y = p)
    (h : y ∈ closure ({x} : Set X)) : y = x := by
  have hle : y ≤ x := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr h)
  by_contra hne
  have hlt : y < x := by
    rw [lt_iff_le_not_ge]
    refine ⟨hle,?_⟩
    intro hge
    exact hne (inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hge).antisymm
      (Scheme.le_iff_specializes.mp hle)))
  have hfin : Order.coheight x < ⊤ := by simp [hx]
  have he := Order.coheight_strictAnti hlt hfin
  rw [hx, hy] at he
  exact (lt_irrefl _ he)

def finiteBankPulse (X : Scheme) (s : Finset X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨⋃ x ∈ s, closure ({x} : Set X), isClosed_biUnion_finset (fun _ _ => isClosed_closure)⟩

theorem finiteBankPulse_support (X : Scheme) (s : Finset X) :
    (finiteBankPulse X s).support =
    ⟨⋃ x ∈ s, closure ({x} : Set X), isClosed_biUnion_finset (fun _ _ => isClosed_closure)⟩ := by
  ext y
  simp [finiteBankPulse]

theorem finiteBankPulse_grade (X : Scheme) (p : ℕ) (s : Finset X)
    (hbank : ∀ x ∈ s, Order.coheight x = p) (y : X)
    (hy : Order.coheight y = p) :
    y ∈ (finiteBankPulse X s).support ↔ y ∈ s := by
  classical
  rw [finiteBankPulse_support]
  change y ∈ ⋃ x ∈ s, closure ({x} : Set X) ↔ y ∈ s
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨x,hx,h⟩
    rwa [eq_of_same_grade_mem_closure X p x y (hbank x hx) hy h]
  · intro h
    exact ⟨y,h,subset_closure (Set.mem_singleton y)⟩

end GSTNativeCoherentIdealPulse
