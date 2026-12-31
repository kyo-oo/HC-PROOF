import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
noncomputable section
namespace GSTNativeAffineComapIdeal
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
open Scheme.IdealSheafData
/-- Scheme-theoretic ideal pullback along the actual affine map. -/
theorem affine_comap_ideal_top (I : Y.IdealSheafData) :
    (I.comap f).ideal ⟨⊤,isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤,isAffineOpen_top Y⟩).map f.appTop.hom := by
  let J := ofIdealTop ((I.ideal ⟨⊤,isAffineOpen_top Y⟩).map f.appTop.hom)
  have hread (L : X.IdealSheafData) : I.comap f ≤ L ↔ J ≤ L := by
    rw [← le_map_iff_comap_le]
    have hmap := ideal_map_of_isAffineHom L f ⟨⊤,isAffineOpen_top Y⟩
    change (L.map f).ideal ⟨⊤,isAffineOpen_top Y⟩ =
      (L.ideal ⟨⊤,isAffineOpen_top X⟩).comap f.appTop.hom at hmap
    constructor
    · intro h
      apply le_of_isAffine
      have h₀ := h ⟨⊤,isAffineOpen_top Y⟩
      rw [hmap] at h₀
      simpa [J] using (Ideal.map_le_iff_le_comap.mpr h₀)
    · intro h
      apply le_of_isAffine
      rw [hmap, ← Ideal.map_le_iff_le_comap]
      have h₀ := h ⟨⊤,isAffineOpen_top X⟩
      simpa [J] using h₀
  have hJ : I.comap f = J :=
    le_antisymm ((hread J).mpr le_rfl) ((hread (I.comap f)).mp le_rfl)
  rw [hJ]
  simp [J]
#print axioms affine_comap_ideal_top
end GSTNativeAffineComapIdeal
