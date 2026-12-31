import GSTNativeQFluxPlaquette

/-! If repairs are endpoint differences of vertex pulses, varying genuine
support between vertices is still integrable. A nonzero same-endpoint
seam needs an edge-local defect not represented by any single vertex
assignment. This does not rule out incidence branches; it locates the
separate receipt needed to turn their actual support asymmetry into
nonzero q curvature. -/
noncomputable section
namespace GSTNativePlacementEdgeDefect
open GSTNativeQFluxPlaquette
variable {A H : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H]
variable {cl : A →ₗ[ℚ] H} {q : H →ₗ[ℚ] ℚ}

/-- No restriction on how genuine vertex supports vary. -/
theorem curl_eq_edge_defect (P : Placement cl q) (Z : ℕ → ℕ → A)
    (Dx Dy : ℕ → ℕ → A)
    (hx : ∀ i j, P.xRepair i j = Z i j - Z (i+1) j + Dx i j)
    (hy : ∀ i j, P.yRepair i j = Z i j - Z i (j+1) + Dy i j)
    (i j : ℕ) :
    -curl P i j = q (cl (Dx i j + Dy (i+1) j - Dx i (j+1) - Dy i j)) := by
  rw [← plaquette_read]
  congr 2
  unfold cycle
  rw [hx,hy,hx,hy]
  abel

/-- Actual support placement alone pays no curvature if the extra
edge-local defect is silent to this prescribed q. -/
theorem flat_of_blind_defects (P : Placement cl q) (Z : ℕ → ℕ → A)
    (Dx Dy : ℕ → ℕ → A)
    (hx : ∀ i j, P.xRepair i j = Z i j - Z (i+1) j + Dx i j)
    (hy : ∀ i j, P.yRepair i j = Z i j - Z i (j+1) + Dy i j)
    (hDx : ∀ i j, q (cl (Dx i j)) = 0)
    (hDy : ∀ i j, q (cl (Dy i j)) = 0) (i j : ℕ) :
    curl P i j = 0 := by
  have h := curl_eq_edge_defect P Z Dx Dy hx hy i j
  simp only [map_add,map_sub,hDx,hDy,add_zero,sub_zero] at h
  exact neg_eq_zero.mp h

/-- Nonzero curvature must expose at least one edge-local repair defect,
not merely a different geometric support at an intermediate vertex. -/
theorem source_of_edge_defect (P : Placement cl q) (Z : ℕ → ℕ → A)
    (Dx Dy : ℕ → ℕ → A)
    (hx : ∀ i j, P.xRepair i j = Z i j - Z (i+1) j + Dx i j)
    (hy : ∀ i j, P.yRepair i j = Z i j - Z i (j+1) + Dy i j)
    (i j : ℕ) (h : curl P i j ≠ 0) :
    q (cl (Dx i j)) ≠ 0 ∨ q (cl (Dy (i+1) j)) ≠ 0 ∨
      q (cl (Dx i (j+1))) ≠ 0 ∨ q (cl (Dy i j)) ≠ 0 := by
  by_contra hn
  push Not at hn
  have he := curl_eq_edge_defect P Z Dx Dy hx hy i j
  simp only [map_add,map_sub,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,add_zero,sub_zero] at he
  exact h (neg_eq_zero.mp he)

#print axioms curl_eq_edge_defect
#print axioms flat_of_blind_defects
#print axioms source_of_edge_defect
end GSTNativePlacementEdgeDefect
