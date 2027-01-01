import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic
namespace GSTNativeAmbientSeamHarmonicDescent
variable {F G H J : Type*}
  [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup J] [Module ℚ J]
theorem ddc_green_identity
    (d dc : F →ₗ[ℚ] G) (dprev : H →ₗ[ℚ] F)
    (dstar : F →ₗ[ℚ] H) (adj : G →ₗ[ℚ] F)
    (Λ : F →ₗ[ℚ] J) (Λup : G →ₗ[ℚ] H)
    (dcprev : J →ₗ[ℚ] H) (lap : F →ₗ[ℚ] F)
    (hcomm : ∀ x, dstar x = Λup (dc x) - dcprev (Λ x))
    (hlap : ∀ x, lap x = dprev (dstar x) + adj (d x))
    (α u : F) (hsolve : lap u = α) (hd : d u = 0) (hdc : dc u = 0) :
    dprev (dcprev (-Λ u)) = α := by
  rw [map_neg, ← hsolve, hlap, hcomm, hd, hdc, map_zero, map_zero,
    zero_sub, add_zero, map_neg]
theorem green_solution_closed
    (d dc : F →ₗ[ℚ] G) (lap : F →ₗ[ℚ] F) (lapup : G →ₗ[ℚ] G)
    (hdcomm : ∀ x, lapup (d x) = d (lap x))
    (hdccomm : ∀ x, lapup (dc x) = dc (lap x))
    (hdharm : ∀ x, lapup (d x) = 0 → d x = 0)
    (hdcharm : ∀ x, lapup (dc x) = 0 → dc x = 0)
    (α u : F) (hsolve : lap u = α) (hd : d α = 0) (hdc : dc α = 0) :
    d u = 0 ∧ dc u = 0 := by
  constructor
  · apply hdharm
    rw [hdcomm,hsolve,hd]
  · apply hdcharm
    rw [hdccomm,hsolve,hdc]
#print axioms ddc_green_identity
#print axioms green_solution_closed
section Conductor
variable {CN CS BN BS E0 E1 V : Type*}
 [AddCommGroup CN] [Module ℚ CN] [AddCommGroup CS] [Module ℚ CS]
 [AddCommGroup BN] [Module ℚ BN] [AddCommGroup BS] [Module ℚ BS]
 [AddCommGroup E0] [Module ℚ E0] [AddCommGroup E1] [Module ℚ E1]
 [AddCommGroup V] [Module ℚ V]
theorem conductor_seam_annihilation
 (dN : CN →ₗ[ℚ] BN) (dS : CS →ₗ[ℚ] BS)
 (dE : E1 →ₗ[ℚ] E0) (i : E1 →ₗ[ℚ] BN) (g : E1 →ₗ[ℚ] BS)
 (θN : BN →ₗ[ℚ] V) (θS : BS →ₗ[ℚ] V) (β : E0 →ₗ[ℚ] V)
 (hseam : ∀ e, θN (i e) - θS (g e) = β (dE e))
 (y : CN) (s : CS) (e : E1)
 (hy : dN y = i e) (hs : dS s = -g e) (he : dE e = 0) :
 θN (dN y) + θS (dS s) = 0 := by
 rw [hy,hs,map_neg,← sub_eq_add_neg,hseam,he,map_zero]
#print axioms conductor_seam_annihilation
end Conductor
end GSTNativeAmbientSeamHarmonicDescent
