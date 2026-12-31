import GSTNativeJacobianSmoothGlue
import GSTNativeProjectiveStalkJacobian

namespace GSTNativeProjectiveJacobianSheaf
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open GSTNativeProjectiveJetPadding GSTNativeProjectiveStalkJacobian GSTNativeProjectiveOverlapJacobian
open GSTNativeJacobianSheafGlue GSTNativeJacobianSmoothGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
universe u
variable {σ K : Type u} [CommRing K] [Finite σ] {Y : Scheme.{u}}
variable (e : Y ⟶ P (σ:=σ) (K:=K)) [IsClosedImmersion e]

/-- Actual original-variety pullbacks of the affine projective coordinate charts. -/
def projectiveChart (a : σ) : Y.affineOpens :=
  ⟨e ⁻¹ᵁ U (K:=K) a, (Proj.isAffineOpen_basicOpen _ (X a : MvPolynomial σ K)
      (isHomogeneous_X K a) (by omega)).preimage e⟩

/-- A genuine normalized degree-n homogeneous polynomial restricted to original Y. -/
def localSection (a : σ) (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    Γ(Y,(projectiveChart e a).1) :=
  (Proj.awayToSection _ (X a : MvPolynomial σ K) ≫ e.app (U (K:=K) a)) (frac a n f hf)

abbrev W (a b : σ) := overlap (projectiveChart e b) (projectiveChart e a)

theorem W_le (a b : σ) : W e a b ≤ e ⁻¹ᵁ Uab (K:=K) a b := by
  rw [W, overlap_eq]
  change (e ⁻¹ᵁ U (K:=K) b) ⊓ (e ⁻¹ᵁ U (K:=K) a) ≤ e ⁻¹ᵁ Uab (K:=K) a b
  rw [Uab, Proj.basicOpen_mul, ← U, ← U, Scheme.Hom.preimage_inf, inf_comm]

/-- Actual common chart pullback of degree-zero localization. -/
def overlapSectionMap (a b : σ) : Overlap (K:=K) a b →+* Γ(Y,W e a b) :=
  (Proj.awayToSection _ (X a * X b : MvPolynomial σ K) ≫
    e.appLE (Uab (K:=K) a b) (W e a b) (W_le e a b)).hom

set_option backward.isDefEq.respectTransparency false in
theorem section_left (a b : σ) (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    overlapSectionMap e a b (leftMap (K:=K) a b (frac a n f hf)) =
      fromRight (projectiveChart e b) (projectiveChart e a) (localSection e a n f hf) := by
  have h : W e a b ≤ e ⁻¹ᵁ U (K:=K) a := by
    rw [W,overlap_eq]; exact inf_le_right
  have H : (CommRingCat.ofHom (leftMap (K:=K) a b) ≫
      Proj.awayToSection _ (X a * X b : MvPolynomial σ K) ≫
      e.appLE (Uab (K:=K) a b) (W e a b) (W_le e a b)) =
      Proj.awayToSection _ (X a : MvPolynomial σ K) ≫ e.app (U (K:=K) a) ≫
        Y.presheaf.map (homOfLE h).op := by
    rw [← Category.assoc]
    unfold leftMap
    rw [Proj.awayMap_awayToSection, Category.assoc, e.map_appLE,
      e.app_eq_appLE, e.appLE_map]
  exact congrArg (fun φ => φ (frac a n f hf)) H

set_option backward.isDefEq.respectTransparency false in
theorem section_right (a b : σ) (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    overlapSectionMap e a b (rightMap (K:=K) a b (frac b n f hf)) =
      fromLeft (projectiveChart e b) (projectiveChart e a) (localSection e b n f hf) := by
  have h : W e a b ≤ e ⁻¹ᵁ U (K:=K) b := by
    rw [W,overlap_eq]; exact inf_le_left
  have H : (CommRingCat.ofHom (rightMap (K:=K) a b) ≫
      Proj.awayToSection _ (X a * X b : MvPolynomial σ K) ≫
      e.appLE (Uab (K:=K) a b) (W e a b) (W_le e a b)) =
      Proj.awayToSection _ (X b : MvPolynomial σ K) ≫ e.app (U (K:=K) b) ≫
        Y.presheaf.map (homOfLE h).op := by
    rw [← Category.assoc]
    unfold rightMap
    rw [Proj.awayMap_awayToSection, Category.assoc, e.map_appLE,
      e.app_eq_appLE, e.appLE_map]
  exact congrArg (fun φ => φ (frac b n f hf)) H

theorem actual_transition (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    ∀ a b, ∃ u v : Γ(Y,W e a b), u*v=1 ∧
      fromRight (projectiveChart e b) (projectiveChart e a) (localSection e a n f hf) =
      u*fromLeft (projectiveChart e b) (projectiveChart e a) (localSection e b n f hf) := by
  intro a b
  obtain ⟨u,v,hu,he⟩ := pullback_section_transition a b n f hf (overlapSectionMap e a b)
  exact ⟨u,v,hu,by simpa only [section_left,section_right] using he⟩

variable [Y.IsSeparated]

/-- Exact global Jacobian ideal sheaf cut by the given homogeneous equation on
the original embedded smooth projective scheme. -/
def nativeJacobianSheaf (g : Y ⟶ Spec (CommRingCat.of K))
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) : Y.IdealSheafData :=
  smoothJacobianSheaf g (projectiveChart e) (fun a => localSection e a n f hf)

theorem nativeJacobianSheaf_ideal (g : Y ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) (i : σ) :
    (nativeJacobianSheaf e g n f hf).ideal (projectiveChart e i) =
      chartJac (baseScalar g) (projectiveChart e i) (localSection e i n f hf) :=
  smoothJacobianSheaf_ideal g _ _ (actual_transition e n f hf) i

theorem nativeJacobianSheaf_support (g : Y ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) (i : σ) (y : Y)
    (hy : y ∈ (projectiveChart e i).1) :
    y ∈ (nativeJacobianSheaf e g n f hf).support ↔
      y ∈ Y.zeroLocus (U := (projectiveChart e i).1)
        (chartJac (baseScalar g) (projectiveChart e i) (localSection e i n f hf)) :=
  smoothJacobianSheaf_support g _ _ (actual_transition e n f hf) i y hy

end
end GSTNativeProjectiveJacobianSheaf
#print axioms GSTNativeProjectiveJacobianSheaf.nativeJacobianSheaf_ideal
#print axioms GSTNativeProjectiveJacobianSheaf.nativeJacobianSheaf_support
