import GSTNativeJacobianSmoothGlue
import GSTNativeLinearAxisOverlap
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Actual original-X global Jacobian ideal sheaf from arbitrary finite
degree-one chart family. In particular include every standard coordinate
and the chosen common bank axis, so local exact pencil lengths and global
off-bank screen concern the same coherent ideal. -/
namespace GSTNativeLinearAxisJacobianSheaf
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open GSTNativeLinearAxisChart GSTNativeLinearAxisOverlap
open GSTNativeJacobianSheafGlue GSTNativeJacobianSmoothGlue
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
universe u
variable {σ K : Type u} [CommRing K] {Y : Scheme.{u}}
variable (e : Y ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
variable {J : Type*} [Finite J]
variable (a : J → MvPolynomial σ K) (ha : ∀ i, (a i).IsHomogeneous 1)

def chart (i : J) : Y.affineOpens :=
  ⟨e ⁻¹ᵁ Proj.basicOpen _ (a i), (Proj.isAffineOpen_basicOpen _ _ (ha i) zero_lt_one).preimage e⟩

def localSection (i : J) (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    Γ(Y,(chart e a ha i).1) :=
  (Proj.awayToSection _ (a i) ≫ e.app (Proj.basicOpen _ (a i))) (frac (a i) (ha i) n f hf)

abbrev W (i j : J) := overlap (chart e a ha j) (chart e a ha i)

theorem W_le (i j : J) :
    W e a ha i j ≤ e ⁻¹ᵁ Proj.basicOpen _ (a i*a j) := by
  rw [W,overlap_eq]
  change (e ⁻¹ᵁ Proj.basicOpen _ (a j)) ⊓ (e ⁻¹ᵁ Proj.basicOpen _ (a i)) ≤
    e ⁻¹ᵁ Proj.basicOpen _ (a i*a j)
  rw [Proj.basicOpen_mul,Scheme.Hom.preimage_inf,inf_comm]

def overlapSectionMap (i j : J) : Overlap (a i) (a j) →+* Γ(Y,W e a ha i j) :=
  (Proj.awayToSection _ (a i*a j) ≫
    e.appLE (Proj.basicOpen _ (a i*a j)) (W e a ha i j) (W_le e a ha i j)).hom

set_option backward.isDefEq.respectTransparency false in
theorem section_left (i j : J) (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    overlapSectionMap e a ha i j (leftMap (a i) (a j) (ha j) (frac (a i) (ha i) n f hf)) =
      fromRight (chart e a ha j) (chart e a ha i) (localSection e a ha i n f hf) := by
  have h : W e a ha i j ≤ e ⁻¹ᵁ Proj.basicOpen _ (a i) := by
    rw [W,overlap_eq]; exact inf_le_right
  have H : (CommRingCat.ofHom (leftMap (a i) (a j) (ha j)) ≫
      Proj.awayToSection _ (a i*a j) ≫
      e.appLE (Proj.basicOpen _ (a i*a j)) (W e a ha i j) (W_le e a ha i j)) =
      Proj.awayToSection _ (a i) ≫ e.app (Proj.basicOpen _ (a i)) ≫
        Y.presheaf.map (homOfLE h).op := by
    rw [← Category.assoc]
    unfold leftMap
    rw [Proj.awayMap_awayToSection, Category.assoc, e.map_appLE,
      e.app_eq_appLE, e.appLE_map]
  exact congrArg (fun φ => φ (frac (a i) (ha i) n f hf)) H

set_option backward.isDefEq.respectTransparency false in
theorem section_right (i j : J) (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    overlapSectionMap e a ha i j (rightMap (a i) (a j) (ha i) (frac (a j) (ha j) n f hf)) =
      fromLeft (chart e a ha j) (chart e a ha i) (localSection e a ha j n f hf) := by
  have h : W e a ha i j ≤ e ⁻¹ᵁ Proj.basicOpen _ (a j) := by
    rw [W,overlap_eq]; exact inf_le_left
  have H : (CommRingCat.ofHom (rightMap (a i) (a j) (ha i)) ≫
      Proj.awayToSection _ (a i*a j) ≫
      e.appLE (Proj.basicOpen _ (a i*a j)) (W e a ha i j) (W_le e a ha i j)) =
      Proj.awayToSection _ (a j) ≫ e.app (Proj.basicOpen _ (a j)) ≫
        Y.presheaf.map (homOfLE h).op := by
    rw [← Category.assoc]
    unfold rightMap
    rw [Proj.awayMap_awayToSection, Category.assoc, e.map_appLE,
      e.app_eq_appLE, e.appLE_map]
  exact congrArg (fun φ => φ (frac (a j) (ha j) n f hf)) H

theorem actual_transition (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) :
    ∀ i j, ∃ u v : Γ(Y,W e a ha i j), u*v=1 ∧
      fromRight (chart e a ha j) (chart e a ha i) (localSection e a ha i n f hf) =
      u*fromLeft (chart e a ha j) (chart e a ha i) (localSection e a ha j n f hf) := by
  intro i j
  obtain ⟨u,v,hu,he⟩ := pullback_section_transition (a i) (a j) (ha i) (ha j)
    n f hf (overlapSectionMap e a ha i j)
  exact ⟨u,v,hu,by simpa only [section_left,section_right] using he⟩

variable [Y.IsSeparated]
def nativeJacobianSheaf (g : Y ⟶ Spec (CommRingCat.of K))
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) : Y.IdealSheafData :=
  smoothJacobianSheaf g (chart e a ha) (fun i => localSection e a ha i n f hf)

theorem nativeJacobianSheaf_ideal (g : Y ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) (i : J) :
    (nativeJacobianSheaf e a ha g n f hf).ideal (chart e a ha i) =
      chartJac (baseScalar g) (chart e a ha i) (localSection e a ha i n f hf) :=
  smoothJacobianSheaf_ideal g (chart e a ha) _ (actual_transition e a ha n f hf) i

theorem nativeJacobianSheaf_support (g : Y ⟶ Spec (CommRingCat.of K)) [Smooth g]
    (n : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) (i : J) (x : Y)
    (hx : x ∈ (chart e a ha i).1) :
    x ∈ (nativeJacobianSheaf e a ha g n f hf).support ↔
      x ∈ Y.zeroLocus (U := (chart e a ha i).1)
        (chartJac (baseScalar g) (chart e a ha i) (localSection e a ha i n f hf)) :=
  smoothJacobianSheaf_support g (chart e a ha) _ (actual_transition e a ha n f hf) i x hx

end
end GSTNativeLinearAxisJacobianSheaf
