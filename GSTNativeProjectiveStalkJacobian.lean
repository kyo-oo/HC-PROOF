import GSTNativeProjectiveOverlapJacobian
import Mathlib.AlgebraicGeometry.Stalk

/-! Actual scheme germs of normalized homogeneous sections. The overlap
transition is the genuine sheaf restriction identity of Proj, composed
with the stalk homomorphism of the original scheme morphism. -/
namespace GSTNativeProjectiveStalkJacobian
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open GSTNativeProjectiveJetPadding GSTNativeProjectiveOverlapJacobian
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {σ K : Type u} [CommRing K]
abbrev P := Proj (homogeneousSubmodule σ K)
abbrev U (a : σ) := Proj.basicOpen (homogeneousSubmodule σ K) (X a : MvPolynomial σ K)
abbrev Uab (a b : σ) :=
  Proj.basicOpen (homogeneousSubmodule σ K) (X a * X b : MvPolynomial σ K)

noncomputable def chartGerm {Y : Scheme.{u}} (e : Y ⟶ P (σ:=σ) (K:=K))
    (x : Y) (a : σ) (ha : e x ∈ U (K:=K) a) :
    Chart (K:=K) a →+* Y.presheaf.stalk x :=
  (Proj.awayToSection _ (X a : MvPolynomial σ K) ≫
    (P (σ:=σ) (K:=K)).presheaf.germ (U (K:=K) a) (e x) ha ≫ e.stalkMap x).hom

noncomputable def overlapGerm {Y : Scheme.{u}} (e : Y ⟶ P (σ:=σ) (K:=K))
    (x : Y) (a b : σ) (hab : e x ∈ Uab (K:=K) a b) :
    Overlap (K:=K) a b →+* Y.presheaf.stalk x :=
  (Proj.awayToSection _ (X a * X b : MvPolynomial σ K) ≫
    (P (σ:=σ) (K:=K)).presheaf.germ (Uab (K:=K) a b) (e x) hab ≫ e.stalkMap x).hom

theorem chartGerm_left {Y : Scheme.{u}} (e : Y ⟶ P (σ:=σ) (K:=K))
    (x : Y) (a b : σ) (ha : e x ∈ U (K:=K) a)
    (hab : e x ∈ Uab (K:=K) a b) :
    (overlapGerm e x a b hab).comp (leftMap (K:=K) a b) = chartGerm e x a ha := by
  change CommRingCat.Hom.hom (CommRingCat.ofHom (leftMap (K:=K) a b) ≫ _) = _
  unfold chartGerm leftMap
  rw [← Category.assoc,Proj.awayMap_awayToSection,Category.assoc,
    (P (σ:=σ) (K:=K)).presheaf.germ_res_assoc]

theorem chartGerm_right {Y : Scheme.{u}} (e : Y ⟶ P (σ:=σ) (K:=K))
    (x : Y) (a b : σ) (hb : e x ∈ U (K:=K) b)
    (hab : e x ∈ Uab (K:=K) a b) :
    (overlapGerm e x a b hab).comp (rightMap (K:=K) a b) = chartGerm e x b hb := by
  change CommRingCat.Hom.hom (CommRingCat.ofHom (rightMap (K:=K) a b) ≫ _) = _
  unfold chartGerm rightMap
  rw [← Category.assoc,Proj.awayMap_awayToSection,Category.assoc,
    (P (σ:=σ) (K:=K)).presheaf.germ_res_assoc]

theorem actual_stalk_jacobian {Y : Scheme.{u}} (e : Y ⟶ P (σ:=σ) (K:=K))
    (x : Y) [Algebra K (Y.presheaf.stalk x)] (a b : σ) (n : ℕ)
    (f : MvPolynomial σ K) (hf : f.IsHomogeneous n) 
    (ha : e x ∈ U (K:=K) a) (hb : e x ∈ U (K:=K) b)
    (hab : e x ∈ Uab (K:=K) a b) :
    intrinsicJacobian (K:=K) (chartGerm e x a ha (frac a n f hf)) =
      intrinsicJacobian (K:=K) (chartGerm e x b hb (frac b n f hf)) := by
  rw [← chartGerm_left e x a b ha hab, ← chartGerm_right e x a b hb hab]
  exact pullback_section_jacobian a b n f hf (overlapGerm e x a b hab)
end
end GSTNativeProjectiveStalkJacobian
#print axioms GSTNativeProjectiveStalkJacobian.actual_stalk_jacobian
