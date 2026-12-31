import GSTNativeHomogeneousActualPencil

/-! Canonical scalar compatibility on genuine degree-one projective charts.
The over-base equation identifies the scalar action, independently of the
choice of linear axis. -/
noncomputable section
namespace GSTNativeProjectiveScalar
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeSchemeLocalUnitPulse
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K]

noncomputable def projectiveBase :
    Proj (grade (σ:=σ) (K:=K)) ⟶ Spec (.of K) :=
  Proj.toSpecZero (grade (σ:=σ) (K:=K)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (grade (σ:=σ) (K:=K) 0)))

theorem degreeZeroC_eq :
    (degreeZeroC (σ:=σ) (K:=K)) = algebraMap K (grade (σ:=σ) (K:=K) 0) := by
  ext k
  rfl

theorem away_to_base (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    Proj.awayι (grade (σ:=σ) (K:=K)) a ha zero_lt_one ≫ projectiveBase =
      Spec.map (CommRingCat.ofHom (chartScalar a)) := by
  rw [projectiveBase, ← Category.assoc, Proj.awayι_toSpecZero _ a (show a ∈ grade 1 from ha) zero_lt_one, ← Spec.map_comp]
  rfl

theorem chart_to_base (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    (Proj.basicOpen (grade (σ:=σ) (K:=K)) a).ι ≫ projectiveBase =
      Proj.basicOpenToSpec (grade (σ:=σ) (K:=K)) a ≫
        Spec.map (CommRingCat.ofHom (chartScalar a)) := by
  apply (cancel_epi (Proj.basicOpenIsoSpec _ a ha zero_lt_one).inv).mp
  rw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι _ a (show a ∈ grade 1 from ha) zero_lt_one]
  rw [away_to_base, ← Category.assoc, ← Proj.basicOpenIsoSpec_hom _ a (show a ∈ grade 1 from ha) zero_lt_one, Iso.inv_hom_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem chart_scalar_pullback (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    (Scheme.ΓSpecIso (.of K)).inv ≫ (projectiveBase (σ:=σ) (K:=K)).appLE ⊤
       (Proj.basicOpen (grade (σ:=σ) (K:=K)) a) (by simp) =
    CommRingCat.ofHom (chartScalar a) ≫ Proj.awayToSection _ a := by
  let U := Proj.basicOpen (grade (σ:=σ) (K:=K)) a
  have hι : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have h := congrArg Scheme.Hom.appTop (chart_to_base a ha)
  have hL : (U.ι ≫ (projectiveBase (σ:=σ) (K:=K))).appTop =
      (projectiveBase (σ:=σ) (K:=K)).appLE ⊤ U (by simp) ≫ U.topIso.inv := by
    rw [← hι]
    exact ((Scheme.Hom.appLE_comp_appLE U.ι projectiveBase ⊤ U ⊤ (by simp) (by simp)).trans
      (by simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE])).symm
  change (U.ι ≫ _).appTop = _ at h
  rw [hL, Scheme.Hom.comp_appTop] at h
  change _ = _ ≫ (Proj.basicOpenToSpec _ a).app ⊤ at h
  rw [Proj.basicOpenToSpec_app_top] at h
  apply (cancel_mono U.topIso.inv).mp
  rw [Category.assoc, h, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  simp

theorem actual_scalar_compatibility (X : Scheme.{u})
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (f : X ⟶ Spec (.of K)) (hover : e ≫ projectiveBase = f)
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    (actualChartMap X e a ha).comp (chartScalar a) =
      nativeAffineScalar f (embeddedU X e a) := by
  rw [← hover, nativeAffineScalar]
  rw [← Scheme.Hom.appLE_comp_appLE e projectiveBase ⊤ (Proj.basicOpen _ a) _ (by simp) le_rfl]
  simp only [Scheme.Hom.appLE_eq_app, CommRingCat.hom_comp]
  change _ = (e.app (Proj.basicOpen _ a)).hom.comp
      (((projectiveBase (σ:=σ) (K:=K)).appLE ⊤ (Proj.basicOpen _ a) (by simp)).hom.comp
       (Scheme.ΓSpecIso (.of K)).inv.hom)
  rw [← CommRingCat.hom_comp, chart_scalar_pullback a ha]
  rfl
end GSTNativeProjectiveScalar
