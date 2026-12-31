import GSTNativeGlobalPerturbBank
noncomputable section
namespace GSTNativeNormalizedGenerator
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K]
set_option backward.isDefEq.respectTransparency false in
theorem proj_germ_unit_iff
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (z : Proj (grade (σ:=σ) (K:=K))) (hz : z ∈ Proj.basicOpen _ a)
    (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d) :
    IsUnit ((Proj (grade (σ:=σ) (K:=K))).presheaf.germ
      (Proj.basicOpen _ a) z hz
      ((Proj.basicOpenIsoAway _ a ha zero_lt_one).hom (frac a ha d g hg))) ↔
      g ∉ z.asHomogeneousIdeal := by
  have h := ProjectiveSpectrum.Proj.awayToSection_germ (grade (σ:=σ) (K:=K)) a z hz
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) (frac a ha d g hg)
  change ((Proj (grade (σ:=σ) (K:=K))).presheaf.germ
      (Proj.basicOpen _ a) z hz
      ((Proj.basicOpenIsoAway _ a ha zero_lt_one).hom (frac a ha d g hg))) =
      (Proj.stalkIso' _ z).toCommRingCatIso.inv
        (HomogeneousLocalization.mapId _ (Submonoid.powers_le.mpr hz) (frac a ha d g hg)) at he
  rw [he]
  change IsUnit ((Proj.stalkIso' _ z).symm
    (HomogeneousLocalization.mapId _ (Submonoid.powers_le.mpr hz) (frac a ha d g hg))) ↔ _
  rw [isUnit_map_iff]
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val]
  unfold frac HomogeneousLocalization.Away.mk HomogeneousLocalization.mapId
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.AtPrime.isUnit_mk'_iff _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem actual_germ_unit_iff
    (X : Scheme.{u}) (m : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (x : X) (hx : x ∈ embeddedU X m a)
    (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d) :
    IsUnit ((X.presheaf.germ _ x hx) (actualFrac X m a ha d g hg)) ↔
      g ∉ (m x).asHomogeneousIdeal := by
  have h := m.germ_stalkMap_apply (Proj.basicOpen _ a) x hx
      ((Proj.basicOpenIsoAway _ a ha zero_lt_one).hom (frac a ha d g hg))
  change _ = (X.presheaf.germ _ x hx) (actualFrac X m a ha d g hg) at h
  rw [← h,isUnit_map_iff]
  exact proj_germ_unit_iff a ha (m x) hx d g hg


/-- Genuine homogeneous support membership is exactly the chart prime receipt. -/
theorem actual_frac_mem_prime_iff
    (X : Scheme.{u}) (m : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X m a))
    (x : X) (hx : x ∈ embeddedU X m a)
    (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d) :
    actualFrac X m a ha d g hg ∈ (hU.primeIdealOf ⟨x,hx⟩).asIdeal ↔
      g ∈ (m x).asHomogeneousIdeal := by
  rw [hU.primeIdealOf_eq_map_closedPoint]
  change ¬ IsUnit ((X.presheaf.germ _ x hx) (actualFrac X m a ha d g hg)) ↔ _
  exact not_congr (actual_germ_unit_iff X m a ha x hx d g hg) |>.trans not_not

/-- Evaluate the genuine chart section in the local ring of a selected bank
prime. No local generator membership is assumed: it follows from actual
projective support. -/
theorem actual_frac_local_mem_maximal
    (X : Scheme.{u}) (m : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X m a))
    (x : X) (hx : x ∈ embeddedU X m a)
    (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d)
    (hmem : g ∈ (m x).asHomogeneousIdeal) :
    let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
    algebraMap (embeddedA X m a) (Localization.AtPrime P)
      (actualFrac X m a ha d g hg) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  dsimp only
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (hU.primeIdealOf ⟨x,hx⟩).asIdeal (Localization.AtPrime (hU.primeIdealOf ⟨x,hx⟩).asIdeal)]
  exact Ideal.mem_map_of_mem _ ((actual_frac_mem_prime_iff X m a ha hU x hx d g hg).2 hmem)


/-- Actual rational point evaluation of a genuine chart section. -/
def rationalEval {X : Scheme.{u}} (p : Spec (.of K) ⟶ X) (U : X.Opens)
    (h : p (IsLocalRing.closedPoint K) ∈ U) : Γ(X,U) →+* K :=
  ((p.appLE U ⊤ (by
    intro x hx
    have he : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    change p x ∈ U
    rwa [he])) ≫ (Scheme.ΓSpecIso (.of K)).hom).hom

/-- At an actual K-point, nonvanishing of the homogeneous numerator is
equivalent to nonvanishing of the affine normalized evaluation. -/
theorem rational_actual_frac_nonzero
    (X : Scheme.{u}) (m : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (p : Spec (.of K) ⟶ X) (hx : p (IsLocalRing.closedPoint K) ∈ embeddedU X m a)
    (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d)
    (hnz : g ∉ (m (p (IsLocalRing.closedPoint K))).asHomogeneousIdeal) :
    rationalEval p (embeddedU X m a) hx (actualFrac X m a ha d g hg) ≠ 0 := by
  let U := embeddedU X m a
  let s := actualFrac X m a ha d g hg
  have hU : (⊤ : (Spec (.of K)).Opens) ≤ p ⁻¹ᵁ U := by
    intro x _
    have he : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    change p x ∈ U
    rwa [he]
  intro hzero
  have hzero' : p.appLE U ⊤ hU s = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1
    change (Scheme.ΓSpecIso (.of K)).hom (p.appLE U ⊤ hU s) = 0 at hzero
    rw [map_zero]
    exact hzero
  have hunit := (actual_germ_unit_iff X m a ha (p (IsLocalRing.closedPoint K)) hx d g hg).2 hnz
  have hpoint := (X.mem_basicOpen s (p (IsLocalRing.closedPoint K)) hx).2 hunit
  have hpoint' : IsLocalRing.closedPoint K ∈ (Spec (.of K)).basicOpen (p.appLE U ⊤ hU s) := by
    rw [Scheme.basicOpen_appLE,top_inf_eq]
    exact hpoint
  rw [hzero',Scheme.basicOpen_zero] at hpoint'
  exact hpoint'

end GSTNativeNormalizedGenerator


#print axioms GSTNativeNormalizedGenerator.proj_germ_unit_iff
#print axioms GSTNativeNormalizedGenerator.actual_frac_mem_prime_iff
#print axioms GSTNativeNormalizedGenerator.actual_frac_local_mem_maximal


#print axioms GSTNativeNormalizedGenerator.rational_actual_frac_nonzero
