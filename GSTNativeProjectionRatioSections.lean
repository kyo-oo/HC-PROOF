import GSTNativeProjectionChartPullback
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open GSTNativeProjectionGlue GSTNativeScaledHomogeneousMap GSTNativeProjectionChartPullback
noncomputable section
namespace GSTNativeProjectionRatioSections
universe u
variable {A B : Type u} {σ τ : Type*} [CommRing A] [CommRing B]
 [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
variable (N:ℕ) (ψ:A→+*B) (hdeg:∀ {d:ℕ} {a:A},a∈𝒜 d → ψ a∈ℬ (N*d))
variable {J : Type*} (a : J → A) (d : J → ℕ)
    (ha : ∀ i, a i ∈ 𝒜 (d i)) (hd : ∀ i,0<d i)
variable {X : Scheme.{u}} (e:X⟶Proj ℬ)
variable (hRange:Set.range e⊆Set.range (O (ℬ:=ℬ) ψ a).ι)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem actual_section_ring (i : J) (hN : 0<N) :
    let W := e ⁻¹ᵁ V (ℬ:=ℬ) ψ (a i)
    let U := Proj.basicOpen 𝒜 (a i)
    let f := projectionOnX N ψ hdeg a d ha hd e hRange
    ∀ h : W ≤ f ⁻¹ᵁ U,
      Proj.awayToSection 𝒜 (a i) ≫ f.appLE U W h =
        CommRingCat.ofHom (scaledAway N ψ hdeg (a i)) ≫ Proj.awayToSection ℬ (ψ (a i)) ≫ e.app (V (ℬ:=ℬ) ψ (a i)) := by
  dsimp only
  intro h
  have he := actual_chart_toSpec N ψ hdeg a d ha hd e hRange i hN h
  have hh := congrArg (fun f => f.appTop) he
  simp only [Scheme.Hom.comp_appTop, Scheme.Hom.resLE_app_top, Proj.basicOpenToSpec_app_top,
    Category.assoc, Iso.inv_hom_id_assoc, Scheme.ΓSpecIso_naturality_assoc] at hh
  rw [← Category.assoc] at hh
  apply (cancel_mono (e ⁻¹ᵁ V (ℬ:=ℬ) ψ (a i)).topIso.inv).mp
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 (a i)))).hom).mp
  simpa only [Category.assoc, Scheme.Hom.app_eq_appLE] using hh

#print axioms actual_section_ring
end GSTNativeProjectionRatioSections
