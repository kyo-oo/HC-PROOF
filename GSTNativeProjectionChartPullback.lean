import GSTNativeProjectionGlue

/-! Exact restriction of the *actual* graded-scale morphism to every
original-X denominator chart. This is scheme-map equality, preserving
ratios as fractions of first power (not only basic-open supports). -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
open GSTNativeScaledHomogeneousMap GSTNativeProjectionGlue
noncomputable section
namespace GSTNativeProjectionChartPullback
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
set_option maxHeartbeats 1500000 in
theorem actual_chart_restriction (i:J) :
    (e ⁻¹ᵁ V (ℬ:=ℬ) ψ (a i)).ι ≫ projectionOnX N ψ hdeg a d ha hd e hRange =
    e.resLE (V (ℬ:=ℬ) ψ (a i)) (e ⁻¹ᵁ V ψ (a i)) le_rfl ≫
      localMap N ψ hdeg (a i) (ha i) (hd i) := by
  let W := e ⁻¹ᵁ V (ℬ:=ℬ) ψ (a i)
  let Z := V (ℬ:=ℬ) ψ (a i)
  let m := e.resLE Z W le_rfl
  let L := IsOpenImmersion.lift (O (ℬ:=ℬ) ψ a).ι e hRange
  have hle : Z ≤ O (ℬ:=ℬ) ψ a := le_iSup (fun j => V (ℬ:=ℬ) ψ (a j)) i
  have he : W.ι ≫ L = m ≫ (Proj ℬ).homOfLE hle := by
    rw [← cancel_mono (O (ℬ:=ℬ) ψ a).ι]
    simp only [Category.assoc,L,IsOpenImmersion.lift_fac,Scheme.homOfLE_ι,m,Scheme.Hom.resLE_comp_ι]
  have hloc : (Proj ℬ).homOfLE hle ≫ ambientProjection N ψ hdeg a d ha hd =
      localMap N ψ hdeg (a i) (ha i) (hd i) := by
    change (Scheme.Opens.iSupOpenCover (fun j => V (ℬ:=ℬ) ψ (a j))).f i ≫ ambientProjection N ψ hdeg a d ha hd = _
    rw [ambientProjection, Scheme.Cover.ι_glueMorphisms]
  change W.ι ≫ (L ≫ ambientProjection N ψ hdeg a d ha hd) = m ≫ _
  rw [← Category.assoc,he,Category.assoc,hloc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem actual_chart_toSpec (i:J) (hN:0<N) :
    let W := e ⁻¹ᵁ V (ℬ:=ℬ) ψ (a i)
    let U := Proj.basicOpen 𝒜 (a i)
    let f := projectionOnX N ψ hdeg a d ha hd e hRange
    ∀ h : W ≤ f ⁻¹ᵁ U,
    f.resLE U W h ≫ Proj.basicOpenToSpec 𝒜 (a i) =
      e.resLE (V (ℬ:=ℬ) ψ (a i)) W le_rfl ≫
        Proj.basicOpenToSpec ℬ (ψ (a i)) ≫ Spec.map (CommRingCat.ofHom (scaledAway N ψ hdeg (a i))) := by
  dsimp only
  intro h
  rw [← cancel_mono (Proj.awayι 𝒜 (a i) (ha i) (hd i))]
  simp only [Category.assoc]
  rw [chart_fac (ha i) (hd i),Scheme.Hom.resLE_comp_ι]
  rw [actual_chart_restriction N ψ hdeg a d ha hd e hRange i]
  rfl

#print axioms actual_chart_restriction
#print axioms actual_chart_toSpec
end GSTNativeProjectionChartPullback
