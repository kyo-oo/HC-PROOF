import GSTNativeProperFamily
import GSTNativeFiniteContactJets

/-! A same-original-variety proper homogeneous cut with arbitrary
prescribed first-order rational-point covectors. We choose the rows
first, preserve each of their affine values and derivatives exactly,
and remove every lower-grade generic component by the native
successive proper-cut operation. No independence of global classes
or nonzero Hodge detector is asserted. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
namespace GSTNativeActualJetPreservingCut
open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeHomogeneousCutGeneration GSTNativeNormalizedGenerator
open GSTNativeProperCutStep GSTNativeActualMixedBranchBank GSTNativeProperFamily
open GSTNativeFiniteContactJets GSTNativeActualPointScalar GSTNativeActualPencilScreen
open GSTNativeSchemeLocalUnitPulse
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Finite σ] [Field K] [Infinite K]
variable {X : Scheme.{u}}
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

/-- The actual chart ring map sends the whole homogeneous prime bank
into the genuine chart prime, including its inhomogeneous elements. -/
theorem homogeneous_ideal_maps_to_chart_prime
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X e a))
    (x : X) (hx : x ∈ embeddedU X e a)
    (J : HomogeneousIdeal (grade (σ:=σ) (K:=K)))
    (hJ : J.toIdeal ≤ (e x).asHomogeneousIdeal.toIdeal) :
    let ρ := (actualChartMap X e a ha).comp (chartEval a ha)
    J.toIdeal.map ρ ≤ (hU.primeIdealOf ⟨x,hx⟩).asIdeal := by
  let ρ := (actualChartMap X e a ha).comp (chartEval a ha)
  change J.toIdeal.map ρ ≤ (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  obtain ⟨s,hs,hhom⟩ :=
    GSTNativeProjectiveBankGenerators.finite_homogeneous_generators J.toIdeal J.isHomogeneous
  rw [← hs,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨d,hd⟩ := hhom g hg
  have hm : g ∈ (e x).asHomogeneousIdeal :=
    hJ (hs ▸ Ideal.subset_span hg)
  change ρ g ∈ (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have he : ρ g = actualFrac X e a ha d g hd := by
    simp only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha d g hd]
  rw [he]
  exact (actual_frac_mem_prime_iff X e a ha hU x hx d g hd).mpr hm

/-- Homogeneous square-ideal congruence descends to actual affine
square-ideal congruence, without localization or multiplying a row
by a unit. Thus it preserves first jets in the original affine ring. -/
theorem homogeneous_perturb_preserves_affine_jet
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X e a))
    (x : X) (hx : x ∈ embeddedU X e a)
    (J : HomogeneousIdeal (grade (σ:=σ) (K:=K)))
    (hJ : J.toIdeal ≤ (e x).asHomogeneousIdeal.toIdeal)
    (N : ℕ) (F H : MvPolynomial σ K) (hF : F.IsHomogeneous N) (hH : H.IsHomogeneous N)
    (hpert : H-F ∈ J.toIdeal^2) :
    actualFrac X e a ha N H hH - actualFrac X e a ha N F hF ∈
      ((hU.primeIdealOf ⟨x,hx⟩).asIdeal)^2 := by
  let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  let ρ := (actualChartMap X e a ha).comp (chartEval a ha)
  have hm : J.toIdeal.map ρ ≤ P :=
    homogeneous_ideal_maps_to_chart_prime e a ha hU x hx J hJ
  have hmap : ρ (H-F) ∈ (J.toIdeal.map ρ)^2 := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hpert
  have hle : (J.toIdeal.map ρ)^2 ≤ P^2 := by
    rw [pow_two,pow_two]
    exact Ideal.mul_mono hm hm
  have hh : ρ (H-F) ∈ P^2 := hle hmap
  rw [map_sub] at hh
  have eH : ρ H = actualFrac X e a ha N H hH := by
    simp only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha N H hH]
  have eF : ρ F = actualFrac X e a ha N F hF := by
    simp only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha N F hF]
  rwa [eH,eF] at hh

/-- At every sufficiently large common degree the prescribed actual
affine rows are realized modulo the square of the true point prime,
while every generic component of their zero set has precisely grade p.
The hypothesis p ≤ coheight x is the honest local dimension restriction. -/
theorem proper_prescribed_affine_rows [IsNoetherian X]
    (f : X ⟶ Spec (.of K)) [Smooth f]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (x : embeddedU X e a) (n p : ℕ) (hn : Order.coheight (x:X) = n) (hp : p ≤ n)
    (v : Fin p → embeddedA X e a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ G : Fin p → MvPolynomial σ K, ∃ hG : ∀ i,(G i).IsHomogeneous N,
      (∀ i, actualFrac X e a ha N (G i) (hG i)-v i ∈
        ((((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e).primeIdealOf x).asIdeal)^2) ∧
      (∀ y ∈ globalCut e G, (p:ℕ∞) ≤ Order.coheight y) ∧
      (∀ y ∈ mixedBank (supportIdeal e G), Order.coheight y = p) := by
  let S : Finset X := {(x:X)}
  have hS : ∀ y∈S, Order.coheight y = n := by
    intro y hy
    have hyx : y = (x:X) := Finset.mem_singleton.mp hy
    rwa [hyx]
  obtain ⟨N₁,hN₁⟩ := actual_homogeneous_family e a ha v
  obtain ⟨N₂,hN₂⟩ := proper_family e f S n hS
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  obtain ⟨F,hF,hv⟩ := hN₁ N ((le_max_left _ _).trans hN)
  obtain ⟨G,hG,hpert,hlow⟩ := hN₂ N ((le_max_right _ _).trans hN) p hp F hF
  refine ⟨G,hG,?_,hlow,cut_generic_grade e f N p G hG hlow⟩
  intro i
  let t := (fun y : X => e y) '' (S : Set X)
  let J := ProjectiveSpectrum.vanishingIdeal t
  have hIn : J.toIdeal ≤ (e (x:X)).asHomogeneousIdeal.toIdeal := by
    intro z hz
    exact (ProjectiveSpectrum.mem_vanishingIdeal t z).mp hz _
      ⟨(x:X), Finset.mem_singleton.mpr rfl, rfl⟩
  have hh := homogeneous_perturb_preserves_affine_jet e a ha
    ((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e)
    (x:X) x.2 J hIn N (F i) (G i) (hF i) (hG i) (hpert i)
  rw [hv i] at hh
  exact hh

/-- In particular the prescribed vanishing point stays on the
same-original-X pure codimension-p carrier. -/
theorem pure_cut_contains_prescribed_point [IsNoetherian X]
    (f : X ⟶ Spec (.of K)) [Smooth f]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (x : embeddedU X e a) (n p : ℕ) (hn : Order.coheight (x:X) = n) (hp : p ≤ n)
    (v : Fin p → embeddedA X e a)
    (hv : ∀ i, v i ∈ (((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e).primeIdealOf x).asIdeal) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ G : Fin p → MvPolynomial σ K, ∃ hG : ∀ i,(G i).IsHomogeneous N,
      (∀ i, actualFrac X e a ha N (G i) (hG i)-v i ∈
        ((((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e).primeIdealOf x).asIdeal)^2) ∧
      ((x:X) ∈ globalCut e G) ∧
      (∀ y ∈ mixedBank (supportIdeal e G), Order.coheight y = p) := by
  obtain ⟨N₀,hN₀⟩ := proper_prescribed_affine_rows e f a ha x n p hn hp v
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨G,hG,hjet,_,hgrade⟩ := hN₀ N hN
  refine ⟨G,hG,hjet,?_,hgrade⟩
  apply (cut_member e G (x:X)).mpr
  intro i
  apply (actual_frac_mem_prime_iff X e a ha
    ((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e)
    (x:X) x.2 N (G i) (hG i)).mp
  let P := (((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e).primeIdealOf x).asIdeal
  have hm : actualFrac X e a ha N (G i) (hG i)-v i ∈ P :=
    (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) (hjet i)
  have hs := P.add_mem hm (hv i)
  rwa [sub_add_cancel] at hs

section Rational
variable {σ₀ K₀ : Type} [Finite σ₀] [Field K₀] [Infinite K₀]
variable {Y : Scheme.{0}} [IsNoetherian Y]
variable (m : Y ⟶ Proj (grade (σ:=σ₀) (K:=K₀))) [IsClosedImmersion m]

/-- Every finite independent tangent normal prescription at a genuine
rational point can be fed into the proper-cut mechanism. Independence
is not needed for existence: all covectors (including dependent ones)
are exactly interpolated. Over the complex numbers an independent
normal prescription yields a smooth local transverse contact by the
analytic implicit-function argument, separate from this algebraic law. -/
theorem actual_pure_cut_with_tangent_covectors
    (f : Y ⟶ Spec (.of K₀)) [Smooth f]
    (pt : Spec (.of K₀) ⟶ Y) (hpt : pt ≫ f = 𝟙 _)
    (n p : ℕ) (hn : Order.coheight (pt (IsLocalRing.closedPoint K₀)) = n)
    (hp : p ≤ n)
    (a : MvPolynomial σ₀ K₀) (ha : a.IsHomogeneous 1)
    (hx : pt (IsLocalRing.closedPoint K₀) ∈ embeddedU Y m a) :
    letI : Algebra K₀ (embeddedA Y m a) := (nativeAffineScalar f _).toAlgebra
    let ev := pointAlgHom f pt hpt (contactChart m a ha) hx
    ∀ φ : Fin p → PointTangent ev →ₗ[K₀] K₀,
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ G : Fin p → MvPolynomial σ₀ K₀, ∃ hG : ∀ i,(G i).IsHomogeneous N,
        (∀ i, ev (actualFrac Y m a ha N (G i) (hG i)) = 0 ∧
          ∀ D : PointTangent ev, D (actualFrac Y m a ha N (G i) (hG i)) = φ i D) ∧
        (pt (IsLocalRing.closedPoint K₀) ∈ globalCut m G) ∧
        (∀ y ∈ mixedBank (supportIdeal m G), Order.coheight y = p) := by
  classical
  dsimp only
  let A := embeddedA Y m a
  letI : Algebra K₀ A := (nativeAffineScalar f _).toAlgebra
  let U := contactChart m a ha
  let ev := pointAlgHom f pt hpt U hx
  let x : embeddedU Y m a := ⟨pt (IsLocalRing.closedPoint K₀),hx⟩
  let P := (U.2.primeIdealOf x).asIdeal
  have hU : IsAffineOpen (embeddedU Y m a) := U.2
  obtain ⟨hsm,_⟩ := nativeAffineScalar_properties f _ hU
  letI : Algebra.Smooth K₀ A := RingHom.smooth_algebraMap.mp hsm
  letI : Algebra.FiniteType K₀ A := inferInstance
  have hker : RingHom.ker ev.toRingHom = P := by
    change RingHom.ker (actualPointEval pt U hx) = (U.2.primeIdealOf x).asIdeal
    exact point_kernel_chart_prime m (fun _ : Unit => pt) a ha () hx
  intro φ
  choose v hv using fun i => point_value_tangent ev 0 (φ i)
  have hvP : ∀ i, v i ∈ P := by
    intro i
    rw [← hker]
    exact (hv i).1
  obtain ⟨N₀,hN₀⟩ := pure_cut_contains_prescribed_point m f a ha x n p hn hp v hvP
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨G,hG,hjet,hxG,hgrade⟩ := hN₀ N hN
  refine ⟨G,hG,?_,hxG,hgrade⟩
  intro i
  let Δ := actualFrac Y m a ha N (G i) (hG i) - v i
  have hd : Δ ∈ (RingHom.ker ev.toRingHom)^2 := by
    rw [hker]
    exact hjet i
  have hzero : ev Δ = 0 := (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) hd
  refine ⟨?_,?_⟩
  · change ev (actualFrac Y m a ha N (G i) (hG i)) = 0
    change ev (actualFrac Y m a ha N (G i) (hG i) - v i) = 0 at hzero
    rw [map_sub,(hv i).1,sub_zero] at hzero
    exact hzero
  · intro D
    have hd0 := (square_jet_zero ev D hd).2
    change D (actualFrac Y m a ha N (G i) (hG i) - v i)=0 at hd0
    rw [map_sub] at hd0
    exact (sub_eq_zero.mp hd0).trans ((hv i).2 D)
/-- One globally pure p-cut simultaneously realizes arbitrary tangent
normal data at every point of a finite distinct actual rational bank,
even when the bank points have strictly higher codimension n>p.
Every row has the same prescribed first jet and not merely a unit-scaled
normal basis. The global support consists only of genuine grade-p
generic components. -/
theorem actual_pure_cut_with_bank_covectors
    {B : Type} [Fintype B]
    (f : Y ⟶ Spec (.of K₀)) [Smooth f]
    (pt : B → (Spec (.of K₀) ⟶ Y)) (hpt : ∀ b,pt b ≫ f = 𝟙 _)
    (hinj : Function.Injective fun b => pt b (IsLocalRing.closedPoint K₀))
    (n p : ℕ) (hn : ∀ b, Order.coheight (pt b (IsLocalRing.closedPoint K₀)) = n)
    (hp : p ≤ n) :
    ∃ a : MvPolynomial σ₀ K₀, ∃ ha : a.IsHomogeneous 1,
      ∃ hx : ∀ b,pt b (IsLocalRing.closedPoint K₀) ∈ embeddedU Y m a,
      letI : Algebra K₀ (embeddedA Y m a) := (nativeAffineScalar f _).toAlgebra
      let ev := fun b => pointAlgHom f (pt b) (hpt b) (contactChart m a ha) (hx b)
      ∀ φ : ∀ b, Fin p → PointTangent (ev b) →ₗ[K₀] K₀,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ G : Fin p → MvPolynomial σ₀ K₀, ∃ hG : ∀ i,(G i).IsHomogeneous N,
        (∀ b i, ev b (actualFrac Y m a ha N (G i) (hG i)) = 0 ∧
          ∀ D : PointTangent (ev b),
            D (actualFrac Y m a ha N (G i) (hG i)) = φ b i D) ∧
        (∀ b,pt b (IsLocalRing.closedPoint K₀) ∈ globalCut m G) ∧
        (∀ y ∈ mixedBank (supportIdeal m G), Order.coheight y = p) := by
  classical
  obtain ⟨a,ha,hx,hprep⟩ :=
    actual_finite_contact_jets (J:=Fin p) f m pt hpt hinj
  refine ⟨a,ha,hx,?_⟩
  dsimp only
  let A := embeddedA Y m a
  letI : Algebra K₀ A := (nativeAffineScalar f _).toAlgebra
  let U := contactChart m a ha
  let ev := fun b => pointAlgHom f (pt b) (hpt b) U (hx b)
  intro φ
  obtain ⟨N₁,hN₁⟩ := hprep (fun _ _ => 0) φ
  let S : Finset Y := Finset.univ.image fun b => pt b (IsLocalRing.closedPoint K₀)
  have hS : ∀ y∈S, Order.coheight y = n := by
    intro y hy
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact hn b
  obtain ⟨N₂,hN₂⟩ := proper_family m f S n hS
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  obtain ⟨F,hF,hdata⟩ := hN₁ N ((le_max_left _ _).trans hN)
  obtain ⟨G,hG,hpert,hlow⟩ := hN₂ N ((le_max_right _ _).trans hN) p hp F hF
  let t := (fun x : Y => m x) '' (S : Set Y)
  let J := ProjectiveSpectrum.vanishingIdeal t
  have hjet (b : B) (i : Fin p) :
      actualFrac Y m a ha N (G i) (hG i) -
      actualFrac Y m a ha N (F i) (hF i) ∈ (RingHom.ker (ev b).toRingHom)^2 := by
    have hIn : J.toIdeal ≤ (m (pt b (IsLocalRing.closedPoint K₀))).asHomogeneousIdeal.toIdeal := by
      intro z hz
      exact (ProjectiveSpectrum.mem_vanishingIdeal t z).mp hz _
        ⟨pt b (IsLocalRing.closedPoint K₀), Finset.mem_image.mpr ⟨b,Finset.mem_univ b,rfl⟩,rfl⟩
    have hker : RingHom.ker (ev b).toRingHom =
        (U.2.primeIdealOf ⟨pt b (IsLocalRing.closedPoint K₀),hx b⟩).asIdeal :=
      point_kernel_chart_prime m pt a ha b (hx b)
    rw [hker]
    exact homogeneous_perturb_preserves_affine_jet m a ha U.2
      (pt b (IsLocalRing.closedPoint K₀)) (hx b) J hIn N (F i) (G i) (hF i) (hG i) (hpert i)
  have hfinal (b : B) (i : Fin p) :
      ev b (actualFrac Y m a ha N (G i) (hG i)) = 0 ∧
        ∀ D : PointTangent (ev b),
          D (actualFrac Y m a ha N (G i) (hG i)) = φ b i D := by
    have hz : ev b (actualFrac Y m a ha N (G i) (hG i) -
          actualFrac Y m a ha N (F i) (hF i)) = 0 :=
      (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) (hjet b i)
    rw [map_sub,(hdata b i).1,sub_zero] at hz
    refine ⟨hz,?_⟩
    intro D
    have hd := (square_jet_zero (ev b) D (hjet b i)).2
    rw [map_sub] at hd
    exact (sub_eq_zero.mp hd).trans ((hdata b i).2 D)
  refine ⟨G,hG,hfinal,?_,cut_generic_grade m f N p G hG hlow⟩
  intro b
  apply (cut_member m G _).mpr
  intro i
  apply (actual_frac_mem_prime_iff Y m a ha U.2 _ (hx b) N (G i) (hG i)).mp
  rw [← point_kernel_chart_prime m pt a ha b (hx b)]
  exact (hfinal b i).1

end Rational

#print axioms actual_pure_cut_with_bank_covectors
#print axioms actual_pure_cut_with_tangent_covectors
#print axioms homogeneous_ideal_maps_to_chart_prime
#print axioms homogeneous_perturb_preserves_affine_jet
#print axioms proper_prescribed_affine_rows
#print axioms pure_cut_contains_prescribed_point
end GSTNativeActualJetPreservingCut
