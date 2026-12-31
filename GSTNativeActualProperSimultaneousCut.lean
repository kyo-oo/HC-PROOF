import GSTNativeActualSimultaneousSharpCut
import GSTNativeActualProperJetPreservation
import GSTNativeProperFamily

/-! One globally proper p-equation cut on original X containing every
specified actual grade-p bank branch at generic length one. All other
irreducible components also have exactly grade p. -/
noncomputable section
namespace GSTNativeActualProperSimultaneousCut
open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank
open GSTNativeEmbeddedLinearAxisPencil GSTNativeHomogeneousCutGeneration
open GSTNativeActualSimultaneousSharpCut GSTNativeSimultaneousSharpBank
open GSTNativeLocalCutGeneration GSTNativeActualProperJetPreservation GSTNativeSchemeLocalUnitPulse
open GSTNativeProperFamily GSTNativeProperCutStep GSTNativeActualMixedBranchBank
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Field K] [CharZero K] [Infinite K] [Finite σ]
variable {X : Scheme.{u}} [IsNoetherian X]
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

theorem proper_simultaneous_bank {B : Type*} [Fintype B] [DecidableEq B]
    (f : X ⟶ Spec (.of K)) [Smooth f] (p : ℕ) (hp : 0 < p)
    (x : B → X) (hx : Function.Injective x)
    (hgrade : ∀ b, Order.coheight (x b) = p) :
    ∃ a : MvPolynomial σ K, ∃ ha : a.IsHomogeneous 1,
      ∃ hmem : ∀ b, x b ∈ embeddedU X e a,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ G : Fin p → MvPolynomial σ K, ∃ hG : ∀ i,(G i).IsHomogeneous N,
        let hU := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
        let P : B → Ideal (embeddedA X e a) := fun b => chartPrime hU ⟨x b,hmem b⟩
        let J := cutIdeal e a ha N G hG
        (∀ b, (∃ hxs : x b ∈ globalCut e G,
          (⟨x b,hxs⟩ : globalCut e G) ∈ genericPoints (globalCut e G)) ∧
          P b ∈ J.minimalPrimes ∧
          J.map (algebraMap _ (Localization.AtPrime (P b))) = maximalIdeal (Localization.AtPrime (P b)) ∧
          Module.length (Localization.AtPrime (P b))
           ((Localization.AtPrime (P b)) ⧸ J.map (algebraMap _ (Localization.AtPrime (P b)))) = 1) ∧
        (∀ y ∈ mixedBank (supportIdeal e G), Order.coheight y = p) ∧
        (∀ y ∈ globalCut e G, (p : ℕ∞) ≤ Order.coheight y) := by
  classical
  obtain ⟨a,ha,hmem,N₁,hN₁⟩ := actual_simultaneous_sharp_cut e f p hp x hx hgrade
  let S : Finset X := Finset.univ.image x
  have hS (y : X) (hy : y∈S) : Order.coheight y = p := by
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact hgrade b
  obtain ⟨N₂,hN₂⟩ := proper_family e f S p hS
  refine ⟨a,ha,hmem,max N₁ N₂,?_⟩
  intro N hN
  obtain ⟨F,hF,hbank⟩ := hN₁ N (le_max_left _ _ |>.trans hN)
  obtain ⟨G,hG,hpert,hlow⟩ := hN₂ N (le_max_right _ _ |>.trans hN) p le_rfl F hF
  refine ⟨G,hG,?_,cut_generic_grade e f N p G hG hlow,hlow⟩
  dsimp only
  intro b
  let U := embeddedU X e a
  let hU : IsAffineOpen U := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let P := chartPrime hU ⟨x b,hmem b⟩
  letI : IsNoetherianRing Γ(X,U) := (nativeAffineScalar_properties f U hU).2
  letI : IsNoetherianRing (Localization.AtPrime P) := inferInstance
  let L := algebraMap (embeddedA X e a) (Localization.AtPrime P)
  let A := (fun y : X => e y) '' (S : Set X)
  let I := ProjectiveSpectrum.vanishingIdeal A
  have hIn : I.toIdeal ≤ (e (x b)).asHomogeneousIdeal.toIdeal := by
    intro g hg
    exact (ProjectiveSpectrum.mem_vanishingIdeal A g).mp hg _ ⟨x b,Finset.mem_image.mpr ⟨b,Finset.mem_univ b,rfl⟩,rfl⟩
  have hfspan : Ideal.span (Set.range fun i => L (actualFrac X e a ha N (F i) (hF i))) =
      maximalIdeal (Localization.AtPrime P) := by
    have hh := (hbank b).2.1
    change (cutIdeal e a ha N F hF).map L = maximalIdeal (Localization.AtPrime P) at hh
    rw [cutIdeal,Ideal.map_span,← Set.range_comp] at hh
    exact hh
  have hjet : ∀ i, L (actualFrac X e a ha N (G i) (hG i)) -
      (1:Localization.AtPrime P) * L (actualFrac X e a ha N (F i) (hF i)) ∈
        (maximalIdeal (Localization.AtPrime P))^2 := by
    intro i
    rw [one_mul]
    exact homogeneous_perturb_preserves_normal e a ha hU (x b) (hmem b)
      I hIn N (F i) (G i) (hF i) (hG i) (hpert i)
  let J := cutIdeal e a ha N G hG
  have hmap : J.map L = maximalIdeal (Localization.AtPrime P) := by
    unfold J cutIdeal
    rw [Ideal.map_span,← Set.range_comp]
    exact stable_normal_cut _ _ (fun _ => 1) hfspan (fun _ => isUnit_one) hjet
  have hJP : J ≤ P := by
    intro w hw
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P w).mp
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hw
  have hmin := minimal_of_unit_local_cut P J hJP hmap
  exact ⟨chart_minimal_global_generic e a ha N G hG ⟨x b,hmem b⟩ hmin,
    hmin,hmap,localized_cut_length P J hmap⟩

#print axioms proper_simultaneous_bank
end GSTNativeActualProperSimultaneousCut
