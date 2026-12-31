import GSTNativeHomogeneousCutGeneration
import GSTNativeSimultaneousSharpBank

/-! A single genuine p-equation cut simultaneously realizes any finite
bank of distinct actual original-X grade-p branches with generic length one
on each. The equations are chosen before any cohomological detector. -/
noncomputable section
namespace GSTNativeActualSimultaneousSharpCut
open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank
open GSTNativeEmbeddedLinearAxisPencil GSTNativeHomogeneousCutGeneration
open GSTNativeLocalCutGeneration GSTNativeSchemeLocalUnitPulse
open GSTNativeActualNormalDimension GSTNativeSimultaneousSharpBank
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K] [CharZero K] [Infinite K]
variable {X : Scheme.{u}}
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

theorem actual_simultaneous_sharp_cut {B : Type*} [Fintype B] [DecidableEq B]
    (f : X ⟶ Spec (.of K)) [Smooth f] (p : ℕ) (hp : 0 < p)
    (x : B → X) (hx : Function.Injective x)
    (hgrade : ∀ b, Order.coheight (x b) = p) :
    ∃ a : MvPolynomial σ K, ∃ ha : a.IsHomogeneous 1,
      ∃ hmem : ∀ b, x b ∈ embeddedU X e a,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ F : Fin p → MvPolynomial σ K, ∃ hF : ∀ i,(F i).IsHomogeneous N,
        let hU := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
        let P : B → Ideal (embeddedA X e a) := fun b => chartPrime hU ⟨x b,hmem b⟩
        let J := cutIdeal e a ha N F hF
        ∀ b, P b ∈ J.minimalPrimes ∧
          J.map (algebraMap _ (Localization.AtPrime (P b))) = maximalIdeal (Localization.AtPrime (P b)) ∧
          Module.length (Localization.AtPrime (P b))
           ((Localization.AtPrime (P b)) ⧸ J.map (algebraMap _ (Localization.AtPrime (P b)))) = 1 := by
  classical
  obtain ⟨a,ha,hmem,hbank⟩ := actual_projective_common_prime_bank X e p hp x hx hgrade
  let U := embeddedU X e a
  let hU : IsAffineOpen U := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let P : B → Ideal (embeddedA X e a) := fun b => chartPrime hU ⟨x b,hmem b⟩
  letI : ∀ b,(P b).IsPrime := hbank.1
  letI : IsNoetherianRing Γ(X,U) := (nativeAffineScalar_properties f U hU).2
  letI : ∀ b, IsNoetherianRing (Localization.AtPrime (P b)) := fun b => inferInstance
  have hex : ∀ b, ∃ v : Fin p → Localization.AtPrime (P b),
      Ideal.span (Set.range v) = maximalIdeal (Localization.AtPrime (P b)) := by
    intro b
    obtain ⟨v,D,hv,_⟩ := actual_affine_prime_exact_normal_parameters f U hU (P b) p (hbank.2.1 b)
    exact ⟨v,hv⟩
  choose v hv using hex
  obtain ⟨G,hG⟩ := simultaneous_localized_sharp_cut P hbank.2.2.1 v hv
  obtain ⟨N₀,hN₀⟩ := actual_homogeneous_family e a ha G
  refine ⟨a,ha,hmem,N₀,?_⟩
  intro N hN
  obtain ⟨F,hF,hEq⟩ := hN₀ N hN
  refine ⟨F,hF,?_⟩
  dsimp only
  intro b
  let J := cutIdeal e a ha N F hF
  have hJ : J = Ideal.span (Set.range G) := by
    unfold J cutIdeal
    rw [show (fun i => actualFrac X e a ha N (F i) (hF i)) = G from funext hEq]
  have hl : J.map (algebraMap _ (Localization.AtPrime (P b))) =
      maximalIdeal (Localization.AtPrime (P b)) := by rw [hJ]; exact hG b
  have hs : J ≤ P b := by
    intro w hw
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (P b)) (P b) w).mp
    rw [← hl]
    exact Ideal.mem_map_of_mem _ hw
  exact ⟨minimal_of_unit_local_cut (P b) J hs hl,hl,localized_cut_length (P b) J hl⟩

/-- The same bank simultaneously consists of genuine global generic
branches in the actual projective zero locus. -/
theorem actual_global_simultaneous_bank {B : Type*} [Fintype B] [DecidableEq B]
    (f : X ⟶ Spec (.of K)) [Smooth f] (p : ℕ) (hp : 0 < p)
    (x : B → X) (hx : Function.Injective x)
    (hgrade : ∀ b, Order.coheight (x b) = p) :
    ∃ a : MvPolynomial σ K, ∃ ha : a.IsHomogeneous 1,
      ∃ hmem : ∀ b, x b ∈ embeddedU X e a,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ F : Fin p → MvPolynomial σ K, ∃ hF : ∀ i,(F i).IsHomogeneous N,
        let hU := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
        let P : B → Ideal (embeddedA X e a) := fun b => chartPrime hU ⟨x b,hmem b⟩
        let J := cutIdeal e a ha N F hF
        ∀ b, (∃ hxs : x b ∈ globalCut e F,
          (⟨x b,hxs⟩ : globalCut e F) ∈ genericPoints (globalCut e F)) ∧
          P b ∈ J.minimalPrimes ∧
          J.map (algebraMap _ (Localization.AtPrime (P b))) = maximalIdeal (Localization.AtPrime (P b)) ∧
          Module.length (Localization.AtPrime (P b))
           ((Localization.AtPrime (P b)) ⧸ J.map (algebraMap _ (Localization.AtPrime (P b)))) = 1 := by
  obtain ⟨a,ha,hmem,N₀,hN₀⟩ := actual_simultaneous_sharp_cut e f p hp x hx hgrade
  refine ⟨a,ha,hmem,N₀,?_⟩
  intro N hN
  obtain ⟨F,hF,hbank⟩ := hN₀ N hN
  exact ⟨F,hF,fun b => ⟨chart_minimal_global_generic e a ha N F hF ⟨x b,hmem b⟩ (hbank b).1,hbank b⟩⟩

#print axioms actual_global_simultaneous_bank
#print axioms actual_simultaneous_sharp_cut
end GSTNativeActualSimultaneousSharpCut
