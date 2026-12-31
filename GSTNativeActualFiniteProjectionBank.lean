import GSTNativeProjectionEquationBank
import GSTNativeActualFiniteProjection

/-! Actual finite projection and simultaneous genuine length-one branch bank on the same original variety. -/
noncomputable section
namespace GSTNativeActualFiniteProjectionBank
open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank
open GSTNativeEmbeddedLinearAxisPencil GSTNativeHomogeneousCutGeneration
open GSTNativeProperCutStep GSTNativeActualMixedBranchBank
open GSTNativeActualProperSimultaneousCut GSTNativeBasepointFreeExtension
open GSTNativeProjectionEquationBank GSTNativeActualFiniteProjection
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type} [Field K] [CharZero K] [Infinite K] [Finite σ]
variable {X : Scheme.{0}} [IsNoetherian X]
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem actual_finite_projection_bank {B : Type*} [Fintype B] [DecidableEq B]
    (f : X ⟶ Spec (.of K)) [Smooth f]
    (n p : ℕ) (hp : 0 < p) (hpn : p ≤ n)
    (hbound : ∀ y : X, Order.coheight y ≤ n)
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
        (∃ F : Fin (n+1) → MvPolynomial σ K,
          (∀ i,(F i).IsHomogeneous N) ∧ globalCut e F = ∅ ∧
          ∃ j : Fin p → Fin (n+1), Function.Injective j ∧ (∀ i,F (j i)=G i) ∧
          ∃ π : X ⟶ Proj (grade (σ:=Fin (n+1)) (K:=K)), IsFinite π ∧
            ((fun y : X => π y) ⁻¹' ProjectiveSpectrum.zeroLocus _
              (Set.range (fun i : Fin p => MvPolynomial.X (R:=K) (j i)))) = globalCut e G) := by
  obtain ⟨a,ha,hmem,N₀,hN₀⟩ := actual_projection_equation_bank e f n p hp hpn hbound x hx hgrade
  refine ⟨a,ha,hmem,max 1 N₀,?_⟩
  intro N hN
  obtain ⟨G,hG,hbank,hpure,F,hF,hempty,j,hj,hFj⟩ := hN₀ N ((le_max_right _ _).trans hN)
  obtain ⟨π,hfinite,hpre⟩ := finite_from_empty_bank (σ:=σ) (τ:=Fin (n+1)) (K:=K) e N F hF (by omega) hempty
  refine ⟨G,hG,hbank,hpure,F,hF,hempty,j,hj,hFj,π,hfinite,?_⟩
  rw [hpre j]
  change globalCut e (fun i : Fin p => F (j i)) = globalCut e G
  rw [show (fun i : Fin p => F (j i)) = G from funext hFj]

#print axioms actual_finite_projection_bank
end GSTNativeActualFiniteProjectionBank
