import GSTNativeActualProperSimultaneousCut
import GSTNativeBasepointFreeExtension

/-! Actual basepoint-free (n+1)-equation system containing a proper
p-cut with an arbitrary finite bank of genuine original-X branches.
This is an equation-level finite projective projection certificate; it
does not claim a formal scheme morphism or a new Hodge class. -/
noncomputable section
namespace GSTNativeProjectionEquationBank
open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank
open GSTNativeEmbeddedLinearAxisPencil GSTNativeHomogeneousCutGeneration
open GSTNativeProperCutStep GSTNativeActualMixedBranchBank
open GSTNativeActualProperSimultaneousCut GSTNativeBasepointFreeExtension
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Field K] [CharZero K] [Infinite K] [Finite σ]
variable {X : Scheme.{u}} [IsNoetherian X]
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

theorem actual_projection_equation_bank {B : Type*} [Fintype B] [DecidableEq B]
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
          ∃ j : Fin p → Fin (n+1), Function.Injective j ∧ ∀ i,F (j i)=G i) := by
  obtain ⟨a,ha,hmem,N₀,hN₀⟩ := proper_simultaneous_bank e f p hp x hx hgrade
  refine ⟨a,ha,hmem,max 1 N₀,?_⟩
  intro N hN
  obtain ⟨G,hG,hbank,hpure,hlow⟩ := hN₀ N ((le_max_right _ _).trans hN)
  refine ⟨G,hG,hbank,hpure,?_⟩
  exact actual_basepoint_free_extension e f N p n (by omega) G hG hlow hbound

#print axioms actual_projection_equation_bank
end GSTNativeProjectionEquationBank
