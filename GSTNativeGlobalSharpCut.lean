import GSTNativeGlobalOrdinaryCut
import GSTNativeHomogeneousCutGeneration

/-! A genuine global ordinary cut on the prescribed original X.
The homogeneous equations are actual, the local prime multiplicity
is one, and the cut ideal—not its Jacobian—glues on the entire cover.
No assertion about Hodge directions or class-rank growth is made. -/
noncomputable section
namespace GSTNativeGlobalSharpCut
open CategoryTheory AlgebraicGeometry MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeLinearAxisJacobianSheaf
open GSTNativeAugmentedAxisCover GSTNativeActualPrimeBank
open GSTNativeEmbeddedLinearAxisPencil GSTNativeHomogeneousCutGeneration
open GSTNativeGlobalOrdinaryCut
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K] [Infinite K] [Finite σ] {X : Scheme.{u}} [X.IsSeparated]
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

theorem chart_localCut_eq {ι : Type*} (ell : MvPolynomial σ K)
    (hell : ell.IsHomogeneous 1) (N : ℕ) (F : ι → MvPolynomial σ K)
    (hF : ∀ k,(F k).IsHomogeneous N) (i : Option σ) :
    localCut e (axes ell) (axes_homogeneous ell hell) N F hF i =
      cutIdeal e (axes ell i) (axes_homogeneous ell hell i) N F hF := by
  rfl

/-- Full sheaf support is exactly the genuine homogeneous vanishing locus.
All points are covered by honest affine charts, not a selected finite bank. -/
theorem ordinaryCut_support_eq_globalCut {ι : Type*} (ell : MvPolynomial σ K)
    (hell : ell.IsHomogeneous 1) (N : ℕ) (F : ι → MvPolynomial σ K)
    (hF : ∀ k,(F k).IsHomogeneous N) :
    ((ordinaryCut e (axes ell) (axes_homogeneous ell hell) N F hF).support : Set X)
      = globalCut e F := by
  ext x
  obtain ⟨i,hi⟩ := augmented_axis_cover e ell hell x
  let z : (chart e (axes ell) (axes_homogeneous ell hell) i).1 := ⟨x,hi⟩
  change (z : X) ∈ (ordinaryCut e (axes ell) (axes_homogeneous ell hell) N F hF).support ↔ (z : X) ∈ globalCut e F
  rw [ordinaryCut_prime_iff e (axes ell) (axes_homogeneous ell hell) N F hF i z,
    chart_localCut_eq e ell hell N F hF i]
  exact (globalCut_chart_iff e (axes ell i) (axes_homogeneous ell hell i) N F hF z).symm

/-- For each authentic original-X point of coheight p, and each sufficiently
large common degree, p homogeneous equations define a global ordinary
cut with that point an actual generic branch of local multiplicity one. -/
theorem actual_global_sharp_cut [CharZero K]
    (f : X ⟶ Spec (.of K)) [Smooth f] (x : X)
    (p : ℕ) (hp : Order.coheight x = p) :
    ∃ ell : MvPolynomial σ K, ∃ hell : ell.IsHomogeneous 1,
      ∃ hx : x ∈ embeddedU X e ell,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ F : Fin p → MvPolynomial σ K, ∃ hF : ∀ i,(F i).IsHomogeneous N,
        let U := chart e (axes ell) (axes_homogeneous ell hell) none
        let hU := (Proj.isAffineOpen_basicOpen _ _ hell zero_lt_one).preimage e
        let P := chartPrime hU ⟨x,hx⟩
        let I := ordinaryCut e (axes ell) (axes_homogeneous ell hell) N F hF
        let J : Ideal (embeddedA X e ell) := I.ideal U
        (∃ hxs : x ∈ I.support,
          (⟨x,hxs⟩ : I.support) ∈ genericPoints (I.support : Set X)) ∧
        P ∈ J.minimalPrimes ∧
        J.map (algebraMap _ (Localization.AtPrime P)) = maximalIdeal (Localization.AtPrime P) ∧
        Module.length (Localization.AtPrime P)
          ((Localization.AtPrime P) ⧸ J.map (algebraMap _ (Localization.AtPrime P))) = 1 := by
  obtain ⟨ell,hell,hx,N₀,hN₀⟩ := actual_projective_sharp_cut e f x p hp
  refine ⟨ell,hell,hx,N₀,?_⟩
  intro N hN
  obtain ⟨F,hF,hmin,hmap,hlen⟩ := hN₀ N hN
  refine ⟨F,hF,?_⟩
  dsimp only
  rw [ordinaryCut_ideal e (axes ell) (axes_homogeneous ell hell) N F hF none]
  refine ⟨ordinaryCut_generic_of_minimal e (axes ell) (axes_homogeneous ell hell) N F hF none
    ⟨x,hx⟩ hmin, hmin,hmap,hlen⟩

#print axioms ordinaryCut_support_eq_globalCut
#print axioms actual_global_sharp_cut
end GSTNativeGlobalSharpCut
