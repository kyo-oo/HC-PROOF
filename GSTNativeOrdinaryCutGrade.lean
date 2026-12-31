import GSTNativeHomogeneousCutGeneration
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
noncomputable section
namespace GSTNativeOrdinaryCutGrade
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeHomogeneousCutGeneration GSTNativeActualPrimeBank GSTNativeSchemeLocalUnitPulse
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K] [Infinite K] {X : Scheme.{u}}
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

/-- Every point in an honest k-equation global cut specializes from a
point of grade at most k, including nonproper homogeneous cuts. -/
theorem cut_has_low_generalization (f : X ⟶ Spec (.of K)) [Smooth f]
    (N k : ℕ) (F : Fin k → MvPolynomial σ K) (hF : ∀ i, (F i).IsHomogeneous N)
    (x : X) (hx : x ∈ globalCut e F) :
    ∃ y ∈ globalCut e F, x ≤ y ∧ Order.coheight y ≤ k := by
  classical
  obtain ⟨a,ha,hm⟩ := actual_bank_common_axis X e (fun _ : Unit => x)
  let U := embeddedU X e a
  let hU : IsAffineOpen U := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  letI : IsNoetherianRing Γ(X,U) := (nativeAffineScalar_properties f U hU).2
  let xv : U := ⟨x,hm ()⟩
  let P := chartPrime hU xv
  let J := cutIdeal e a ha N F hF
  have hJP : J ≤ P := (globalCut_chart_iff e a ha N F hF xv).mp hx
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_minimalPrimes_le hJP
  let q : PrimeSpectrum Γ(X,U) := ⟨Q,hQ.1.1⟩
  have hy : hU.fromSpec q ∈ U := by
    change hU.fromSpec q ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨q,rfl⟩
  let yv : U := ⟨hU.fromSpec q,hy⟩
  have he : hU.primeIdealOf yv = q := hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf yv)
  have heQ : chartPrime hU yv = Q := congrArg PrimeSpectrum.asIdeal he
  have hcut : (yv : X) ∈ globalCut e F := (globalCut_chart_iff e a ha N F hF yv).mpr (by rw [heQ]; exact hQ.1.2)
  have hsp : q ⤳ hU.primeIdealOf xv := (PrimeSpectrum.le_iff_specializes _ _).mp hQP
  have hxy : x ≤ (yv : X) := Scheme.le_iff_specializes.mpr (by simpa only [hU.fromSpec_primeIdealOf] using hsp.map hU.fromSpec.continuous)
  let s : Finset Γ(X,U) := Finset.univ.image (fun i => actualFrac X e a ha N (F i) (hF i))
  have hJ : J = Ideal.span (s : Set Γ(X,U)) := by
    unfold J cutIdeal s
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  have hheight : Q.height ≤ s.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (by rwa [← hJ])
  have hcard : s.card ≤ k := Finset.card_image_le.trans (by simp)
  refine ⟨yv,hcut,hxy,?_⟩
  rw [← chartPrime_height hU yv,heQ]
  exact hheight.trans (by exact_mod_cast hcard)

#print axioms cut_has_low_generalization
end GSTNativeOrdinaryCutGrade
