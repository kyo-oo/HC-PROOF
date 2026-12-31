import GSTNativeAffineContactJets
import GSTNativeActualPointScalar
import GSTNativeEmbeddedLinearAxisPencil
import GSTNativeSchemeLocalUnitPulse

noncomputable section
namespace GSTNativeFiniteContactJets
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeLinearAxisHomogenization
open GSTNativeEmbeddedLinearAxisPencil GSTNativeActualPointScalar GSTNativeActualPencilScreen
open GSTNativeSchemeLocalUnitPulse
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {σ K : Type} [Field K] [Infinite K] {X : Scheme.{0}}
variable (g : X ⟶ Spec (.of K)) [Smooth g]
variable (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
variable {I J : Type} [Fintype I] [Fintype J]
variable (p : I → (Spec (.of K) ⟶ X)) (hp : ∀ i, p i ≫ g = 𝟙 _)

abbrev contactChart (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) : X.affineOpens :=
  ⟨embeddedU X m a, (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage m⟩

/-- On the genuine affine chart the evaluation ideal is literally the
prime of the rational point. -/
theorem point_kernel_chart_prime
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (i : I) (hx : p i (IsLocalRing.closedPoint K) ∈ embeddedU X m a) :
    RingHom.ker (actualPointEval (p i) (contactChart m a ha) hx) =
      ((contactChart m a ha).2.primeIdealOf
        ⟨p i (IsLocalRing.closedPoint K), hx⟩).asIdeal := by
  let U := contactChart m a ha
  let hU : (⊤ : (Spec (.of K) : Scheme).Opens) ≤ p i ⁻¹ᵁ U.1 := by
    intro x hx'
    have he : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    change p i x ∈ U.1
    rw [he]
    exact hx
  ext s
  change actualPointEval (p i) U hx s = 0 ↔ _
  rw [U.2.primeIdealOf_eq_map_closedPoint]
  change actualPointEval (p i) U hx s = 0 ↔
    ¬ IsUnit ((X.presheaf.germ U.1 _ hx) s)
  have h' := Scheme.basicOpen_appLE (p i) ⊤ U.1 hU s
  rw [top_inf_eq] at h'
  rw [basicOpen_eq_of_affine'] at h'
  change PrimeSpectrum.basicOpen (actualPointEval (p i) U hx s) =
    p i ⁻¹ᵁ X.basicOpen s at h'
  have hs : IsLocalRing.closedPoint K ∈ PrimeSpectrum.basicOpen (actualPointEval (p i) U hx s) ↔
      p i (IsLocalRing.closedPoint K) ∈ X.basicOpen s := by rw [h']; rfl
  rw [← X.mem_basicOpen s (p i (IsLocalRing.closedPoint K)) hx, ← hs]
  simp [PrimeSpectrum.mem_basicOpen, IsLocalRing.closedPoint, Ideal.eq_bot_of_prime]

/-- No unit twists in the chosen chart. The values and tangent covectors
of every section at every genuine rational point are prescribed at once. -/
theorem actual_finite_contact_jets
    (hinj : Function.Injective fun i => p i (IsLocalRing.closedPoint K)) :
    ∃ a : MvPolynomial σ K, ∃ ha : a.IsHomogeneous 1,
      ∃ hx : ∀ i, p i (IsLocalRing.closedPoint K) ∈ embeddedU X m a,
      letI : Algebra K (embeddedA X m a) := (nativeAffineScalar g _).toAlgebra
      let ev := fun i => pointAlgHom g (p i) (hp i) (contactChart m a ha) (hx i)
      ∀ (v : I → J → K) (φ : ∀ i, J → PointTangent (ev i) →ₗ[K] K),
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : J → MvPolynomial σ K,
      ∃ hP : ∀ j, (P j).IsHomogeneous N,
        ∀ i j, ev i (actualFrac X m a ha N (P j) (hP j)) = v i j ∧
          ∀ D : PointTangent (ev i), D (actualFrac X m a ha N (P j) (hP j)) = φ i j D := by
  classical
  obtain ⟨a,ha,hx⟩ := actual_bank_common_axis X m (fun i => p i (IsLocalRing.closedPoint K))
  refine ⟨a,ha,hx,?_⟩
  dsimp only
  let A := embeddedA X m a
  letI : Algebra K A := (nativeAffineScalar g _).toAlgebra
  let ev := fun i => pointAlgHom g (p i) (hp i) (contactChart m a ha) (hx i)
  have hU : IsAffineOpen (embeddedU X m a) := (contactChart m a ha).2
  obtain ⟨hsm,_⟩ := nativeAffineScalar_properties g _ hU
  letI : Algebra.Smooth K A := RingHom.smooth_algebraMap.mp hsm
  letI : Algebra.FiniteType K A := inferInstance
  have hke : Function.Injective fun i => RingHom.ker (ev i).toRingHom := by
    intro i j hij
    have h1 := point_kernel_chart_prime m p a ha i (hx i)
    have h2 := point_kernel_chart_prime m p a ha j (hx j)
    change RingHom.ker (actualPointEval (p i) (contactChart m a ha) (hx i)) =
      RingHom.ker (actualPointEval (p j) (contactChart m a ha) (hx j)) at hij
    rw [h1,h2] at hij
    have hpoint : (contactChart m a ha).2.primeIdealOf
      ⟨p i (IsLocalRing.closedPoint K),hx i⟩ =
      (contactChart m a ha).2.primeIdealOf
      ⟨p j (IsLocalRing.closedPoint K),hx j⟩ := PrimeSpectrum.ext hij
    have h := congrArg ((contactChart m a ha).2.fromSpec) hpoint
    rw [(contactChart m a ha).2.fromSpec_primeIdealOf,
      (contactChart m a ha).2.fromSpec_primeIdealOf] at h
    exact hinj h
  intro v φ
  choose G hG using fun j => simultaneous_affine_jets ev hke
    (fun i => v i j) (fun i => φ i j)
  choose F hF using fun j => actualChartMap_surjective X m a ha (G j)
  obtain ⟨N₀,hN₀⟩ := commonHomogeneousFamily a ha F
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨P,hP,hPf⟩ := hN₀ N hN
  refine ⟨P,hP,?_⟩
  intro i j
  have he : actualFrac X m a ha N (P j) (hP j) = G j := by
    unfold actualFrac
    rw [hPf,hF]
  rw [he]
  exact hG j i

#print axioms point_kernel_chart_prime
#print axioms actual_finite_contact_jets
end GSTNativeFiniteContactJets
