import GSTNativeActualAffineBilinear
import GSTNativeHomogeneousCutGeneration
import GSTNativeActualHomogeneousLength

/-! Homogenize the genuine two-axis GST wave of native local normal
parameters at every sufficiently large common degree. Its nonlinear
mixed branch length is the actual global glued Jacobian sheaf stalk
length, for all scalar pairs and all fourth-order perturbations.
Off-bank screening and Hodge visibility remain separate. -/
noncomputable section
namespace GSTNativeHomogeneousBilinearPencil
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeSchemeLocalUnitPulse GSTNativeActualAffineBilinear
open GSTNativeSharedUnitMultijet GSTNativeBilinearPrimePencil GSTNativeJacobianPulse
open GSTNativeHomogeneousCutGeneration GSTNativeActualHomogeneousLength
open GSTNativeProjectiveScalar GSTNativeLinearAxisJacobianSheaf
open GSTNativeJacobianSmoothGlue GSTNativePulseCycleAssembly
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K B : Type u} [Field K] [CharZero K] [Fintype B] [DecidableEq B]

def homogeneousFamily (F:Fin 4→MvPolynomial σ K) (s t:K) : MvPolynomial σ K :=
  ∑ j, C (bilinearWeights s t j)*F j

theorem homogeneousFamily_hom (F:Fin 4→MvPolynomial σ K) (N:ℕ)
    (hF:∀ j,(F j).IsHomogeneous N) (s t:K) :
    (homogeneousFamily F s t).IsHomogeneous N := by
  unfold homogeneousFamily
  apply IsHomogeneous.sum
  intro j _
  exact (hF j).C_mul _

theorem actual_homogeneous_prime_bilinear_stable
    (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [Smooth f]
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hscalar : (actualChartMap X m a ha).comp (chartScalar a) =
      nativeAffineScalar f (embeddedU X m a))
    (P : B → Ideal (embeddedA X m a)) [∀ b,(P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (hpos : ∀ b, (P b).height ≠ 0)
    (role : B → Fin 3) :
    letI : Algebra K (embeddedA X m a) := (nativeAffineScalar f (embeddedU X m a)).toAlgebra
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ F : Fin 4→MvPolynomial σ K,
      ∃ hF : ∀ j,(F j).IsHomogeneous N,
      ∀ s t : K, ∀ b (h : Localization.AtPrime (P b)),
        h ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))^4 →
        Module.length (Localization.AtPrime (P b))
          ((Localization.AtPrime (P b)) ⧸
            jacIdeal (algebraMap (embeddedA X m a) (Localization.AtPrime (P b))
              (actualFrac X m a ha N (homogeneousFamily F s t) (homogeneousFamily_hom F N hF s t))+h)
              (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
                d (algebraMap (embeddedA X m a) (Localization.AtPrime (P b))
                  (actualFrac X m a ha N (homogeneousFamily F s t) (homogeneousFamily_hom F N hF s t))+h))) =
            if control (role b) s t=1 then 2 else 1 := by
  let A := embeddedA X m a
  letI : Algebra K A := (nativeAffineScalar f (embeddedU X m a)).toAlgebra
  have hU : IsAffineOpen (embeddedU X m a) :=
    (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage m
  obtain ⟨v,hv⟩ := actual_affine_bilinear_stable f (embeddedU X m a) hU P hincomp hpos role
  obtain ⟨N₀,hN₀⟩ := actual_homogeneous_family m a ha v
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨F,hF,hread⟩ := hN₀ N hN
  refine ⟨F,hF,fun s t b h hh=>?_⟩
  have he : actualFrac X m a ha N (homogeneousFamily F s t) (homogeneousFamily_hom F N hF s t) =
      affineFamily (K:=K) v s t := by
    unfold actualFrac
    rw [←chartEval_homogeneous a ha N (homogeneousFamily F s t) (homogeneousFamily_hom F N hF s t)]
    unfold homogeneousFamily affineFamily
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_mul,chartEval_homogeneous a ha N (F j) (hF j)]
    rw [show chartEval a ha (C (bilinearWeights s t j)) = chartScalar a (bilinearWeights s t j) by simp [chartEval]]
    change (actualChartMap X m a ha) (chartScalar a (bilinearWeights s t j)) *
        actualFrac X m a ha N (F j) (hF j) = _
    rw [hread j]
    rw [show actualChartMap X m a ha (chartScalar a (bilinearWeights s t j)) =
      algebraMap K A (bilinearWeights s t j) from DFunLike.congr_fun hscalar _]
  rw [he]
  exact hv b s t h hh

variable {J : Type*} [Finite J] {X : Scheme.{u}} [X.IsSeparated]
variable (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
variable (a : J → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)

theorem actual_global_bilinear_stalk_law
    (f : X ⟶ Spec (.of K)) [Smooth f] (hover : m ≫ projectiveBase = f)
    (i : J) (P : B → PrimeSpectrum (embeddedA X m (a i)))
    (hincomp : ∀ b j, b ≠ j → ¬ (P j).asIdeal ≤ (P b).asIdeal)
    (hpos : ∀ b, (P b).asIdeal.height ≠ 0) (role : B → Fin 3) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ F : Fin 4→MvPolynomial σ K,
      ∃ hF : ∀ j,(F j).IsHomogeneous N,
      ∀ s t : K, ∀ H : MvPolynomial σ K, ∀ hH : H.IsHomogeneous N,
        (∀ b, algebraMap (embeddedA X m (a i)) (Localization.AtPrime (P b).asIdeal)
          (actualFrac X m (a i) (ha i) N H hH) ∈
            (IsLocalRing.maximalIdeal (Localization.AtPrime (P b).asIdeal))^4) →
        ∃ hQ : (homogeneousFamily F s t+H).IsHomogeneous N, ∀ b,
          stalkLength (nativeJacobianSheaf m a ha f N (homogeneousFamily F s t+H) hQ)
            ((chart m a ha i).2.fromSpec (P b)) = if control (role b) s t=1 then 2 else 1 := by
  obtain ⟨N₀, hN₀⟩ := actual_homogeneous_prime_bilinear_stable X f m (a i) (ha i)
    (actual_scalar_compatibility X m f hover (a i) (ha i))
    (fun b => (P b).asIdeal) hincomp hpos role
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨F,hF,hpencil⟩ := hN₀ N hN
  refine ⟨F,hF,?_⟩
  intro s t H hH hvanish
  have ht := homogeneousFamily_hom F N hF s t
  have hQ : (homogeneousFamily F s t+H).IsHomogeneous N := ht.add hH
  refine ⟨hQ,?_⟩
  intro b
  rw [homogeneous_stalkLength m a ha f N _ hQ i (P b), localSection_eq_actualFrac,
    actualFrac_add m a ha i N _ _ ht hH hQ]
  letI : Algebra K (embeddedA X m (a i)) := (nativeAffineScalar f (embeddedU X m (a i))).toAlgebra
  change Module.length (Localization.AtPrime (P b).asIdeal)
    ((Localization.AtPrime (P b).asIdeal) ⧸
      GSTNativeProjectiveOverlapJacobian.intrinsicJacobian (K:=K)
        (algebraMap (embeddedA X m (a i)) (Localization.AtPrime (P b).asIdeal)
          (actualFrac X m (a i) (ha i) N (homogeneousFamily F s t) ht + actualFrac X m (a i) (ha i) N H hH))) = _
  rw [map_add]
  exact hpencil s t b _ (hvanish b)

#print axioms actual_homogeneous_prime_bilinear_stable
#print axioms actual_global_bilinear_stalk_law
end GSTNativeHomogeneousBilinearPencil
