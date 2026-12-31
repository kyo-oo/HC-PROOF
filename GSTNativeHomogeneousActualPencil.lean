import GSTNativeEmbeddedLinearAxisPencil
import GSTNativeActualAffinePencil

/-! Actual smooth projective chart pencil -> one pair of homogeneous
polynomials of every sufficiently large common degree. Actual local
Jacobian lengths jump independently on genuine selected positive-height
prime bank. Off-bank support screen is a separate receipt. -/
noncomputable section
namespace GSTNativeHomogeneousActualPencil
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeSchemeLocalUnitPulse GSTNativeActualAffinePencil GSTNativeJacobianPulse
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K B : Type u} [Field K] [CharZero K] [Fintype B] [DecidableEq B]

theorem actual_homogeneous_prime_pencil
    (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [Smooth f]
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hscalar : (actualChartMap X m a ha).comp (chartScalar a) =
      nativeAffineScalar f (embeddedU X m a))
    (P : B → Ideal (embeddedA X m a)) [∀ b,(P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (hpos : ∀ b, (P b).height ≠ 0)
    (c : B → K) :
    letI : Algebra K (embeddedA X m a) := (nativeAffineScalar f (embeddedU X m a)).toAlgebra
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ F G : MvPolynomial σ K,
      ∃ hF : F.IsHomogeneous N, ∃ hG : G.IsHomogeneous N,
      ∀ t : K, ∃ ht : (F+C t*G).IsHomogeneous N, ∀ b,
        Module.length (Localization.AtPrime (P b))
          ((Localization.AtPrime (P b)) ⧸
            jacIdeal (algebraMap (embeddedA X m a) (Localization.AtPrime (P b))
              (actualFrac X m a ha N (F+C t*G) ht))
              (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
                d (algebraMap (embeddedA X m a) (Localization.AtPrime (P b))
                  (actualFrac X m a ha N (F+C t*G) ht)))) = if t=c b then 2 else 1 := by
  let A := embeddedA X m a
  letI : Algebra K A := (nativeAffineScalar f (embeddedU X m a)).toAlgebra
  have hU : IsAffineOpen (embeddedU X m a) :=
    (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage m
  obtain ⟨r,s,hrs⟩ := actual_affine_chart_pencil_lengths f (embeddedU X m a) hU P hincomp hpos c
  obtain ⟨N₀,hN₀⟩ := actual_linear_axis_pencil X m a ha r s
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨F,G,hF,hG,hr,hg,ht⟩ := hN₀ N hN
  refine ⟨F,G,hF,hG,?_⟩
  intro t
  obtain ⟨ht,he⟩ := ht t
  refine ⟨ht,?_⟩
  intro b
  have hs : actualChartMap X m a ha (chartScalar a t) = algebraMap K A t := by
    exact DFunLike.congr_fun hscalar t
  rw [he,hs]
  exact hrs b t

theorem actual_homogeneous_prime_pencil_stable
    (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [Smooth f]
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hscalar : (actualChartMap X m a ha).comp (chartScalar a) =
      nativeAffineScalar f (embeddedU X m a))
    (P : B → Ideal (embeddedA X m a)) [∀ b,(P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) (hpos : ∀ b, (P b).height ≠ 0)
    (c : B → K) :
    letI : Algebra K (embeddedA X m a) := (nativeAffineScalar f (embeddedU X m a)).toAlgebra
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ F G : MvPolynomial σ K,
      ∃ hF : F.IsHomogeneous N, ∃ hG : G.IsHomogeneous N,
      ∀ t : K, ∃ ht : (F+C t*G).IsHomogeneous N, ∀ b (h : Localization.AtPrime (P b)),
        h ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))^4 →
        Module.length (Localization.AtPrime (P b))
          ((Localization.AtPrime (P b)) ⧸
            jacIdeal (algebraMap (embeddedA X m a) (Localization.AtPrime (P b))
              (actualFrac X m a ha N (F+C t*G) ht)+h)
              (fun d : Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)) =>
                d (algebraMap (embeddedA X m a) (Localization.AtPrime (P b))
                  (actualFrac X m a ha N (F+C t*G) ht)+h))) = if t=c b then 2 else 1 := by
  let A := embeddedA X m a
  letI : Algebra K A := (nativeAffineScalar f (embeddedU X m a)).toAlgebra
  have hU : IsAffineOpen (embeddedU X m a) :=
    (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage m
  obtain ⟨r,s,hrs⟩ := actual_affine_chart_pencil_stable f (embeddedU X m a) hU P hincomp hpos c
  obtain ⟨N₀,hN₀⟩ := actual_linear_axis_pencil X m a ha r s
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨F,G,hF,hG,hr,hg,ht⟩ := hN₀ N hN
  refine ⟨F,G,hF,hG,?_⟩
  intro t
  obtain ⟨ht,he⟩ := ht t
  refine ⟨ht,?_⟩
  intro b h hh
  have hs : actualChartMap X m a ha (chartScalar a t) = algebraMap K A t := by
    exact DFunLike.congr_fun hscalar t
  rw [he,hs]
  exact hrs b t h hh

end GSTNativeHomogeneousActualPencil
