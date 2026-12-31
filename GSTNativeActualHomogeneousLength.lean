import GSTNativeProjectiveScalar
import GSTNativePulseCycleAssembly

/-! The actual over-base equation discharges the scalar receipt of the
homogeneous native pencil.  Its independently selected local lengths are
lengths of the genuine global glued ideal sheaf, also after arbitrary
homogeneous perturbations with fourth-order bank vanishing. -/
noncomputable section
namespace GSTNativeActualHomogeneousLength
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
open GSTNativeSchemeLocalUnitPulse GSTNativeHomogeneousActualPencil
open GSTNativeProjectiveScalar GSTNativeLinearAxisJacobianSheaf
open GSTNativeJacobianSmoothGlue GSTNativePulseCycleAssembly
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K B : Type u} [Field K] [CharZero K] [Fintype B] [DecidableEq B]
variable {J : Type*} [Finite J] {X : Scheme.{u}} [X.IsSeparated]
variable (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
variable (a : J → MvPolynomial σ K) (ha : ∀ j, (a j).IsHomogeneous 1)

theorem localSection_eq_actualFrac (i : J) (N : ℕ) (Q : MvPolynomial σ K) (hQ : Q.IsHomogeneous N) :
    localSection m a ha i N Q hQ = actualFrac X m (a i) (ha i) N Q hQ := by rfl

theorem physical_scalar_exact (f : X ⟶ Spec (.of K)) (i : J) :
    scalarMap (baseScalar f) (chart m a ha i).1 = nativeAffineScalar f (embeddedU X m (a i)) := by
  ext k
  rfl

theorem actualFrac_add (i : J) (N : ℕ) (Q R : MvPolynomial σ K)
    (hQ : Q.IsHomogeneous N) (hR : R.IsHomogeneous N) (hQR : (Q+R).IsHomogeneous N) :
    actualFrac X m (a i) (ha i) N (Q+R) hQR =
      actualFrac X m (a i) (ha i) N Q hQ + actualFrac X m (a i) (ha i) N R hR := by
  simp only [actualFrac, ← chartEval_homogeneous (a i) (ha i) N, map_add]

theorem actual_homogeneous_sheaf_pencil_stable
    (f : X ⟶ Spec (.of K)) [Smooth f]
    (hover : m ≫ projectiveBase = f)
    (i : J) (P : B → PrimeSpectrum (embeddedA X m (a i)))
    (hincomp : ∀ b j, b ≠ j → ¬ (P j).asIdeal ≤ (P b).asIdeal)
    (hpos : ∀ b, (P b).asIdeal.height ≠ 0) (c : B → K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ F G : MvPolynomial σ K,
      ∃ hF : F.IsHomogeneous N, ∃ hG : G.IsHomogeneous N,
      ∀ t : K, ∀ H : MvPolynomial σ K, ∀ hH : H.IsHomogeneous N,
        (∀ b, algebraMap (embeddedA X m (a i)) (Localization.AtPrime (P b).asIdeal)
          (actualFrac X m (a i) (ha i) N H hH) ∈
            (IsLocalRing.maximalIdeal (Localization.AtPrime (P b).asIdeal))^4) →
        ∃ hQ : (F+C t*G+H).IsHomogeneous N, ∀ b,
          stalkLength (nativeJacobianSheaf m a ha f N (F+C t*G+H) hQ)
            ((chart m a ha i).2.fromSpec (P b)) = if t=c b then 2 else 1 := by
  obtain ⟨N₀, hN₀⟩ := actual_homogeneous_prime_pencil_stable X f m (a i) (ha i)
    (actual_scalar_compatibility X m f hover (a i) (ha i))
    (fun b => (P b).asIdeal) hincomp hpos c
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨F,G,hF,hG,hpencil⟩ := hN₀ N hN
  refine ⟨F,G,hF,hG,?_⟩
  intro t H hH hvanish
  obtain ⟨ht,hh⟩ := hpencil t
  have hQ : (F+C t*G+H).IsHomogeneous N := ht.add hH
  refine ⟨hQ,?_⟩
  intro b
  rw [homogeneous_stalkLength m a ha f N _ hQ i (P b), localSection_eq_actualFrac,
    actualFrac_add m a ha i N _ _ ht hH hQ]
  letI : Algebra K (embeddedA X m (a i)) := (nativeAffineScalar f (embeddedU X m (a i))).toAlgebra
  change Module.length (Localization.AtPrime (P b).asIdeal)
    ((Localization.AtPrime (P b).asIdeal) ⧸
      GSTNativeProjectiveOverlapJacobian.intrinsicJacobian (K:=K)
        (algebraMap (embeddedA X m (a i)) (Localization.AtPrime (P b).asIdeal)
          (actualFrac X m (a i) (ha i) N (F+C t*G) ht + actualFrac X m (a i) (ha i) N H hH))) = _
  rw [map_add]
  exact hh b _ (hvanish b)

end GSTNativeActualHomogeneousLength

#print axioms GSTNativeActualHomogeneousLength.actual_homogeneous_sheaf_pencil_stable
