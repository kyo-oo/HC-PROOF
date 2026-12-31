import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi

/-! A genuine finitely generated affine chart: derivations are determined
by actual coordinate generators. This pays the tangent-column rank before
the native unit first-jet multiplier and transcendental screen. -/
namespace GSTNativeAffineDerivationJets
open scoped BigOperators
variable {K A J : Type*} [Field K] [CommRing A] [Algebra K A]
  [Module A K] [IsScalarTower K A K] [SMulCommClass A K K]
abbrev Tangent := Derivation K A K

def evalCoordinates (z : J → A) : Tangent (K := K) (A := A) →ₗ[K] (J → K) where
  toFun D j := D (z j)
  map_add' D E := by ext j; rfl
  map_smul' r D := by ext j; rfl

theorem coordinates_injective (z : J → A)
    (hz : Algebra.adjoin K (Set.range z) = ⊤) :
    Function.Injective (evalCoordinates (K := K) z) := by
  intro D E h
  apply Derivation.ext_of_adjoin_eq_top (Set.range z) hz
  rintro _ ⟨j,rfl⟩
  exact congrFun h j

theorem coordinate_covectors_span [Fintype J] [DecidableEq J] (z : J → A)
    (hz : Algebra.adjoin K (Set.range z) = ⊤)
    (φ : Tangent (K := K) (A := A) →ₗ[K] K) :
    ∃ c : J → K, ∀ D : Tangent (K := K) (A := A),
      φ D = ∑ j, c j * D (z j) := by
  classical
  obtain ⟨ℓ,hℓ⟩ := LinearMap.dualMap_surjective_of_injective
    (coordinates_injective (K := K) z hz) φ
  refine ⟨fun j => ℓ (Pi.single j 1),?_⟩
  intro D
  have hv : (evalCoordinates (K := K) z) D =
      ∑ j : J, D (z j) • Pi.single j (1 : K) := by
    funext j
    simp [evalCoordinates, Finset.sum_apply, Pi.single_apply, eq_comm]
  rw [← hℓ]
  change ℓ ((evalCoordinates (K := K) z) D) = _
  rw [hv, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  exact mul_comm _ _

/-- Value coordinate 1 and actual affine generators cover every value and
tangent jet. Coefficient construction is explicit: solve tangent first,
then adjust only the scalar coefficient. -/
theorem full_affine_jets [Fintype J] [DecidableEq J] (z : J → A)
    (hz : Algebra.adjoin K (Set.range z) = ⊤)
    (e : A →ₐ[K] K) (v : K)
    (φ : Tangent (K := K) (A := A) →ₗ[K] K) :
    ∃ (c₀ : K) (c : J → K),
      c₀ + ∑ j, c j * e (z j) = v ∧
      ∀ D : Tangent (K := K) (A := A), φ D = ∑ j, c j * D (z j) := by
  obtain ⟨c,hc⟩ := coordinate_covectors_span z hz φ
  exact ⟨v - ∑ j, c j * e (z j), c, sub_add_cancel _ _, hc⟩

end GSTNativeAffineDerivationJets
