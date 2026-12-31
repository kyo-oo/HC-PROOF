import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import GSTNativeLinearAxisHomogenization
import GSTNativeCommonLinearAxis

/-! Lift an actual original-X affine pencil on a chosen common linear
axis to one pair of genuine homogeneous projective polynomials, at
every sufficiently large common degree. -/
noncomputable section
namespace GSTNativeEmbeddedLinearAxisPencil
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeLinearAxisChart GSTNativeLinearAxisHomogenization
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K]
abbrev embeddedU (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : MvPolynomial σ K) :=
  e ⁻¹ᵁ (Proj.basicOpen (grade (σ:=σ) (K:=K)) a)
abbrev embeddedA (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : MvPolynomial σ K) :=
  Γ(X, embeddedU X e a)

noncomputable def actualChartMap (X : Scheme.{u})
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : MvPolynomial σ K)
    (ha : a.IsHomogeneous 1) : Chart a →+* embeddedA X e a :=
  (e.app (Proj.basicOpen _ a)).hom.comp
    (Proj.basicOpenIsoAway (grade (σ:=σ) (K:=K)) a ha zero_lt_one).hom.hom

theorem actualChartMap_surjective (X : Scheme.{u})
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) :
    Function.Surjective (actualChartMap X e a ha) := by
  exact (e.app_surjective (Proj.basicOpen _ a)
    (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one)).comp
    ((ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway
      (grade (σ:=σ) (K:=K)) a ha zero_lt_one).hom).2)

def actualFrac (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d) : embeddedA X e a :=
  actualChartMap X e a ha (frac a ha d g hg)

theorem actual_linear_axis_pencil (X : Scheme.{u})
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (v w : embeddedA X e a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P Q : MvPolynomial σ K,
      ∃ hP : P.IsHomogeneous N, ∃ hQ : Q.IsHomogeneous N,
        actualFrac X e a ha N P hP = v ∧ actualFrac X e a ha N Q hQ = w ∧
        ∀ t : K, ∃ ht : (P + C t * Q).IsHomogeneous N,
          actualFrac X e a ha N (P+C t*Q) ht =
            v + actualChartMap X e a ha (chartScalar a t) * w := by
  obtain ⟨v₀,hv₀⟩ := actualChartMap_surjective X e a ha v
  obtain ⟨w₀,hw₀⟩ := actualChartMap_surjective X e a ha w
  obtain ⟨N₀,hN₀⟩ := commonPencil a ha v₀ w₀
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨P,Q,hP,hQ,hPv,hQw,ht⟩ := hN₀ N hN
  refine ⟨P,Q,hP,hQ,?_,?_,?_⟩
  · unfold actualFrac
    rwa [hPv]
  · unfold actualFrac
    rwa [hQw]
  · intro t
    obtain ⟨hp,he⟩ := ht t
    refine ⟨hp,?_⟩
    unfold actualFrac
    rw [he,map_add,map_mul,hv₀,hw₀]

/-- Every actual finite bank has a common degree-one chart, even if no
standard coordinate is nonzero simultaneously at all its points. -/
theorem actual_bank_common_axis {B : Type*} [Finite B] [Infinite K]
    (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (x : B → X) :
    ∃ a : MvPolynomial σ K, a.IsHomogeneous 1 ∧ ∀ b, x b ∈ embeddedU X e a := by
  obtain ⟨a,ha,havoid⟩ := GSTNativeCommonLinearAxis.projective_bank_common_linear_axis
    (fun b => e (x b))
  refine ⟨a,ha,?_⟩
  intro b
  change e (x b) ∈ Proj.basicOpen _ a
  exact (Proj.mem_basicOpen _ _ _).mpr (havoid b)

end GSTNativeEmbeddedLinearAxisPencil
