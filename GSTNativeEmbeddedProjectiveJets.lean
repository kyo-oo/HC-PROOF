import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import GSTNativeProjectiveJetPadding
import GSTNativeAffineDerivationJets

/-! Transport the genuine projective homogeneous jet bank to the actual
closed-embedded original scheme chart. -/
noncomputable section
namespace GSTNativeEmbeddedProjectiveJets
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeProjectiveJetPadding GSTNativeAffineDerivationJets
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K]

abbrev embeddedU (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : σ) :=
  e ⁻¹ᵁ (Proj.basicOpen (grade (σ:=σ) (K:=K)) (MvPolynomial.X a))
abbrev embeddedA (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : σ) :=
  Γ(X, embeddedU X e a)

noncomputable def actualChartMap (X : Scheme.{u})
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : σ) :
    Chart (K:=K) a →+* embeddedA X e a :=
  (e.app (Proj.basicOpen _ (MvPolynomial.X a))).hom.comp
    (Proj.basicOpenIsoAway (grade (σ:=σ) (K:=K)) (MvPolynomial.X a)
      (isHomogeneous_X K a) zero_lt_one).hom.hom

theorem actualChartMap_surjective (X : Scheme.{u})
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e] (a : σ) :
    Function.Surjective (actualChartMap X e a) := by
  exact (e.app_surjective (Proj.basicOpen _ (MvPolynomial.X a))
    (Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X K a) zero_lt_one)).comp
    ((ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway
      (grade (σ:=σ) (K:=K)) (MvPolynomial.X a) (isHomogeneous_X K a) zero_lt_one).hom).2)

def actualFrac (X : Scheme.{u}) (e : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : σ) (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d) : embeddedA X e a :=
  actualChartMap X e a (frac a d g hg)

theorem actual_padded_chart (X : Scheme.{u})
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (g : MvPolynomial σ K) (d e N : ℕ) (a b : σ)
    (hg : g.IsHomogeneous d) (hN : e*d+1 ≤ N) :
    actualFrac X m a N (padded g d e N a b) (padded_homogeneous g d e N a b hg hN) =
      (actualFrac X m a d g hg)^e * actualFrac X m a 1 (MvPolynomial.X b) (isHomogeneous_X K b) := by
  unfold actualFrac
  rw [padded_chart g d e N a b hg hN, map_mul, map_pow]

end GSTNativeEmbeddedProjectiveJets

namespace GSTNativeUnitAffineFullJets
open GSTNativeAffineDerivationJets
open scoped BigOperators
variable {K A J : Type*} [Field K] [CommRing A] [Algebra K A]
  [Algebra A K] [IsScalarTower K A K] [SMulCommClass A K K]
def evalAtElement (u : A) : Tangent (K:=K) (A:=A) →ₗ[K] K where
  toFun D := D u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Full jets survive multiplication by a nonzero *actual affine function*;
the inverse target is solved by the existing coordinate covector theorem.
Every resulting term is a derivative of the genuine product, not a proxy. -/
theorem unit_weighted_full_jets [Fintype J] [DecidableEq J]
    (z : J → A) (hz : Algebra.adjoin K (Set.range z) = ⊤)
    (u : A) (hu : algebraMap A K u ≠ 0)
    (v : K) (φ : Tangent (K:=K) (A:=A) →ₗ[K] K) :
    ∃ (c₀ : K) (c : J → K),
      c₀ * algebraMap A K u + ∑ j, c j * algebraMap A K (u*z j) = v ∧
      ∀ D : Tangent (K:=K) (A:=A), φ D = c₀*D u + ∑ j, c j * D (u*z j) := by
  let e := IsScalarTower.toAlgHom K A K
  let v' := (algebraMap A K u)⁻¹ * v
  let φ' := (algebraMap A K u)⁻¹ • (φ - v' • evalAtElement u)
  obtain ⟨c₀,c,hv,hφ⟩ := full_affine_jets z hz e v' φ'
  change c₀ + ∑ j, c j * algebraMap A K (z j) = v' at hv
  refine ⟨c₀,c,?_,?_⟩
  · simp_rw [map_mul]
    have he : algebraMap A K u * v' = v := by
      dsimp [v']
      rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
    calc
      _ = algebraMap A K u * (c₀ + ∑ j,c j * algebraMap A K (z j)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro j _
          ring
      _ = _ := by rw [hv, he]
  · intro D
    have hφ' := hφ D
    change (algebraMap A K u)⁻¹ * (φ D - v' * D u) = ∑ j,c j * D (z j) at hφ'
    have he : φ D = v' * D u + algebraMap A K u * (∑ j,c j * D (z j)) := by
      have ht := congrArg (fun x => algebraMap A K u * x) hφ'
      change algebraMap A K u * ((algebraMap A K u)⁻¹ * (φ D - v'*D u)) =
          algebraMap A K u * (∑ j,c j * D (z j)) at ht
      rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul] at ht
      rw [← ht]
      ring
    rw [he, ← hv, add_mul, Finset.sum_mul, Finset.mul_sum, add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [D.leibniz]
    simp only [Algebra.smul_def]
    ring
end GSTNativeUnitAffineFullJets

namespace GSTNativeEmbeddedProjectiveJets
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeProjectiveJetPadding GSTNativeAffineDerivationJets
open GSTNativeUnitAffineFullJets
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe v
variable {σ K : Type v} [Field K]

theorem sourceFrac_axis_one (a : σ) :
    frac (K:=K) a 1 (MvPolynomial.X a) (isHomogeneous_X K a) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [frac_val, pow_one, HomogeneousLocalization.val_one]
  exact IsLocalization.Away.mul_invSelf (S := Loc (K:=K) a) (MvPolynomial.X a : MvPolynomial σ K)

theorem actualFrac_axis_one (X : Scheme.{v}) (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) (a : σ) :
    actualFrac X m a 1 (MvPolynomial.X a) (isHomogeneous_X K a) = 1 := by
  rw [actualFrac, sourceFrac_axis_one, map_one]

/-- Actual coordinate descent under the genuine closed immersion. The ambient
homogeneous-localization chart generation, not a surrogate ring hypothesis,
is the only coordinate-generation input. -/
theorem actual_ratios_generate (X : Scheme.{v})
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m] (a : σ)
    [Algebra K (embeddedA X m a)]
    (scalar : K →+* Chart (K:=K) a)
    (hscalar : (actualChartMap X m a).comp scalar = algebraMap K (embeddedA X m a))
    (hambient : Function.Surjective
      (MvPolynomial.eval₂Hom scalar (fun b : σ => frac (K:=K) a 1
        (MvPolynomial.X b) (isHomogeneous_X K b)))) :
    Algebra.adjoin K (Set.range (fun b : σ => actualFrac X m a 1
      (MvPolynomial.X b) (isHomogeneous_X K b))) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro t
  obtain ⟨s,hs⟩ := actualChartMap_surjective X m a t
  obtain ⟨p,hp⟩ := hambient s
  refine ⟨p, ?_⟩
  have h := (MvPolynomial.map_eval₂Hom scalar
      (fun b : σ => frac (K:=K) a 1 (MvPolynomial.X b) (isHomogeneous_X K b))
      (actualChartMap X m a) p)
  rw [hp, hs, hscalar] at h
  rw [MvPolynomial.aeval_eq_eval₂Hom]
  exact h.symm

/-- The actual homogeneous degree-N padded sections fill value and all
tangent jets at the given original-chart rational point whenever the genuine
bank generator has nonzero normalized evaluation. The coefficient
compatibility and ambient coordinate-generation receipts are explicit. -/
theorem actual_padded_sections_full_jets [Fintype σ] [DecidableEq σ]
    (X : Scheme.{v}) (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
    (a : σ) (g : MvPolynomial σ K) (d e N : ℕ) (hg : g.IsHomogeneous d)
    (hN : e*d+1 ≤ N)
    [Algebra K (embeddedA X m a)] [Algebra (embeddedA X m a) K]
    [IsScalarTower K (embeddedA X m a) K] [SMulCommClass (embeddedA X m a) K K]
    (scalar : K →+* Chart (K:=K) a)
    (hscalar : (actualChartMap X m a).comp scalar = algebraMap K (embeddedA X m a))
    (hambient : Function.Surjective
      (MvPolynomial.eval₂Hom scalar (fun b : σ => frac (K:=K) a 1
        (MvPolynomial.X b) (isHomogeneous_X K b))))
    (hnz : algebraMap (embeddedA X m a) K (actualFrac X m a d g hg) ≠ 0)
    (v₀ : K) (φ : Tangent (K:=K) (A:=embeddedA X m a) →ₗ[K] K) :
    let s : σ → embeddedA X m a := fun b => actualFrac X m a N (padded g d e N a b)
      (padded_homogeneous g d e N a b hg hN)
    ∃ (c₀ : K) (c : σ → K),
      c₀ * algebraMap (embeddedA X m a) K (s a) +
        ∑ b,c b*algebraMap (embeddedA X m a) K (s b) = v₀ ∧
      ∀ D : Tangent (K:=K) (A:=embeddedA X m a),
        φ D = c₀*D (s a) + ∑ b,c b*D (s b) := by
  dsimp only
  let z : σ → embeddedA X m a := fun b => actualFrac X m a 1 (MvPolynomial.X b) (isHomogeneous_X K b)
  let u : embeddedA X m a := (actualFrac X m a d g hg)^e
  have hu : algebraMap (embeddedA X m a) K u ≠ 0 := by
    dsimp [u]
    rw [map_pow]
    exact pow_ne_zero _ hnz
  obtain ⟨c₀,c,hv,hφ⟩ := unit_weighted_full_jets z
    (actual_ratios_generate X m a scalar hscalar hambient) u hu v₀ φ
  have hpad : ∀ b : σ, actualFrac X m a N (padded g d e N a b)
      (padded_homogeneous g d e N a b hg hN) = u * z b := by
    intro b
    exact actual_padded_chart X m g d e N a b hg hN
  have hza : z a = 1 := actualFrac_axis_one X m a
  refine ⟨c₀,c,?_,?_⟩
  · simp_rw [hpad]
    rw [hza, mul_one]
    exact hv
  · intro D
    simp_rw [hpad]
    rw [hza, mul_one]
    exact hφ D

end GSTNativeEmbeddedProjectiveJets

#print axioms GSTNativeEmbeddedProjectiveJets.actualChartMap_surjective
#print axioms GSTNativeEmbeddedProjectiveJets.actual_ratios_generate
#print axioms GSTNativeEmbeddedProjectiveJets.actual_padded_sections_full_jets
