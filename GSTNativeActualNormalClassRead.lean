import GSTNativeFiniteChainCalibration
import GSTNativeTissueIntegration
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! A normal class calibrated by genuine absolute chain periods is
unique. Complementary-type purity has a separate exact receipt: a
perfect block-separated family of actual complementary period reads.
No actual Hodge period comparison or canonical owner map is assumed
from a bare bigrading. -/
noncomputable section
namespace GSTNativeActualNormalClassRead
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeDetectorCyclePairing
open scoped BigOperators

/-- A genuine singular cycle evaluates the actual rational cohomology
quotient in its own degree. -/
def cyclePeriod (X : TopCat) (n : ℕ) (z : cycles X n) :
    singularCohomologyOf X n →ₗ[ℚ] ℚ :=
  detectorAt
    (((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n)).hom)
    (cochainRead X n) (classOfCocycle X n) (classOfCocycle_surj X n)
    (boundary_blind X n) z

@[simp] theorem cyclePeriod_read (X : TopCat) (n : ℕ)
    (z : cycles X n) (φ : cocycles X n) :
    cyclePeriod X n z (classOfCocycle X n φ) = cochainRead X n φ z :=
  detectorAt_read _ _ _ _ _ _ _

/-- Equality of actual singular periods on every actual cycle is
sufficient for equality of absolute classes. No finite dimension
assumption needed and no chosen Hodge direction in the hypotheses. -/
theorem actual_class_eq_of_periods (X : TopCat) (n : ℕ)
    (α β : singularCohomologyOf X n)
    (h : ∀ z : cycles X n, cyclePeriod X n z α = cyclePeriod X n z β) :
    α = β := by
  obtain ⟨φ,rfl⟩ := classOfCocycle_surj X n α
  obtain ⟨ψ,rfl⟩ := classOfCocycle_surj X n β
  have hh : classOfCocycle X n (φ-ψ)=0 := by
    apply closed_blind_is_boundary
    intro z
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    simpa only [cyclePeriod_read] using h z
  rw [map_sub,sub_eq_zero] at hh
  exact hh

/-- Class comparison across a genuine finite tissue bank uses its
actual cycle-representation theorem and actual boundary blindness.
The tissue coordinates need not be algebraic cycles. -/
theorem class_eq_of_tissue_reads (X : TopCat) (n : ℕ)
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (i : A →ₗ[ℚ] (singularChainsOf X).X n)
    (hrep : ∀ z : cycles X n, ∃ a:A, ∃ b:(singularChainsOf X).X (n+1),
      z.val=i a+(singularChainsOf X).d (n+1) n b)
    (φ ψ : cocycles X n)
    (hread : (cochainRead X n φ).comp i = (cochainRead X n ψ).comp i) :
    classOfCocycle X n φ = classOfCocycle X n ψ := by
  apply actual_class_eq_of_periods
  intro z
  rw [cyclePeriod_read,cyclePeriod_read]
  obtain ⟨a,b,hz⟩ := hrep z
  change φ.val.hom z.val = ψ.val.hom z.val
  have hb (θ:cocycles X n) : θ.val.hom ((singularChainsOf X).d (n+1) n b)=0 :=
    GSTNativeFiniteChainCalibration.cocycle_boundary_vanishes X n θ b
  have ha : φ.val.hom (i a)=ψ.val.hom (i a) := LinearMap.congr_fun hread a
  rw [hz,map_add,map_add,hb,hb,ha]

/-- Atomwise genuine periods identify the whole owner packet map, even
when chosen geometric triangulations or cocycles differ. -/
theorem packet_map_eq_of_periods (X : TopCat) (n : ℕ) {A : Type*}
    (cl₁ cl₂ : (A →₀ ℚ) →ₗ[ℚ] singularCohomologyOf X n)
    (h : ∀ a:A, ∀ z:cycles X n,
      cyclePeriod X n z (cl₁ (Finsupp.single a 1)) =
      cyclePeriod X n z (cl₂ (Finsupp.single a 1))) :
    cl₁ = cl₂ := by
  apply Finsupp.lhom_ext'
  intro a
  ext q
  simp only [LinearMap.comp_apply,Finsupp.lsingle_apply]
  rw [← Finsupp.smul_single_one,map_smul,map_smul,
    actual_class_eq_of_periods X n _ _ (h a)]

section TangentDegree
variable {K E F V W : Type*} [Field K]
  [AddCommGroup E] [Module K E] [Module.Finite K E]
  [AddCommGroup F] [Module K F] [Module.Finite K F]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The restriction of any alternating form of degree larger than the
actual tangent dimension is zero. This is used separately on the
complex tangent and its conjugate tangent. -/
theorem excessive_tangent_degree_zero
    {a : ℕ} (ω : V [⋀^Fin a]→ₗ[K] K) (f : E →ₗ[K] V)
    (v : Fin a → E) (ha : Module.finrank K E < a) :
    ω (fun i => f (v i)) = 0 := by
  change (ω.compLinearMap f) v = 0
  apply AlternatingMap.map_linearDependent
  intro h
  have hh := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  exact (not_le_of_gt ha) hh

/-- Every summand of the pullback of a mixed-type top form vanishes
when its type is not (k,k), where k is the actual complex tangent
dimension and the conjugate tangent has that same dimension. -/
theorem off_type_tangent_product_zero
    {a b : ℕ} (ω : V [⋀^Fin a]→ₗ[K] K) (η : W [⋀^Fin b]→ₗ[K] K)
    (f : E →ₗ[K] V) (g : F →ₗ[K] W)
    (v : Fin a → E) (w : Fin b → F)
    (hconj : Module.finrank K F = Module.finrank K E)
    (htop : a+b=2*Module.finrank K E) (hoff : a≠Module.finrank K E) :
    ω (fun i => f (v i)) * η (fun i => g (w i)) = 0 := by
  by_cases ha : Module.finrank K E < a
  · rw [excessive_tangent_degree_zero ω f v ha,zero_mul]
  · have hb : Module.finrank K F < b := by omega
    rw [excessive_tangent_degree_zero η g w hb,mul_zero]

end TangentDegree

section TypeTest
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype I] [DecidableEq I]

/-- All complementary reads vanish on other genuine blocks; the
diagonal family must independently separate its block. This suffices
to infer the target block from the actual period vanishings. -/
theorem type_of_complementary_periods
    (P : I → V →ₗ[K] V) (test : I → J → V →ₗ[K] K)
    (hdec : ∀ v:V, (∑ i, P i v)=v)
    (hoff : ∀ i j, i≠j → ∀ t v, test j t (P i v)=0)
    (hsep : ∀ i v, (∀ t, test i t (P i v)=0) → P i v=0)
    (i₀:I) (v:V) :
    (∀ j, j≠i₀ → ∀ t, test j t v=0) ↔ v=P i₀ v := by
  constructor
  · intro h
    have hz : ∀ j, j≠i₀ → P j v=0 := by
      intro j hj
      apply hsep j v
      intro t
      have hq : test j t v = test j t (P j v) := by
        calc
          test j t v = ∑ i, test j t (P i v) := by
            rw [← map_sum, hdec]
          _ = test j t (P j v) := Finset.sum_eq_single j
            (fun i _ hi => hoff i j hi t v)
            (fun hnot => (hnot (Finset.mem_univ j)).elim)
      exact hq.symm.trans (h j hj t)
    calc
      v = ∑ j, P j v := (hdec v).symm
      _ = P i₀ v := Finset.sum_eq_single i₀
        (fun i _ hi => hz i hi) (fun hnot => (hnot (Finset.mem_univ i₀)).elim)
  · intro hv j hj t
    have he := hoff i₀ j (Ne.symm hj) t v
    rwa [←hv] at he

/-- Global period separation and degree/type orthogonality pay
the block separation in the preceding theorem. Thus the missing
geometric comparison is only the actual global period pairing, not
another Hodge algebraicity premise. -/
theorem type_of_total_complementary_periods
    (P : I → V →ₗ[K] V) (test : I → J → V →ₗ[K] K)
    (hdec : ∀ v:V, (∑ i, P i v)=v)
    (hoff : ∀ i j, i≠j → ∀ t v, test j t (P i v)=0)
    (htotal : ∀ v:V, (∀ i t, test i t v=0) → v=0)
    (i₀:I) (v:V) :
    (∀ j, j≠i₀ → ∀ t, test j t v=0) ↔ v=P i₀ v := by
  apply type_of_complementary_periods P test hdec hoff
  intro i v' hdiag
  apply htotal
  intro j t
  by_cases h : i=j
  · subst j
    exact hdiag t
  · exact hoff i j h t v'

end TypeTest

#print axioms excessive_tangent_degree_zero
#print axioms off_type_tangent_product_zero
#print axioms actual_class_eq_of_periods
#print axioms class_eq_of_tissue_reads
#print axioms packet_map_eq_of_periods
#print axioms type_of_complementary_periods
#print axioms type_of_total_complementary_periods
end GSTNativeActualNormalClassRead
