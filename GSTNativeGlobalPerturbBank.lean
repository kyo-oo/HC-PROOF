import GSTNativeEmbeddedProjectiveJets
import GSTNativeEmbeddedLinearAxisPencil
import GSTNativeProjectiveChartGeneration
import GSTNativeProjectiveBankGenerators

/-! One finite homogeneous bank of fourth-order perturbations, common to
all chart axes and all sampled pulse levels. Local membership and off-bank
jet control are proved on the genuine homogeneous-localization charts. -/
noncomputable section
namespace GSTNativeGlobalPerturbBank
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K I : Type u} [Field K] [Fintype σ] [DecidableEq σ]
  [Fintype I] [DecidableEq I]

abbrev grade := MvPolynomial.homogeneousSubmodule σ K
abbrev BankIdx := I × σ × σ

def sectionAt (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (i : BankIdx (I:=I) (σ:=σ)) :=
  GSTNativeProjectiveJetPadding.padded (g i.1) (d i.1) 4 N i.2.1 i.2.2

theorem sectionAt_homogeneous (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hN : ∀ i, 4*d i+1 ≤ N)
    (i : BankIdx (I:=I) (σ:=σ)) :
    (sectionAt g d N i).IsHomogeneous N :=
  GSTNativeProjectiveJetPadding.padded_homogeneous _ _ _ _ _ _ (hg i.1) (hN i.1)

def perturb (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (t : BankIdx (I:=I) (σ:=σ) → K) :=
  ∑ i, C (t i) * sectionAt g d N i

theorem perturb_homogeneous (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hN : ∀ i, 4*d i+1 ≤ N)
    (t : BankIdx (I:=I) (σ:=σ) → K) :
    (perturb g d N t).IsHomogeneous N := by
  unfold perturb
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  simpa using (isHomogeneous_C σ (t i)).mul (sectionAt_homogeneous g d N hg hN i)

theorem exists_common_degree (d : I → ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i, 4*d i+1 ≤ N := by
  refine ⟨Finset.univ.sup (fun i => 4*d i+1), ?_⟩
  intro N hN i
  exact (Finset.le_sup (f:=fun i => 4*d i+1) (Finset.mem_univ i)).trans hN

/-- A fourth-power padded homogeneous section is fourth-order along
every bank prime, irrespective of its choice of padding axis. -/
theorem sectionAt_mem_fourth {R : Type*} [CommRing R]
    (ρ : MvPolynomial σ K →+* R) (J : Ideal R)
    (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (h : ∀ i, ρ (g i) ∈ J) (i : BankIdx (I:=I) (σ:=σ)) :
    ρ (sectionAt g d N i) ∈ J^4 := by
  simp only [sectionAt, GSTNativeProjectiveJetPadding.padded, map_mul, map_pow]
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_right
  exact Ideal.pow_mem_pow (h i.1) 4

/-- Every linear combination of the whole bank preserves the fourth-order
jets, including coefficients chosen independently of the sampled levels. -/
theorem perturb_mem_fourth {R : Type*} [CommRing R]
    (ρ : MvPolynomial σ K →+* R) (J : Ideal R)
    (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (h : ∀ i, ρ (g i) ∈ J) (t : BankIdx (I:=I) (σ:=σ) → K) :
    ρ (perturb g d N t) ∈ J^4 := by
  rw [perturb,map_sum]
  apply Ideal.sum_mem
  intro i hi
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (sectionAt_mem_fourth ρ J g d N h i)

open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil in
/-- Instantiation at genuine original-X chart localizations. The
normalized generator membership is the only local support input. -/
theorem actual_perturb_mem_fourth (X : Scheme.{u})
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    {R : Type u} [CommRing R]
    (L : embeddedA X m a →+* R) (J : Ideal R)
    (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hN : ∀ i, 4*d i+1 ≤ N)
    (h : ∀ i, L (actualFrac X m a ha (d i) (g i) (hg i)) ∈ J)
    (t : BankIdx (I:=I) (σ:=σ) → K) :
    L (actualFrac X m a ha N (perturb g d N t) (perturb_homogeneous g d N hg hN t)) ∈ J^4 := by
  let ρ := L.comp ((actualChartMap X m a ha).comp (chartEval a ha))
  have hp : ρ (perturb g d N t) =
      L (actualFrac X m a ha N (perturb g d N t) (perturb_homogeneous g d N hg hN t)) := by
    simp only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha N _ (perturb_homogeneous g d N hg hN t)]
  rw [← hp]
  apply perturb_mem_fourth ρ J g d N _ t
  intro i
  simpa only [ρ,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha (d i) (g i) (hg i)] using h i

open GSTNativeProjectiveJetPadding GSTNativeEmbeddedProjectiveJets GSTNativeAffineDerivationJets in
/-- A single fixed bank, indexed by generator and two padding axes, spans
all genuine value and tangent jets at any off-bank point in a standard chart.
Only one generator with nonzero value is needed at this point, but the bank
is chosen before the point. -/
theorem actual_global_bank_full_jets
    (X : Scheme.{u}) (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
    (a : σ) (g : I → MvPolynomial σ K) (d : I → ℕ) (N : ℕ)
    (hg : ∀ i, (g i).IsHomogeneous (d i)) (hN : ∀ i, 4*d i+1 ≤ N)
    [Algebra K (embeddedA X m a)] [Algebra (embeddedA X m a) K]
    [IsScalarTower K (embeddedA X m a) K] [SMulCommClass (embeddedA X m a) K K]
    (hscalar : (actualChartMap X m a).comp (GSTNativeProjectiveChartGeneration.chartScalar a) =
      algebraMap K (embeddedA X m a))
    (i : I) (hnz : algebraMap (embeddedA X m a) K (actualFrac X m a (d i) (g i) (hg i)) ≠ 0)
    (v : K) (φ : Tangent (K:=K) (A:=embeddedA X m a) →ₗ[K] K) :
    let s : BankIdx (I:=I) (σ:=σ) → embeddedA X m a := fun j =>
      actualFrac X m a N (sectionAt g d N j) (sectionAt_homogeneous g d N hg hN j)
    ∃ t : BankIdx (I:=I) (σ:=σ) → K,
      (∑ j, t j * algebraMap (embeddedA X m a) K (s j)) = v ∧
      ∀ D : Tangent (K:=K) (A:=embeddedA X m a), φ D = ∑ j, t j * D (s j) := by
  dsimp only
  obtain ⟨c₀,c,hv,hφ⟩ := actual_padded_sections_full_jets X m a (g i) (d i) 4 N
      (hg i) (hN i) (GSTNativeProjectiveChartGeneration.chartScalar a) hscalar
      (GSTNativeProjectiveChartGeneration.chartEval_surjective a) hnz v φ
  let e : σ → K := fun b => c b + if b = a then c₀ else 0
  let t : BankIdx (I:=I) (σ:=σ) → K := fun j =>
      if j.1 = i ∧ j.2.1 = a then e j.2.2 else 0
  have hsum (w : BankIdx (I:=I) (σ:=σ) → K) :
      (∑ j, t j * w j) = c₀*w (i,a,a) + ∑ b,c b*w (i,a,b) := by
    simp only [t,Fintype.sum_prod_type,ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,
      Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp only [e,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    ring
  refine ⟨t, ?_, ?_⟩
  · rw [hsum]
    exact hv
  · intro D
    rw [hsum]
    exact hφ D

end GSTNativeGlobalPerturbBank

#print axioms GSTNativeGlobalPerturbBank.actual_perturb_mem_fourth
#print axioms GSTNativeGlobalPerturbBank.actual_global_bank_full_jets
