import GSTNativeNormalizedGenerator

/-! Assemble a truly finite fixed perturbation bank from actual homogeneous
equations of the finite union of selected original-X prime closures. -/
noncomputable section
namespace GSTNativeGeometricPerturbBank
open CategoryTheory AlgebraicGeometry MvPolynomial Set
open GSTNativeGlobalPerturbBank GSTNativeNormalizedGenerator
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {σ K : Type u} [Field K] [Fintype σ] [DecidableEq σ]

structure GeometricBank (X : Scheme.{u})
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) (B : Finset X) where
  equations : Finset (MvPolynomial σ K)
  d : ↥equations → ℕ
  homogeneous : ∀ i : ↥equations, (i : MvPolynomial σ K).IsHomogeneous (d i)
  vanishes : ∀ x ∈ (⋃ b ∈ B, closure ({b} : Set X)),
    ∀ i : ↥equations, (i : MvPolynomial σ K) ∈ (m x).asHomogeneousIdeal
  separates : ∀ x ∉ (⋃ b ∈ B, closure ({b} : Set X)),
    ∃ i : ↥equations, (i : MvPolynomial σ K) ∉ (m x).asHomogeneousIdeal

attribute [local instance] Classical.decEq

theorem exists_geometric_bank (X : Scheme.{u})
    (m : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion m]
    (B : Finset X) : Nonempty (GeometricBank X m B) := by
  obtain ⟨s,hs,_,hv,hsep⟩ :=
    GSTNativeProjectiveBankGenerators.actual_scheme_finite_bank_generators X m B
  have hs' : ∀ i : ↥s, ∃ d : ℕ, (i : MvPolynomial σ K).IsHomogeneous d :=
    fun i => hs i i.2
  choose d hd using hs'
  exact ⟨⟨s,d,hd,fun x hx i => hv x hx i i.2,fun x hx => by
    obtain ⟨i,hi,hnot⟩ := hsep x hx
    exact ⟨⟨i,hi⟩,hnot⟩⟩⟩

variable {X : Scheme.{u}} {m : X ⟶ Proj (grade (σ:=σ) (K:=K))}
  {B : Finset X}
def GeometricBank.g (G : GeometricBank X m B) (i : ↥G.equations) : MvPolynomial σ K := i

open GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil in
/-- Every parameter of the fixed bank preserves fourth-order jets at every
point of the actual selected closed union in any genuine linear axis chart. -/
theorem GeometricBank.preserve {e : X ⟶ Proj (GSTNativeGlobalPerturbBank.grade (σ:=σ) (K:=K))} (G : GeometricBank X e B) (N : ℕ)
    (hN : ∀ i, 4*G.d i+1 ≤ N)
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X e a))
    (x : X) (hx : x ∈ embeddedU X e a)
    (hB : x ∈ (⋃ b ∈ B, closure ({b} : Set X)))
    (t : BankIdx (I:=↥G.equations) (σ:=σ) → K) :
    let P := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
    algebraMap (embeddedA X e a) (Localization.AtPrime P)
      (actualFrac X e a ha N (perturb G.g G.d N t)
        (perturb_homogeneous G.g G.d N G.homogeneous hN t)) ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime P))^4 := by
  dsimp only
  exact actual_perturb_mem_fourth X e a ha _ _ G.g G.d N G.homogeneous hN
    (fun i => actual_frac_local_mem_maximal X e a ha hU x hx (G.d i) (G.g i)
      (G.homogeneous i) (G.vanishes x hB i)) t

open GSTNativeEmbeddedProjectiveJets GSTNativeAffineDerivationJets in
/-- Off-bank full actual value/tangent jets. The field-evaluation ring map
is explicitly tied to the genuine K-valued scheme point. -/
theorem GeometricBank.off_bank_full_jets [IsClosedImmersion m]
    (G : GeometricBank X m B) (N : ℕ) (hN : ∀ i, 4*G.d i+1 ≤ N)
    (a : σ) (p : Spec (.of K) ⟶ X)
    (hx : p (IsLocalRing.closedPoint K) ∈ embeddedU X m a)
    (hB : p (IsLocalRing.closedPoint K) ∉ (⋃ b ∈ B, closure ({b} : Set X)))
    [Algebra K (embeddedA X m a)] [Algebra (embeddedA X m a) K]
    [IsScalarTower K (embeddedA X m a) K] [SMulCommClass (embeddedA X m a) K K]
    (hscalar : (actualChartMap X m a).comp (GSTNativeProjectiveChartGeneration.chartScalar a) =
      algebraMap K (embeddedA X m a))
    (hEval : algebraMap (embeddedA X m a) K = rationalEval p (embeddedU X m a) hx)
    (v : K) (φ : Tangent (K:=K) (A:=embeddedA X m a) →ₗ[K] K) :
    let s : BankIdx (I:=↥G.equations) (σ:=σ) → embeddedA X m a := fun j =>
      actualFrac X m a N (sectionAt G.g G.d N j)
        (sectionAt_homogeneous G.g G.d N G.homogeneous hN j)
    ∃ t : BankIdx (I:=↥G.equations) (σ:=σ) → K,
      (∑ j, t j * algebraMap (embeddedA X m a) K (s j)) = v ∧
      ∀ D : Tangent (K:=K) (A:=embeddedA X m a), φ D = ∑ j, t j * D (s j) := by
  obtain ⟨i,hi⟩ := G.separates _ hB
  apply actual_global_bank_full_jets X m a G.g G.d N G.homogeneous hN hscalar i
  rw [hEval]
  exact rational_actual_frac_nonzero X m (MvPolynomial.X a) (isHomogeneous_X K a)
    p hx (G.d i) (G.g i) (G.homogeneous i) hi

end GSTNativeGeometricPerturbBank
#print axioms GSTNativeGeometricPerturbBank.exists_geometric_bank
#print axioms GSTNativeGeometricPerturbBank.GeometricBank.preserve
#print axioms GSTNativeGeometricPerturbBank.GeometricBank.off_bank_full_jets
