import GSTNativePencilCoefficientModel
import GSTNativePaddedPencilScreen
import GSTNativeModelJetCertificate
import GSTNativeActualOffBankJets
import GSTNativeActualPencilEquations

/-! Actual local full-rank matrix certificates for the single finite
coefficient model of the genuine global padded bank pencil. -/
noncomputable section
namespace GSTNativePencilPointMatrices
open AlgebraicGeometry CategoryTheory MvPolynomial Cardinal Algebra
open GSTNativeScreenedPencilEncoder GSTNativeAugmentedAxisCover
open GSTNativeLinearAxisJacobianSheaf GSTNativeJacobianSmoothGlue
open GSTNativePencilCoefficientModel GSTNativePaddedPencilScreen
open GSTNativeModelJetCertificate GSTNativeActualOffBankJets
open GSTNativeActualPencilEquations GSTNativeGlobalPerturbBank
open GSTNativeGeometricPerturbBank GSTNativeAffineDerivationJets
open GSTNativeProjectiveScalar GSTNativeActualPointScalar
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {σ K : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]
variable {S : Finset X} {c : S → K}

theorem standard_section_exact (P : PaddedBankPencil e g S c) (t₀ : K) (a : σ)
    (j : BankIdx (I:=P.generators) (σ:=σ)) :
    pencilSections g P t₀ (some a) (Sum.inr j) =
      GSTNativeEmbeddedProjectiveJets.actualFrac X e a P.N
        (sectionAt (fun i : P.generators => (i : MvPolynomial σ K)) P.degrees P.N j)
        (sectionAt_homogeneous _ _ _ P.homogeneous P.large j) := by
  rfl

set_option maxHeartbeats 500000 in
theorem actual_pointMatrices_of_model (P : PaddedBankPencil e g S c) (t₀ : K)
    (hover : e ≫ projectiveBase = g) :
    let U := chart e (axes P.ell) (axes_homogeneous P.ell P.hell)
    letI : ∀ i, Algebra K Γ(X,(U i).1) := fun i => sectionAlgebra (baseScalar g) (U i).1
    ∀ M : SectionModel (E:=K) (pencilSections g P t₀),
      PointMatrices (k:=M.field) P t₀ := by
  classical
  dsimp only
  let U := chart e (axes P.ell) (axes_homogeneous P.ell P.hell)
  letI : ∀ i, Algebra K Γ(X,(U i).1) := fun i => sectionAlgebra (baseScalar g) (U i).1
  intro M p hp hb s hs
  obtain ⟨a,ha⟩ := actual_standard_axis_exists e (p (IsLocalRing.closedPoint K))
  let i : Option σ := some a
  have hx : p (IsLocalRing.closedPoint K) ∈ (U i).1 := ha
  let ev := pointAlgHom g p hp (U i) hx
  letI : Algebra Γ(X,(U i).1) K := ev.toRingHom.toAlgebra
  letI : IsScalarTower K Γ(X,(U i).1) K :=
    IsScalarTower.of_algebraMap_eq fun k => (ev.commutes k).symm
  have hsample : ∃ b : Option S, sample c t₀ b = s := by
    rcases hs with h | ⟨b,hb⟩
    · exact ⟨none,h.symm⟩
    · exact ⟨some b,hb⟩
  obtain ⟨b,rfl⟩ := hsample
  let jbank : Fin (numParams P) → PencilIndex g P := fun j => Sum.inr ((paramEquiv P).symm j)
  let jsample : PencilIndex g P := Sum.inl b
  let B : GeometricBank X e S := ⟨P.generators,P.degrees,P.homogeneous,P.vanishing,P.offBank⟩
  have hjets : ∀ (v : K) (φ : Tangent (K:=K) (A:=Γ(X,(U i).1)) →ₗ[K] K),
      ∃ t : Fin (numParams P) → K,
        (∑ j, t j * algebraMap Γ(X,(U i).1) K (pencilSections g P t₀ i (jbank j))) = v ∧
        ∀ d, φ d = ∑ j, t j * d (pencilSections g P t₀ i (jbank j)) := by
    intro v φ
    obtain ⟨t,ht,hd⟩ := actual_off_bank_full_jets B P.N P.large g hover a p hp ha hb v φ
    refine ⟨finOfParams P t, ?_, ?_⟩
    · rw [← (paramEquiv P).sum_comp]
      simp only [finOfParams,jbank,Equiv.symm_apply_apply]
      have heval : algebraMap Γ(X,(U i).1) K = ev.toRingHom := rfl
      rw [heval]
      simp_rw [i,standard_section_exact]
      exact ht
    · intro d
      rw [← (paramEquiv P).sum_comp]
      simp only [finOfParams,jbank,Equiv.symm_apply_apply]
      simp_rw [i,standard_section_exact]
      exact hd d
  have hjets' : ∀ (v : K) (φ : Tangent (K:=K) (A:=Γ(X,(U i).1)) →ₗ[K] K),
      ∃ t : Fin (numParams P) → K,
        (∑ j, t j * algebraMap Γ(X,(U i).1) K (MvPolynomial.aeval (M.P i).val (M.r i (jbank j)))) = v ∧
        ∀ d, φ d = ∑ j, t j * d (MvPolynomial.aeval (M.P i).val (M.r i (jbank j))) := by
    simpa only [M.repr] using hjets
  obtain ⟨F,n,hn,W,rhs,hW,hcert⟩ :=
    common_bank_point_jet_certificate M.P M.r ∅ i jbank jsample hjets'
  refine ⟨F,n,hn,W,rhs,hW,?_⟩
  intro t ht
  let Q : ParamIndex P → MvPolynomial σ K := fun j =>
    sampledPolynomial g P t₀ (Sum.inr j)
  let F₀ := sampledPolynomial g P t₀ jsample
  have hQ : ∀ j, (Q j).IsHomogeneous P.N := fun j =>
    sampledPolynomial_hom g P t₀ (Sum.inr j)
  have hF₀ : F₀.IsHomogeneous P.N := sampledPolynomial_hom g P t₀ jsample
  have hsupp := (support_iff_pencil_equations e (axes P.ell)
    (axes_homogeneous P.ell P.hell) g hover i F₀ hF₀ Q hQ p hp hx (paramsOfFin P t)).mp ht
  apply hcert t
  · simp_rw [M.repr]
    rw [← (paramEquiv P).sum_comp]
    simp only [jbank,Equiv.symm_apply_apply]
    have hval := hsupp.1
    change ev (pencilSections g P t₀ i jsample) +
      (∑ j : ParamIndex P, ev (pencilSections g P t₀ i (Sum.inr j)) * t (paramEquiv P j)) = 0
    have hval' : (∑ j : ParamIndex P, ev (pencilSections g P t₀ i (Sum.inr j)) * t (paramEquiv P j)) =
        -ev (pencilSections g P t₀ i jsample) := hval
    rw [hval', add_neg_cancel]
  · simp_rw [M.repr]
    intro d
    rw [← (paramEquiv P).sum_comp]
    simp only [jbank,Equiv.symm_apply_apply]
    have hd := hsupp.2 d
    change d (pencilSections g P t₀ i jsample) +
      (∑ j : ParamIndex P, d (pencilSections g P t₀ i (Sum.inr j)) * t (paramEquiv P j)) = 0
    have hd' : (∑ j : ParamIndex P, d (pencilSections g P t₀ i (Sum.inr j)) * t (paramEquiv P j)) =
        -d (pencilSections g P t₀ i jsample) := hd
    rw [hd', add_neg_cancel]

end GSTNativePencilPointMatrices
#print axioms GSTNativePencilPointMatrices.standard_section_exact
#print axioms GSTNativePencilPointMatrices.actual_pointMatrices_of_model
