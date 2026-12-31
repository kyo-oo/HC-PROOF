import GSTNativeGlobalSharpCut
import GSTNativeIncidenceBranchPulse
import GSTNativeContactParityBirth

/-! # Actual native cut/contact source law
A true globally situated ordinary cut selects its entire grade-p component
bank independently of a detector. If the independently calibrated integral
singular-chain contacts are odd on one genuine branch, the corresponding
whole native homogeneous Jacobian pulse has the prescribed nonzero read.
The law makes no assertion that such calibrated odd contacts exist for all q. -/
noncomputable section
namespace GSTNativeCutContactSource
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeGlobalOrdinaryCut
open GSTNativeAugmentedAxisCover GSTNativeIncidenceBranchBank
open GSTNativeIncidenceBranchPulse GSTNativeGlobalPencilEncoder
open GSTNativeContactParityBirth
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
variable {K σ : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{0}} [X.IsSeparated] [IsNoetherian X]
variable {e : X ⟶ Proj (grade (σ:=σ) (K:=K))} [IsClosedImmersion e]
variable {g : X ⟶ Spec (.of K)} [Smooth g]
variable {C : Type}

theorem actual_cut_contact_source [IsAlgClosed K] [Uncountable K]
    (ell : MvPolynomial σ K) (hell : ell.IsHomogeneous 1)
    (N p : ℕ) (hp : 0 < p) (F : Fin p → MvPolynomial σ K)
    (hF : ∀ i,(F i).IsHomogeneous N)
    (q : AlgebraicCycle X ℚ →+ ℚ)
    (hover : e ≫ GSTNativeProjectiveScalar.projectiveBase = g) :
    let I := ordinaryCut e (axes ell) (axes_homogeneous ell hell) N F hF
    let S := branchBank I I p
    ∀ R : BranchContactReceipt (C:=C) S p q,
      (∃ b : S, parity R.receipt.contacts R.receipt.label R.receipt.weight b ≠ 0) →
      ∃ x ∈ branchSet I I p, WholeUnitPulse (e:=e) (g:=g) x p ∧
        q (Function.locallyFinsuppWithin.single x (1 : ℚ)) ≠ 0 := by
  dsimp only
  intro R hodd
  obtain ⟨x,hx,hgrade,hq⟩ := BranchContactReceipt.actual_atom_hit _ R hodd
  have hbranch := (mem_branchBank _ _ p x).mp hx
  exact ⟨x,hbranch,incidence_branch_whole_pulse _ _ p hp x hbranch hover,hq⟩

#print axioms actual_cut_contact_source
end GSTNativeCutContactSource
