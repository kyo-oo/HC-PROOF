import GSTNativeScreenedPencilEncoder
import Mathlib.RingTheory.KrullDimension.Zero

/-! An endpoint audit of the actual original-X pulse encoder. A screened
pencil has exactly the union of bank closures as closed support; the
generic-point endpoint cannot use a length-two jump on a reduced scheme. -/
noncomputable section
namespace GSTNativePencilEndpointAudit
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativePulseCycleAssembly GSTNativeScreenedPencilEncoder
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {X : Scheme.{u}}

/-- Nonzero actual stalk lengths force the entire closure of the point
into the actual closed support. -/
theorem closure_mem_support_of_nonzero_length
    (I : X.IdealSheafData) (x : X) (h : stalkLength I x ≠ 0) :
    closure ({x} : Set X) ⊆ (I.support : Set X) := by
  have hx : x ∈ I.support := by
    by_contra hn
    exact h (stalkLength_off_support I x hn)
  apply closure_minimal _ I.support.isClosed
  exact Set.singleton_subset_iff.mpr (show x ∈ (I.support : Set X) from hx)

variable {σ K : Type u} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))}
  [IsClosedImmersion e]
variable {f : X ⟶ Spec (.of K)} [Smooth f]
variable {S : Finset X} {c : S → K}

/-- A sampled screened pulse's geometric support equals the entire prescribed
union of irreducible bank closures, not merely a subset. This holds for an
empty bank as well, and makes no equal-component-dimension assumption. -/
theorem screened_support_eq
    (P : PaddedBankPencil e f S c) (θ : P.Params) (t₀ t : K)
    (hscreen : P.Screened θ t₀) (ht : t ∈ Set.insert t₀ (Set.range c)) :
    ((P.pulse θ t).support : Set X) = ⋃ w ∈ S, closure ({w} : Set X) := by
  apply Set.Subset.antisymm (hscreen t ht)
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨w,hw,hx⟩ := hx
  apply closure_mem_support_of_nonzero_length (P.pulse θ t) w _ hx
  rw [P.stalk_weights θ t ⟨w,hw⟩]
  split <;> simp

/-- At a coheight-zero point of a reduced actual scheme, every genuine ideal
sheaf has stalk quotient length zero or one. No Jacobian construction can
produce a length-two generic jump there. -/
theorem reduced_grade_zero_length (I : X.IdealSheafData) [IsReduced X]
    (x : X) (hx : Order.coheight x = 0) :
    stalkLength I x = 0 ∨ stalkLength I x = 1 := by
  let R := X.presheaf.stalk x
  let J := stalkIdeal I x
  have hd : ringKrullDim R = 0 := by
    rw [ringKrullDim_stalk_eq_coheight x,hx]
    rfl
  letI : Ring.KrullDimLE 0 R := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
  have hfield : IsField R := Ring.KrullDimLE.isField_of_isReduced
  have hmax : IsLocalRing.maximalIdeal R = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
  change Module.length R (R ⧸ J) = 0 ∨ Module.length R (R ⧸ J) = 1
  by_cases hJ : J = ⊤
  · left
    rw [hJ]
    exact Module.length_eq_zero
  · right
    have hJ' : J = IsLocalRing.maximalIdeal R := by
      apply le_antisymm (IsLocalRing.le_maximalIdeal hJ)
      rw [hmax]
      exact bot_le
    rw [hJ']
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R,inferInstance,⟨LinearEquiv.refl R _⟩⟩

/-- The positive-codimension hypothesis on a weighted length-two bank is
genuine, not a missing convenience: the same record is impossible if a
bank has even a single grade-zero point on a reduced scheme. -/
theorem padded_bank_no_grade_zero [IsReduced X]
    (P : PaddedBankPencil e f S c) (b : S)
    (hb : Order.coheight (b : X) = 0) : False := by
  let θ : P.Params := fun _ => 0
  have h := reduced_grade_zero_length (P.pulse θ (c b)) b hb
  rw [P.stalk_weights θ (c b) b,if_pos rfl] at h
  norm_num at h

#print axioms screened_support_eq
#print axioms reduced_grade_zero_length
#print axioms padded_bank_no_grade_zero
end GSTNativePencilEndpointAudit
