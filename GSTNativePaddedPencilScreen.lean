import GSTNativeScreenedPencilEncoder
import GSTNativePointRankScreen

/-! A single transcendental parameter bank screens the actual global
Jacobian sheaves at all sampled pencil levels. The residual proof obligation
is a local full-rank affine jet matrix over the genuine point field. This
does not assume global screening or any prescribed Hodge-class read. -/

noncomputable section
namespace GSTNativePaddedPencilScreen
open AlgebraicGeometry CategoryTheory Cardinal Algebra
open GSTNativeScreenedPencilEncoder GSTNativePointRankScreen
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq

variable {σ K k : Type} [Field K] [CharZero K] [Infinite K] [Fintype σ]
  [Field k] [Algebra k K]
variable {X : Scheme.{0}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))}
  [IsClosedImmersion e]
variable {f : X ⟶ Spec (.of K)} [Smooth f]
variable {S : Finset X} {c : S → K}

abbrev ParamIndex (P : PaddedBankPencil e f S c) :=
  GSTNativeGlobalPerturbBank.BankIdx (I:=P.generators) (σ:=σ)

abbrev numParams (P : PaddedBankPencil e f S c) := Fintype.card (ParamIndex P)

def paramEquiv (P : PaddedBankPencil e f S c) : ParamIndex P ≃ Fin (numParams P) :=
  Fintype.equivFin _

def paramsOfFin (P : PaddedBankPencil e f S c) (t : Fin (numParams P) → K) :
    P.Params := fun j => t (paramEquiv P j)

def finOfParams (P : PaddedBankPencil e f S c) (t : P.Params) :
    Fin (numParams P) → K := fun j => t ((paramEquiv P).symm j)

@[simp] theorem paramsOfFin_finOfParams (P : PaddedBankPencil e f S c) (t : P.Params) :
    paramsOfFin P (finOfParams P t) = t := by
  funext j
  simp [paramsOfFin,finOfParams]

@[simp] theorem finOfParams_paramsOfFin (P : PaddedBankPencil e f S c)
    (t : Fin (numParams P) → K) :
    finOfParams P (paramsOfFin P t) = t := by
  funext j
  simp [paramsOfFin,finOfParams]

abbrev BankClosure (S : Finset X) : Set X := ⋃ w ∈ S, closure ({w} : Set X)

theorem isClosed_bankClosure (S : Finset X) : IsClosed (BankClosure S) :=
  isClosed_biUnion_finset (fun _ _ => isClosed_closure)

/-- The exact local matrix statement needed by the simultaneous screen.
At a genuine off-bank K-point, a field containing the model point data has
transcendence degree at most its tangent rank n, and a support hit forces
n+1 independent affine equations on the same global parameter bank. -/
def PointMatrices (P : PaddedBankPencil e f S c) (t₀ : K) : Prop :=
  ∀ (p : Spec (.of K) ⟶ X), p ≫ f = 𝟙 _ →
    p (IsLocalRing.closedPoint K) ∉ BankClosure S →
    ∀ s : K, s ∈ Set.insert t₀ (Set.range c) →
      ∃ (F : IntermediateField k K) (n : ℕ),
        trdeg k F ≤ (n : Cardinal) ∧
        ∃ (W : Matrix (Fin (n+1)) (Fin (numParams P)) F) (b : Fin (n+1) → F),
          Function.Surjective (W.map F.val).mulVec ∧
          ∀ t : Fin (numParams P) → K,
            p (IsLocalRing.closedPoint K) ∈ (P.pulse (paramsOfFin P t) s).support →
              ∀ i, (∑ j, (W i j : K) * t j) = (b i : K)

/-- The same polynomial perturbation works at every sampled level, with no
separate choice of parameters at different points or levels. -/
theorem exists_screened_of_pointMatrices [Countable k] [IsAlgClosed K] [Uncountable K]
    (P : PaddedBankPencil e f S c) (t₀ : K) (hjet : PointMatrices (k:=k) P t₀) :
    ∃ θ : P.Params, AlgebraicIndependent k (finOfParams P θ) ∧ P.Screened θ t₀ := by
  let J : {s : K // s ∈ Set.insert t₀ (Set.range c)} →
      (Fin (numParams P) → K) → Set X :=
    fun s t => ((P.pulse (paramsOfFin P t) s.val).support : Set X)
  have hJ : ∀ s t, IsClosed (J s t) := fun s t => (P.pulse (paramsOfFin P t) s.val).support.isClosed
  obtain ⟨t,ht,hS⟩ := simultaneous_residue_point_screen (k:=k) f
      (numParams P) (BankClosure S) (isClosed_bankClosure S) J hJ
      (fun p hp hb s => hjet p hp hb s.val s.property)
  refine ⟨paramsOfFin P t, ?_, ?_⟩
  · simpa using ht
  · intro s hs
    exact hS ⟨s,hs⟩

#print axioms exists_screened_of_pointMatrices
end GSTNativePaddedPencilScreen
