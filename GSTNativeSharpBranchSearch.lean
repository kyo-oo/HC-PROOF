import GSTNativeHomogeneousCutGeneration

/-! # Sharp native branch-search domain
Every already-existing genuine positive-grade source can be searched for
among actual p-cut irreducible branches, without requiring an arbitrary
codimension-ideal description or a preselected source read. This exact
geometric search reduction consumes no hypothesis of a Hodge hit. -/
noncomputable section
namespace GSTNativeSharpBranchSearch
open CategoryTheory AlgebraicGeometry MvPolynomial
open GSTNativeHomogeneousCutGeneration GSTNativeEmbeddedLinearAxisPencil
open GSTNativeActualPrimeBank
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {K σ : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
variable (e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
variable (g : X ⟶ Spec (.of K)) [Smooth g]

/-- A branch read is evaluated only at a true grade-p generic point of the
original X. The p homogeneous cuts and branch are free search data. -/
def branchHit (p : ℕ) (q : {x : X // Order.coheight x = p} → ℚ) : Prop :=
  ∃ (N : ℕ) (F : Fin p → MvPolynomial σ K),
    (∀ i, (F i).IsHomogeneous N) ∧
    ∃ x : globalCut e F, x ∈ genericPoints (globalCut e F) ∧
      ∃ hp : Order.coheight (x : X) = p, q ⟨x,hp⟩ ≠ 0

include g in
theorem actual_atom_branch (p : ℕ) (x : X) (hx : Order.coheight x = p) :
    ∃ (N : ℕ) (F : Fin p → MvPolynomial σ K),
      (∀ i, (F i).IsHomogeneous N) ∧
      ∃ hx' : x ∈ globalCut e F,
        (⟨x,hx'⟩ : globalCut e F) ∈ genericPoints (globalCut e F) := by
  obtain ⟨a,ha,hx',N₀,hN₀⟩ := actual_projective_sharp_cut e g x p hx
  obtain ⟨F,hF,hmin,_,_⟩ := hN₀ N₀ le_rfl
  obtain ⟨hm,hg⟩ := chart_minimal_global_generic e a ha N₀ F hF ⟨x,hx'⟩ hmin
  exact ⟨N₀,F,hF,hm,hg⟩

include g in
theorem branchHit_iff_atomHit (p : ℕ)
    (q : {x : X // Order.coheight x = p} → ℚ) :
    branchHit e p q ↔ ∃ x : {x : X // Order.coheight x = p}, q x ≠ 0 := by
  constructor
  · rintro ⟨N,F,hF,x,hgeneric,hp,hq⟩
    exact ⟨⟨x,hp⟩,hq⟩
  · rintro ⟨⟨x,hp⟩,hq⟩
    obtain ⟨N,F,hF,hx,hg⟩ := actual_atom_branch e g p x hp
    exact ⟨N,F,hF,⟨x,hx⟩,hg,hp,hq⟩

#print axioms actual_atom_branch
#print axioms branchHit_iff_atomHit
end GSTNativeSharpBranchSearch
