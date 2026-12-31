import GSTNativeFiniteLocalRelativeFill
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift
open GSTNativeSafeRelativePrismFill GSTNativeSafeEndpointAvoidance GSTNativeExactSafeBankLift
open GSTNativeFiniteEndpointBank GSTNativePLSimplicialCylinder GSTNativePLInterpolation GSTNativeFiniteLocalRelativeFill
noncomputable section
namespace GSTNativeFiniteLocalZeroFill
variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {m:ℕ}

theorem finite_zero_fill (V:Set (T×(Fin m→ℝ))) (hm:0<m)
    (B:Finset ((contained V).toFunctor _⦋0⦌))
    (hB:∀ x∈B,Fits V x)
    (c:TCh V 0) (hc:c∈Submodule.span ℚ (gen (contained V).toFunctor 0 '' (B:Set _))) :
    ∃ b:TCh V 1,∃ l:TCh (complement V) 0,
      c=(TD V 0).hom b+(TI (show complement V⊆V from fun _ h=>h.1) 0).hom l := by
  classical
  let W := complement V
  have hWV : W⊆V := fun _ h=>h.1
  choose cB rB hrB hsmallB hdoubleB using fun x:{x // x∈B}=>hB x.val x.property
  obtain ⟨ρ,hρ,hmargin⟩ := GSTNativeSafeBallCover.finite_positive_margin rB hrB
  obtain ⟨t,ht,havoid⟩ := normal_bank_avoid (fun x:{x // x∈B} => x.val.val) hm ρ hρ
  let a : T×(Fin m→ℝ) := (0,t)
  have hsB : ∀ x∈B,x.val∈(safe V a).obj (Opposite.op ⦋0⦌) := by
    intro x hx
    let z : {x // x∈B} := ⟨x,hx⟩
    exact ⟨cB z,rB z,lt_of_lt_of_le ht (hmargin z),hsmallB z,hdoubleB z⟩
  obtain ⟨b,hb,hbeq⟩ := lift_selected V a 0 B hsB c hc
  have hend : ∀ x∈selected V a 0 B,∀ w:Delta 0,lin (read x.val) w+a∈W := by
    intro x hx w
    have hxB : (start V a).app (Opposite.op ⦋0⦌) x∈B := hx
    let z : {x // x∈B} := ⟨_,hxB⟩
    constructor
    · have h := ((finish V a).app (Opposite.op ⦋0⦌) x).property w
      rwa [finish_read V a x w] at h
    · exact havoid z w
  obtain ⟨l,hl⟩ := endpoint_on_bank hWV a 0 (selected V a 0 B) hend b hb
  refine ⟨(P V a 0).hom b,l,?_⟩
  rw [←hbeq]
  exact safe_relative_fill_zero hWV a b l hl.symm

#print axioms finite_zero_fill
end GSTNativeFiniteLocalZeroFill
