import GSTNativeExactSafeBankLift
import GSTNativeSafeEndpointAvoidance
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeSafeSimplicialSubcomplex GSTNativeRestrictedPrism
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift
open GSTNativeSafeRelativePrismFill GSTNativeSafeEndpointAvoidance GSTNativeExactSafeBankLift
open GSTNativeFiniteEndpointBank GSTNativePLSimplicialCylinder GSTNativePLInterpolation
noncomputable section
namespace GSTNativeFiniteLocalRelativeFill
variable {T:Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {m:ℕ}
abbrev E (T:Type) (m:ℕ) := T×(Fin m→ℝ)

def complement (V:Set (E T m)) : Set (E T m) := {x | x ∈ V ∧ x.2 ≠ 0}

def Fits (V:Set (E T m)) {n:ℕ} (x:(contained V).toFunctor _⦋n⦌) : Prop :=
  ∃ c:E T m, ∃ r:ℝ,0<r ∧ (∀ w,read x.val w∈Metric.ball c r) ∧ Metric.ball c (2*r)⊆V

theorem finite_local_fill (V:Set (E T m)) (n:ℕ) (hn:n+1<m)
    (B:Finset ((contained V).toFunctor _⦋n+1⦌))
    (D:Finset ((contained (complement V)).toFunctor _⦋n⦌))
    (hB:∀ x∈B,Fits V x) (hD:∀ x∈D,Fits (complement V) x)
    (c:TCh V (n+1)) (η:TCh (complement V) n)
    (hc:c∈Submodule.span ℚ (gen (contained V).toFunctor (n+1) '' (B:Set _)))
    (hη:η∈Submodule.span ℚ (gen (contained (complement V)).toFunctor n '' (D:Set _)))
    (hbd:(TD V n).hom c=(TI (show complement V⊆V from fun _ h=>h.1) n).hom η) :
    ∃ b:TCh V (n+2),∃ l:TCh (complement V) (n+1),
      c=(TD V (n+1)).hom b+(TI (show complement V⊆V from fun _ h=>h.1) (n+1)).hom l := by
  classical
  let W := complement V
  have hWV : W⊆V := fun _ h=>h.1
  choose cB rB hrB hsmallB hdoubleB using fun x:{x // x∈B}=>hB x.val x.property
  choose cD rD hrD hsmallD hdoubleD using fun x:{x // x∈D}=>hD x.val x.property
  let R : ({x // x∈B} ⊕ {x // x∈D})→ℝ := Sum.elim rB rD
  have hR : ∀ i,0<R i := by
    intro i
    cases i with
    | inl x => exact hrB x
    | inr x => exact hrD x
  obtain ⟨ρ,hρ,hmargin⟩ := GSTNativeSafeBallCover.finite_positive_margin R hR
  obtain ⟨t,ht,havoid⟩ := normal_bank_avoid (fun x:{x // x∈B} => x.val.val) hn ρ hρ
  let a : E T m := (0,t)
  have hsB : ∀ x∈B,x.val∈(safe V a).obj (Opposite.op ⦋n+1⦌) := by
    intro x hx
    let z : {x // x∈B} := ⟨x,hx⟩
    exact ⟨cB z,rB z,lt_of_lt_of_le ht (hmargin (Sum.inl z)),hsmallB z,hdoubleB z⟩
  have hsD : ∀ x∈D,x.val∈(safe W a).obj (Opposite.op ⦋n⦌) := by
    intro x hx
    let z : {x // x∈D} := ⟨x,hx⟩
    exact ⟨cD z,rD z,lt_of_lt_of_le ht (hmargin (Sum.inr z)),hsmallD z,hdoubleD z⟩
  obtain ⟨b,hb,hbeq⟩ := lift_selected V a (n+1) B hsB c hc
  obtain ⟨e,he,heeq⟩ := lift_selected W a n D hsD η hη
  have hsafeBd := lift_boundary hWV a n c η b e hbeq heeq hbd
  have hend : ∀ x∈selected V a (n+1) B,∀ w:Delta (n+1),lin (read x.val) w+a∈W := by
    intro x hx w
    have hxB : (start V a).app (Opposite.op ⦋n+1⦌) x∈B := hx
    let z : {x // x∈B} := ⟨_,hxB⟩
    constructor
    · have h := ((finish V a).app (Opposite.op ⦋n+1⦌) x).property w
      rwa [finish_read V a x w] at h
    · exact havoid z w
  obtain ⟨l,hl⟩ := endpoint_on_bank hWV a (n+1) (selected V a (n+1) B) hend b hb
  refine ⟨(P V a (n+1)).hom b,(P W a n).hom e+l,?_⟩
  rw [←hbeq]
  exact safe_relative_fill hWV a n b e hsafeBd l hl.symm

#print axioms finite_local_fill
end GSTNativeFiniteLocalRelativeFill
