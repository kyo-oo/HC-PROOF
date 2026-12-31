import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic

/-! Finite genuine chain-coordinate envelope selector. The owner native
basis represented by finite coordinate support is tested by at most
one bad support index per genuine simplex. No uniform coordinate
envelope is inferred from a pointwise or algebraic sweep. -/
noncomputable section
namespace GSTNativeFiniteEnvelopeSelection
attribute [local instance] Classical.decEq Classical.propDecidable

theorem finite_test {I A : Type} (S : Finset A) (P : I → A → Prop) :
    ∃ F : Finset I, F.card≤S.card ∧ ∀ x ∈ S, ((∀ i ∈ F, P i x) ↔ ∀ i, P i x) := by
  classical
  let T := S.filter (fun x => ∃ i, ¬ P i x)
  let pick : {x // x ∈ T} → I := fun x => Classical.choose ((Finset.mem_filter.mp x.property).2)
  let F := T.attach.image pick
  refine ⟨F, ?_, ?_⟩
  · calc
      F.card ≤ T.attach.card := Finset.card_image_le
      _ = T.card := Finset.card_attach
      _ ≤ S.card := Finset.card_filter_le _ _
  · intro x hx
    constructor
    · intro h i
      by_contra hi
      have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, ⟨i, hi⟩⟩
      let y : {x // x ∈ T} := ⟨x, hxT⟩
      have hyF : pick y ∈ F := Finset.mem_image.mpr ⟨y, by simp, rfl⟩
      have hn : ¬ P (pick y) x := Classical.choose_spec ((Finset.mem_filter.mp y.property).2)
      exact hn (h (pick y) hyF)
    · intro h i _
      exact h i

theorem finite_envelope_tests_all {I A : Type} (S:Finset A) (P:I→A→Prop) :
    ∃ F:Finset I,F.card≤S.card ∧ ∀ c:A→₀ℚ,c.support⊆S →
      ((∀ i∈F,∀ x∈c.support,P i x) ↔ ∀ i,∀ x∈c.support,P i x) := by
  obtain ⟨F,hF,hP⟩:=finite_test S P
  refine ⟨F,hF,?_⟩
  intro c hc
  constructor
  · intro h i x hx
    exact (hP x (hc hx)).mp (fun j hj=>h j hj x hx) i
  · intro h i _ x hx
    exact h i x hx

#print axioms finite_test
#print axioms finite_envelope_tests_all
end GSTNativeFiniteEnvelopeSelection
