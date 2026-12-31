import GSTNativeOrderedCechChains
open scoped BigOperators
noncomputable section
namespace GSTNativeDependentCechLabels
open GSTNativeOrderedCechChains
variable {S:Type*} (I:S→Type*)

abbrev Band := (Σ s:S,List (I s)) →₀ ℚ

def inject (s:S) : OC (I s) →ₗ[ℚ] Band I :=
  Finsupp.lmapDomain ℚ ℚ (fun w : List (I s) => (⟨s,w⟩ : Σ s:S,List (I s)))

def step0 (p:Σ s:S,List (I s)) : Band I :=
  inject I p.1 (bd0 p.2)

def step : Band I →ₗ[ℚ] Band I :=
  Finsupp.llift (Band I) ℚ ℚ _ (step0 I)

def addLabel (choose:∀ s,I s) : Band I →ₗ[ℚ] Band I :=
  Finsupp.lmapDomain ℚ ℚ (fun p:Σ s:S,List (I s) => ⟨p.1,choose p.1::p.2⟩)

@[simp] theorem inject_unit (s:S) (w:List (I s)) :
    inject I s (Finsupp.single w 1)=Finsupp.single ⟨s,w⟩ 1 := by
  simp [inject,Finsupp.mapDomain_single]

@[simp] theorem step_unit (p:Σ s:S,List (I s)) :
    step I (Finsupp.single p 1)=step0 I p := by
  classical
  simp [step]

@[simp] theorem addLabel_unit (choose:∀ s,I s) (s:S) (w:List (I s)) :
    addLabel I choose (Finsupp.single ⟨s,w⟩ 1)=Finsupp.single ⟨s,choose s::w⟩ 1 := by
  simp [addLabel,Finsupp.mapDomain_single]

theorem band_ext {M:Type*} [AddCommMonoid M] [Module ℚ M] {F G:Band I→ₗ[ℚ] M}
    (h:∀ p,F (Finsupp.single p 1)=G (Finsupp.single p 1)) : F=G := by
  apply (Finsupp.llift M ℚ ℚ _).symm.injective
  funext p
  simpa only [Finsupp.llift_symm_apply] using h p

theorem addLabel_inject (choose:∀ s,I s) (s:S) :
    (addLabel I choose).comp (inject I s)=(inject I s).comp (prepend (choose s)) := by
  apply GSTNativeOrderedCechChains.unit_ext
  intro w
  simp [LinearMap.comp_apply]

/-- For every genuine small simplex separately, its labels can be the
actual subtype of all cover members containing it. The choices need
not commute with vertical faces. The global horizontal contraction is
on the dependent chain bank, not on a fictitious constant label set. -/
theorem dependent_contracts (choose:∀ s,I s) :
    (step I).comp (addLabel I choose)+(addLabel I choose).comp (step I)=LinearMap.id := by
  apply band_ext I
  rintro ⟨s,w⟩
  change step I (addLabel I choose (Finsupp.single ⟨s,w⟩ 1)) +
    addLabel I choose (step I (Finsupp.single ⟨s,w⟩ 1))=Finsupp.single ⟨s,w⟩ 1
  rw [addLabel_unit,step_unit,step_unit]
  change inject I s (bd0 (choose s::w)) + addLabel I choose (inject I s (bd0 w))=_
  have he := LinearMap.congr_fun (addLabel_inject I choose s) (bd0 w)
  change addLabel I choose (inject I s (bd0 w))=inject I s (prepend (choose s) (bd0 w)) at he
  rw [he,bd0,map_sub,inject_unit]
  abel

theorem dependent_exact (choose:∀ s,I s) (x:Band I) (hx:step I x=0) :
    ∃ y:Band I, step I y=x := by
  refine ⟨addLabel I choose x,?_⟩
  have h := LinearMap.congr_fun (dependent_contracts I choose) x
  change step I (addLabel I choose x)+addLabel I choose (step I x)=x at h
  simpa [hx] using h

#print axioms dependent_contracts
#print axioms dependent_exact
end GSTNativeDependentCechLabels
