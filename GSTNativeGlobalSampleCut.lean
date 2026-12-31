import Mathlib
namespace GSTNativeGlobalSampleCut
open scoped BigOperators
theorem exact_sample_rank
    {k V I : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (e : I → Module.Dual k V) :
    ∃ S : Finset I,
      S.card = Module.finrank k (Submodule.span k (Set.range e)) ∧
      ∀ v : V, (∀ i ∈ S, e i v = 0) ↔ (∀ i, e i v = 0) := by
  classical
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' k e
  letI : Finite κ := hli.finite
  letI : Fintype κ := Fintype.ofFinite κ
  let S : Finset I := Finset.univ.image a
  have hinj : Function.Injective a := by
    intro i j h
    apply hli.injective
    exact congrArg e h
  refine ⟨S,?_,?_⟩
  · have hdim : Module.finrank k (Submodule.span k (Set.range (e ∘ a))) = Fintype.card κ :=
      finrank_span_eq_card hli
    rw [hspan] at hdim
    rw [hdim]
    exact (Finset.card_image_of_injective _ hinj).trans Finset.card_univ
  · intro v
    constructor
    · intro hv i
      have hs : Submodule.span k (Set.range (e ∘ a)) ≤
          LinearMap.ker (Module.Dual.eval k V v) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change e (a j) v = 0
        exact hv (a j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      rw [hspan] at hs
      exact LinearMap.mem_ker.mp (hs (Submodule.subset_span (Set.mem_range_self i)))
    · intro h i hi
      exact h i
theorem simultaneous_kernel_row
    {k V I J : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    (e : I → Module.Dual k V) (f : J → Module.Dual k V) (F : Finset J)
    (hw : ∀ j ∈ F, ∃ v : V, (∀ i, e i v = 0) ∧ f j v ≠ 0) :
    ∃ v : V, (∀ i, e i v = 0) ∧ ∀ j ∈ F, f j v ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert j F hj ih =>
    obtain ⟨a,ha,hfa⟩ := ih (fun i hi => hw i (Finset.mem_insert_of_mem hi))
    obtain ⟨b,hb,hfb⟩ := hw j (Finset.mem_insert_self _ _)
    let bad : Finset k := (insert j F).image (fun i => -f i a / f i b)
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨a + t • b, ?_, ?_⟩
    · intro i
      simp [ha i,hb i]
    · intro i hi hzero
      have heq : f i a + t * f i b = 0 := by simpa using hzero
      by_cases hz : f i b = 0
      · have hij : i ≠ j := by
          intro he
          subst i
          exact hfb hz
        have hiF : i ∈ F := (Finset.mem_insert.mp hi).resolve_left hij
        exact hfa i hiF (by simpa [hz] using heq)
      · apply ht
        apply Finset.mem_image.mpr
        refine ⟨i, hi, ?_⟩
        apply (div_eq_iff hz).2
        linear_combination -heq
theorem exact_sample_cut_certificate
    {k V I J : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (e : I → Module.Dual k V) (f : J → Module.Dual k V) (F : Finset J)
    (hw : ∀ j ∈ F, ∃ v : V, (∀ i, e i v = 0) ∧ f j v ≠ 0) :
    ∃ S : Finset I, ∃ row : V,
      S.card = Module.finrank k (Submodule.span k (Set.range e)) ∧
      (∀ v : V, (∀ i ∈ S, e i v = 0) ↔ (∀ i, e i v = 0)) ∧
      (∀ i, e i row = 0) ∧ (∀ j ∈ F, f j row ≠ 0) := by
  obtain ⟨S,hcard,hcert⟩ := exact_sample_rank e
  obtain ⟨row,hvan,havoid⟩ := simultaneous_kernel_row e f F hw
  exact ⟨S,row,hcard,hcert,hvan,havoid⟩
#print axioms exact_sample_rank
#print axioms simultaneous_kernel_row
#print axioms exact_sample_cut_certificate
end GSTNativeGlobalSampleCut
