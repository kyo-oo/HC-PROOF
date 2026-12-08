import GSTPersistentHilbertReturn
import GSTNativeWorldtraceSourceReturn
noncomputable section
open scoped BigOperators Topology
open Filter Set
namespace GSTHilbertFamilyReturn
open GSTPersistentHilbertReturn

variable {T S L : Type*} [TopologicalSpace T] [TopologicalSpace S]
  [TopologicalSpace L] [DiscreteTopology L]

/-- All bounded-complexity geometric parameters over nearby fibers
have labels that already occur on the central fiber. Properness
is used only via its closed-map consequence. -/
theorem closedFamily_nearby_labels
    (f : T → S) (hf : IsClosedMap f) (label : T → L)
    (hl : Continuous label) (s : S) :
    ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∀ t : T, f t ∈ U → ∃ t₀ : T, f t₀ = s ∧ label t₀ = label t := by
  let E := label '' (f ⁻¹' {s})
  let bad := label ⁻¹' Eᶜ
  have hbad : IsClosed bad := by
    exact (isClosed_discrete Eᶜ).preimage hl
  refine ⟨(f '' bad)ᶜ, (hf bad hbad).isOpen_compl, ?_, ?_⟩
  · rintro ⟨t,ht,he⟩
    apply ht
    exact ⟨t,he,rfl⟩
  · intro t ht
    have hmem : label t ∈ E := by
      by_contra he
      apply ht
      exact ⟨t,he,rfl⟩
    obtain ⟨t₀,ht₀,he⟩ := hmem
    exact ⟨t₀,ht₀,he⟩

/-- Compact central fibers give a finite pool of actual native labels. -/
theorem compactFiber_labels_finite
    (f : T → S) (label : T → L) (hl : Continuous label) (s : S)
    (hc : IsCompact (f ⁻¹' {s})) :
    (label '' (f ⁻¹' {s})).Finite :=
  (hc.image hl).finite DiscreteTopology.isDiscrete

variable {B : Type*} [AddCommGroup B] [Module ℚ B]
  [TopologicalSpace B] [DiscreteTopology B]

/-- Uniform finite native span return: arbitrary signed rational
coefficients and arbitrary finite number of atoms need not be bounded. -/
theorem closedFamily_nearby_spans
    (f : T → S) (hf : IsClosedMap f) (label : T → B)
    (hl : Continuous label) (s : S) :
    ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∀ s' ∈ U,
        Submodule.span ℚ (label '' (f ⁻¹' {s'})) ≤
          Submodule.span ℚ (label '' (f ⁻¹' {s})) := by
  obtain ⟨U,hU,hs,hret⟩ := closedFamily_nearby_labels f hf label hl s
  refine ⟨U,hU,hs,?_⟩
  intro s' hs'
  apply Submodule.span_mono
  rintro _ ⟨t,ht,rfl⟩
  have he : f t = s' := ht
  have hnear : f t ∈ U := by rw [he]; exact hs'
  obtain ⟨t₀,ht₀,he₀⟩ := hret t hnear
  exact ⟨t₀,ht₀,he₀⟩

theorem closedFamily_nearby_rank
    [FiniteDimensional ℚ B]
    (f : T → S) (hf : IsClosedMap f) (label : T → B)
    (hl : Continuous label) (s : S) :
    ∃ U : Set S, IsOpen U ∧ s ∈ U ∧
      ∀ s' ∈ U,
        Module.finrank ℚ (Submodule.span ℚ (label '' (f ⁻¹' {s'}))) ≤
          Module.finrank ℚ (Submodule.span ℚ (label '' (f ⁻¹' {s}))) := by
  obtain ⟨U,hU,hs,hret⟩ := closedFamily_nearby_spans f hf label hl s
  exact ⟨U,hU,hs,fun s' hs' => Submodule.finrank_mono (hret s' hs')⟩

/-- A rational limit of arbitrary signed combinations of nearby
bounded-complexity sources returns exactly to the central source span. -/
theorem closedFamily_hilbert_return
    {d : ℕ} (b : Module.Basis (Fin d) ℚ B)
    (f : T → S) (hf : IsClosedMap f) (label : T → B)
    (hl : Continuous label) (s : S)
    {ι : Type*} (F : Filter ι) [NeBot F] (sseq : ι → S)
    (hsseq : Tendsto sseq F (𝓝 s))
    (aseq : ι → B)
    (ha : ∀ n, aseq n ∈ Submodule.span ℚ (label '' (f ⁻¹' {sseq n})))
    (x : B) (hlim : Tendsto (fun n => realChart b (aseq n)) F (𝓝 (realChart b x))) :
    x ∈ Submodule.span ℚ (label '' (f ⁻¹' {s})) := by
  obtain ⟨U,hU,hs,hret⟩ := closedFamily_nearby_spans f hf label hl s
  have hev : ∀ᶠ n in F, sseq n ∈ U := hsseq.eventually (hU.mem_nhds hs)
  have hevc : ∀ᶠ n in F, realChart b (aseq n) ∈
      closure (realChart b '' (Submodule.span ℚ (label '' (f ⁻¹' {s})) : Set B)) := by
    filter_upwards [hev] with n hn
    exact subset_closure ⟨aseq n,hret _ hn (ha n),rfl⟩
  exact (rationalChart_mem_closure_iff b _ x).mp
    (isClosed_closure.mem_of_tendsto hlim hevc)

#print axioms closedFamily_hilbert_return

#print axioms closedFamily_nearby_rank
#print axioms closedFamily_nearby_labels
#print axioms compactFiber_labels_finite
#print axioms closedFamily_nearby_spans
/-- Bounded total effective trace controls every atom whenever
its nonzero coefficient is bounded below. -/
theorem atom_degree_le_of_mass
    {I : Type*} (S : Finset I) (c deg : I → ℝ)
    (δ M : ℝ) (hδ : 0 < δ)
    (hc : ∀ i ∈ S, δ ≤ c i)
    (hd : ∀ i ∈ S, 0 ≤ deg i)
    (hM : ∑ i ∈ S, c i * deg i ≤ M)
    (i : I) (hi : i ∈ S) : deg i ≤ M / δ := by
  have hnon : ∀ j ∈ S, 0 ≤ c j * deg j := fun j hj =>
    mul_nonneg (le_trans hδ.le (hc j hj)) (hd j hj)
  have hb : c i * deg i ≤ ∑ j ∈ S, c j * deg j :=
    Finset.single_le_sum hnon hi
  apply (le_div_iff₀ hδ).mpr
  calc
    deg i * δ = δ * deg i := mul_comm _ _
    _ ≤ c i * deg i := mul_le_mul_of_nonneg_right (hc i hi) (hd i hi)
    _ ≤ M := hb.trans hM

/-- A bounded normalized trace, with no integrality floor, gives
no bound on the degree of the underlying integral atom. -/
theorem small_coeff_unbounded_degree (N : ℕ) :
    ∃ (q : ℝ) (d : ℕ), 0 < q ∧ N < d ∧ q * (d : ℝ) = 1 := by
  refine ⟨((N+1 : ℕ) : ℝ)⁻¹,N+1,by positivity,by omega,?_⟩
  exact inv_mul_cancel₀ (by positivity)

#print axioms atom_degree_le_of_mass
#print axioms small_coeff_unbounded_degree

section CardinalReturn
variable {S₁ B₁ : Type*} [AddCommGroup B₁] [Module ℚ B₁]

/-- Every neighborhood of the rational target contains a source
which occurs on uncountably many distinct fibers. Unlike sequence
return, no uniform degree/denominator bound is imposed. -/
theorem uncountable_approximation_return
    [Countable B₁]
    (A : S₁ → Submodule ℚ B₁) (s₀ : S₁)
    (hdesc : ∀ x : B₁, ¬ {s : S₁ | x ∈ A s}.Countable → x ∈ A s₀)
    {Y : Type*} [TopologicalSpace Y] (j : B₁ → Y) (x : B₁)
    (happrox : ∀ U : Set Y, IsOpen U → j x ∈ U →
      ¬ {s : S₁ | ∃ y ∈ A s, j y ∈ U}.Countable) :
    j x ∈ closure (j '' (A s₀ : Set B₁)) := by
  rw [mem_closure_iff]
  intro U hU hx
  by_contra hdis
  have hnone : ∀ y : B₁, j y ∈ U → y ∉ A s₀ := by
    intro y hy hmem
    exact hdis ⟨j y,hy,⟨y,hmem,rfl⟩⟩
  have hcount : ∀ y : B₁, ({s : S₁ | y ∈ A s ∧ j y ∈ U}).Countable := by
    intro y
    by_cases hy : j y ∈ U
    · have hcy : {s : S₁ | y ∈ A s}.Countable := by
        by_contra hn
        exact hnone y hy (hdesc y hn)
      exact hcy.mono (fun _ hs => hs.1)
    · have he : {s : S₁ | y ∈ A s ∧ j y ∈ U} = ∅ := by
        ext s
        simp [hy]
      rw [he]
      exact Set.countable_empty
  apply happrox U hU hx
  apply (Set.countable_iUnion hcount).mono
  rintro s ⟨y,hy,hyU⟩
  exact Set.mem_iUnion.mpr ⟨y,hy,hyU⟩

/-- Finite rational Hilbert fibers are countable without an assumption
on the cardinality of the ambient permanent space. -/
theorem chart_countable {d : ℕ} (b : Module.Basis (Fin d) ℚ B₁) : Countable B₁ := by
  exact Function.Injective.countable (f := fun x : B₁ => fun i : Fin d => b.repr x i)
    (fun x y h => b.repr.injective (Finsupp.ext fun i => congrFun h i))

#print axioms chart_countable
#print axioms uncountable_approximation_return


/-- Owner's aleph-one source return: uncountably many distinct
source fibers at each Hilbert tolerance suffice, without global
degree or denominator control. The curve descent hypothesis is the
independently geometric specialization statement. -/
theorem uncountable_hilbert_return
    {d : ℕ} (b : Module.Basis (Fin d) ℚ B₁)
    (A : S₁ → Submodule ℚ B₁) (s₀ : S₁)
    (hdesc : ∀ x : B₁, ¬ {s : S₁ | x ∈ A s}.Countable → x ∈ A s₀)
    (x : B₁)
    (happrox : ∀ U : Set (Fin d → ℝ), IsOpen U → realChart b x ∈ U →
      ¬ {s : S₁ | ∃ y ∈ A s, realChart b y ∈ U}.Countable) :
    x ∈ A s₀ := by
  let : Countable B₁ := chart_countable b
  exact (rationalChart_mem_closure_iff b _ x).mp
    (uncountable_approximation_return A s₀ hdesc (realChart b) x happrox)

#print axioms uncountable_hilbert_return
end CardinalReturn

section CardinalDigitReturn
open GSTNativeWorldtraceSourceReturn
variable {S₂ M A : Type*} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup A] [Module ℚ A]

/-- One ternary unit channel may be supplied by any one of an
uncountable collection of genuinely distinct geometry worlds. The
carry, degree and denominator may vary independently between worlds. -/
theorem uncountable_unit_digit_return {d : ℕ}
    (b : Module.Basis (Fin d) ℚ M)
    (U : S₂ → Submodule ℚ M) (s₀ : S₂)
    (hdesc : ∀ x : M, ¬ {s : S₂ | x ∈ U s}.Countable → x ∈ U s₀)
    (j : Fin d)
    (hunit : ¬ {s : S₂ | ∃ e : Fin d → ℤ,
      b j + (3 : ℚ) • decode b e ∈ U s}.Countable) :
    ∃ e : Fin d → ℤ, b j + (3 : ℚ) • decode b e ∈ U s₀ := by
  by_contra hn
  have hall : ∀ e : Fin d → ℤ,
      ({s : S₂ | b j + (3 : ℚ) • decode b e ∈ U s}).Countable := by
    intro e
    by_contra h
    exact hn ⟨e,hdesc _ h⟩
  apply hunit
  apply (Set.countable_iUnion hall).mono
  rintro s ⟨e,he⟩
  exact Set.mem_iUnion.mpr ⟨e,he⟩

/-- Each digit may use a DIFFERENT one-dimensional geometric family.
Every central fiber is read into the SAME original native class map.
No exact target match, common source degree, or Hilbert limit is
required. The proof fuses aleph-one descent with the owner's base-three
carry theorem. -/
theorem uncountable_unit_digits_surjective {d : ℕ}
    (cl : A →ₗ[ℚ] M) (b : Module.Basis (Fin d) ℚ M)
    (U : Fin d → S₂ → Submodule ℚ M) (s₀ : Fin d → S₂)
    (hdesc : ∀ j x, ¬ {s : S₂ | x ∈ U j s}.Countable → x ∈ U j (s₀ j))
    (hcentral : ∀ j, U j (s₀ j) ≤ LinearMap.range cl)
    (hunit : ∀ j, ¬ {s : S₂ | ∃ e : Fin d → ℤ,
      b j + (3 : ℚ) • decode b e ∈ U j s}.Countable) :
    Function.Surjective cl := by
  apply actual_source_of_unit_digit_sources cl b
  intro j
  obtain ⟨e,he⟩ := uncountable_unit_digit_return b (U j) (s₀ j)
    (hdesc j) j (hunit j)
  obtain ⟨Z,hZ⟩ := hcentral j he
  exact ⟨Z,e,hZ⟩

#print axioms uncountable_unit_digit_return
#print axioms uncountable_unit_digits_surjective
end CardinalDigitReturn

end GSTHilbertFamilyReturn
