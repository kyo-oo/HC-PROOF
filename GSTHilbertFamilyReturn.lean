import GSTPersistentHilbertReturn
import GSTNativeWorldtraceSourceReturn
import GSTHodgeWeilForwardOrbit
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

section DimensionFreeReturn
open GSTNativeWorldtraceSourceReturn
variable {S₃ M₃ A₃ : Type*} [AddCommGroup M₃] [Module ℚ M₃]
  [AddCommGroup A₃] [Module ℚ A₃]

/-- A countably closed notion of negligible geometric source worlds:
countable sets on a curve, meagre sets in any finite-dimensional
marked chart, or measure-zero sets. This isolates cardinality from
the emergent choice of geometry. -/
structure NegligibleWorlds (S : Type*) where
  negligible : Set S → Prop
  mono : ∀ {s t : Set S}, s ⊆ t → negligible t → negligible s
  natUnion : ∀ {I : Type} [Countable I] (E : I → Set S),
    (∀ i, negligible (E i)) → negligible (⋃ i, E i)

def countableWorlds (S : Type*) : NegligibleWorlds S where
  negligible := Set.Countable
  mono h hs := hs.mono h
  natUnion _E h := Set.countable_iUnion h

def meagreWorlds (S : Type*) [TopologicalSpace S] : NegligibleWorlds S where
  negligible := IsMeagre
  mono h hs := hs.mono h
  natUnion _E h := isMeagre_iUnion h

/-- Dimension-free native digit descent: every unit carry can land
independently through a different emergent family. -/
theorem negligibleWorlds_unit_digits_surjective {d : ℕ}
    (J : NegligibleWorlds S₃)
    (cl : A₃ →ₗ[ℚ] M₃) (b : Module.Basis (Fin d) ℚ M₃)
    (U : Fin d → S₃ → Submodule ℚ M₃) (s₀ : Fin d → S₃)
    (hdesc : ∀ j x, ¬ J.negligible {s : S₃ | x ∈ U j s} → x ∈ U j (s₀ j))
    (hcentral : ∀ j, U j (s₀ j) ≤ LinearMap.range cl)
    (hunit : ∀ j, ¬ J.negligible {s : S₃ | ∃ e : Fin d → ℤ,
      b j + (3 : ℚ) • decode b e ∈ U j s}) :
    Function.Surjective cl := by
  apply actual_source_of_unit_digit_sources cl b
  intro j
  have hex : ∃ e : Fin d → ℤ, b j + (3 : ℚ) • decode b e ∈ U j (s₀ j) := by
    by_contra hn
    have hall : ∀ e : Fin d → ℤ, J.negligible
        {s : S₃ | b j + (3 : ℚ) • decode b e ∈ U j s} := by
      intro e
      by_contra h
      exact hn ⟨e,hdesc j _ h⟩
    apply hunit j
    apply J.mono _ (J.natUnion _ hall)
    rintro s ⟨e,he⟩
    exact Set.mem_iUnion.mpr ⟨e,he⟩
  obtain ⟨e,he⟩ := hex
  obtain ⟨Z,hZ⟩ := hcentral j he
  exact ⟨Z,e,hZ⟩

/-- Countable geometric profiles supply the descent condition
if every non-negligible profile reaches the original fiber. -/
theorem negligibleWorlds_profile_descent
    (J : NegligibleWorlds S₃)
    (U : S₃ → Submodule ℚ M₃) (s₀ : S₃)
    {I : Type} [Countable I] (L : M₃ → I → Set S₃)
    (hcover : ∀ x, {s : S₃ | x ∈ U s} = ⋃ i, L x i)
    (hprofile : ∀ x i, ¬ J.negligible (L x i) → s₀ ∈ L x i) :
    ∀ x, ¬ J.negligible {s : S₃ | x ∈ U s} → x ∈ U s₀ := by
  intro x hx
  have hex : ∃ i, ¬ J.negligible (L x i) := by
    by_contra h
    push Not at h
    apply hx
    rw [hcover]
    exact J.natUnion _ h
  obtain ⟨i,hi⟩ := hex
  have hmem : s₀ ∈ ⋃ i, L x i := Set.mem_iUnion.mpr ⟨i,hprofile x i hi⟩
  rw [← hcover] at hmem
  exact hmem

#print axioms negligibleWorlds_profile_descent
#print axioms negligibleWorlds_unit_digits_surjective
end DimensionFreeReturn

section OriginalLanding

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional GSTNativeWorldtraceSourceReturn

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
variable {p : ℕ} {S₄ : Type*}

/-- Source returns land on the actual original-X Hodge submodule,
whose elements are independently proved to have native cycles. -/
theorem originalX_algebraic_of_cardinal_digits
    {d : ℕ} (J : NegligibleWorlds S₄)
    (b : Module.Basis (Fin d) ℚ (ClassicalHodgeFiber V H p))
    (U : Fin d → S₄ → Submodule ℚ (ClassicalHodgeFiber V H p))
    (s₀ : Fin d → S₄)
    (hdesc : ∀ j x, ¬ J.negligible {s : S₄ | x ∈ U j s} → x ∈ U j (s₀ j))
    (hcentral : ∀ j, U j (s₀ j) ≤ AlgebraicHodgeSubspace V H p)
    (hunit : ∀ j, ¬ J.negligible {s : S₄ | ∃ e : Fin d → ℤ,
      b j + (3 : ℚ) • decode b e ∈ U j s}) :
    ∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p,
      H.cycleClass p Z = x.1 := by
  let A := AlgebraicHodgeSubspace V H p
  have hsurj := negligibleWorlds_unit_digits_surjective J A.subtype b U s₀
    hdesc (fun j => by rw [Submodule.range_subtype]; exact hcentral j) hunit
  intro x
  obtain ⟨a,ha⟩ := hsurj x
  have hm : x ∈ A := by rw [← ha]; exact a.property
  change x ∈ AlgebraicHodgeSubspace V H p at hm
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  exact hm

/-- A completed cardinal digit supply and actual strict successor
realization land in the ORIGINAL single-word certificate. -/
theorem originalX_cyclic_of_cardinal_digits
    (d : ℕ) (J : NegligibleWorlds S₄)
    (b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber V H p))
    (U : Fin (d+1) → S₄ → Submodule ℚ (ClassicalHodgeFiber V H p))
    (s₀ : Fin (d+1) → S₄)
    (hdesc : ∀ j x, ¬ J.negligible {s : S₄ | x ∈ U j s} → x ∈ U j (s₀ j))
    (hcentral : ∀ j, U j (s₀ j) ≤ AlgebraicHodgeSubspace V H p)
    (hunit : ∀ j, ¬ J.negligible {s : S₄ | ∃ e : Fin (d+1) → ℤ,
      b j + (3 : ℚ) • decode b e ∈ U j s})
    (hT : successorFold d b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  classical
  obtain ⟨Z,hZ⟩ := originalX_algebraic_of_cardinal_digits J b U s₀
    hdesc hcentral hunit (b 0)
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  let R : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} →
      RealizedFiniteClosedCorrespondence V H p := Subtype.val
  have hR (r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible}) :
      (R r).HodgeCompatible := r.property
  obtain ⟨C,_,_,_,hc⟩ := strictNativeFrame d b b.coord hdual R hR hT Z hZ
  exact ⟨C,hc.mpr b.span_eq⟩

/-- A chartwise proposition with the exact source population and
strict word realization visible. A zero fiber uses the existing
zero-word landing. -/
def CardinalDigitFoldAt (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) (J : NegligibleWorlds S₄) : Prop :=
  Subsingleton (ClassicalHodgeFiber V H p) ∨
    ∃ (d : ℕ) (b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber V H p))
      (U : Fin (d+1) → S₄ → Submodule ℚ (ClassicalHodgeFiber V H p))
      (s₀ : Fin (d+1) → S₄),
      (∀ j x, ¬ J.negligible {s : S₄ | x ∈ U j s} → x ∈ U j (s₀ j)) ∧
      (∀ j, U j (s₀ j) ≤ AlgebraicHodgeSubspace V H p) ∧
      (∀ j, ¬ J.negligible {s : S₄ | ∃ e : Fin (d+1) → ℤ,
        b j + (3 : ℚ) • decode b e ∈ U j s}) ∧
      successorFold d b b.coord ∈
        Submodule.span ℚ (Set.range (fun r :
          {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
            r.1.hodgeOperator r.2))

theorem CardinalDigitFoldAt.cyclic {J : NegligibleWorlds S₄}
    (h : CardinalDigitFoldAt V H p J) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  rcases h with hz | ⟨d,b,U,s₀,hdesc,hcentral,hunit,hT⟩
  · exact GSTHodgeProofSpine.GSTTriangularAt.native (Or.inl hz)
  · exact originalX_cyclic_of_cardinal_digits d J b U s₀ hdesc hcentral hunit hT

/-- Exact original universal G2 landing when (and only when this
sufficient route is used with) every actual chart supply is proved.
The canonical Hodge family remains the original parameter. -/
theorem GSTHypothesis_of_cardinal_digit_folds
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (J : NegligibleWorlds S₄)
    (h : ∀ V p, CardinalDigitFoldAt V (data V) p J) :
    GSTHodgeProofSpine.GSTHypothesis data :=
  fun V p => (h V p).cyclic

#print axioms originalX_algebraic_of_cardinal_digits
#print axioms originalX_cyclic_of_cardinal_digits
#print axioms CardinalDigitFoldAt.cyclic
#print axioms GSTHypothesis_of_cardinal_digit_folds
end OriginalLanding

section PredicateReturn
variable {S₅ M₅ : Type*} [AddCommGroup M₅] [Module ℚ M₅]

/-- An open-ended predicate on finite rational coordinates can be
returned, rather than a prescribed target or unit-digit. -/
theorem negligibleWorlds_coordinate_predicate_return {d : ℕ}
    (b : Module.Basis (Fin d) ℚ M₅) (J : NegligibleWorlds S₅)
    (U : S₅ → Submodule ℚ M₅) (s₀ : S₅)
    (hdesc : ∀ x, ¬ J.negligible {s : S₅ | x ∈ U s} → x ∈ U s₀)
    (P : M₅ → Prop)
    (hpop : ¬ J.negligible {s : S₅ | ∃ x ∈ U s, P x}) :
    ∃ x ∈ U s₀, P x := by
  classical
  by_contra hn
  let v : (Fin d → ℚ) → M₅ := fun a => ∑ i, a i • b i
  let I := {a : Fin d → ℚ // P (v a)}
  let E : I → Set S₅ := fun a => {s | v a.1 ∈ U s}
  have hsmall : ∀ a, J.negligible (E a) := by
    intro a
    by_contra h
    exact hn ⟨v a.1,hdesc _ h,a.2⟩
  apply hpop
  apply J.mono _ (J.natUnion E hsmall)
  rintro s ⟨x,hx,hP⟩
  have hvr : v (fun i => b.repr x i) = x := b.sum_repr x
  let a : I := ⟨fun i => b.repr x i,by rw [hvr]; exact hP⟩
  apply Set.mem_iUnion.mpr
  refine ⟨a,?_⟩
  change v (fun i => b.repr x i) ∈ U s
  rwa [hvr]

#print axioms negligibleWorlds_coordinate_predicate_return
end PredicateReturn

section WeilReturn
open AlgebraicGeometry
open GSTClassicalHodgeAnalytificationFunctoriality GSTClassicalHodgeGeometricCycleClassSpine
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
  {p : ℕ} {S₆ : Type*}

/-- In the actual three-channel Weil graph, the cardinal source need
not meet a chosen unit digit. Any genuine mixed seed at all suffices.
The only geometric availability premise is the population of such
seeds on a non-negligible set of marked fibers. -/
theorem originalX_Weil_cyclic_of_cardinal_mixed_sources
    (J : NegligibleWorlds S₆)
    (basis : Module.Basis (Fin 3) ℚ (ClassicalHodgeFiber V H p))
    (U : S₆ → Submodule ℚ (ClassicalHodgeFiber V H p)) (s₀ : S₆)
    (hdesc : ∀ x, ¬ J.negligible {s : S₆ | x ∈ U s} → x ∈ U s₀)
    (hcentral : U s₀ ≤ AlgebraicHodgeSubspace V H p)
    (G : GeometricCycleClassSpine V H) (f : ComplexSchemeEndomorphism V)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (ambient e : ClassicalHodgeFiber V H p)
    (hdegree : ∀ x : ClassicalHodgeFiber V H p,
      (RealizedFiniteClosedCorrespondence.graphRealized (p := p) G f).cohomologyOperator
        (T x).1 = (625 : ℚ) • x.1)
    (hambient : T ambient = (25 : ℚ) • ambient)
    (he : T (T e) = (-14 : ℚ) • T e + (-625 : ℚ) • e)
    (hcover : Submodule.span ℚ ({ambient, e, T e} : Set
      (ClassicalHodgeFiber V H p)) = ⊤)
    (hpop : ¬ J.negligible {s : S₆ | ∃ x ∈ U s, ∃ a b c : ℚ,
      a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0) ∧ x = a • ambient + (b • e + c • T e)}) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨x,hx,a,b,c,ha,hbc,hxabc⟩ :=
    negligibleWorlds_coordinate_predicate_return basis J U s₀ hdesc
      (fun x => ∃ a b c : ℚ, a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0) ∧
        x = a • ambient + (b • e + c • T e)) hpop
  have hm := hcentral hx
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hm
  obtain ⟨Z,hZ⟩ := hm
  rw [hxabc] at hZ
  exact GSTHodgeProofSpine.forwardGraph_weight_discharge_mixed_seed
    G f Z T ambient e a b c ha hbc hdegree hZ hambient he hcover

#print axioms originalX_Weil_cyclic_of_cardinal_mixed_sources
end WeilReturn

end GSTHilbertFamilyReturn
