import GSTHodgeTriangularDischarge
import GSTClassicalHodgeAtomicAnnihilator

/-! Exact rank-free invariant test for the original GST orbit. This uses
only the existing realized orbit and triangular span mathematics, not
a replacement model or a new geometric assumption. -/

open GSTProjectiveOverC GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTClassicalHodgeRankFreeArsenalIrreducibility GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- Every invariant channel containing the seed contains the entire orbit. -/
theorem orbit_le_invariant_channel
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (U : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hs : C.seed ∈ U)
    (hstable : ∀ x ∈ U, C.hodgeOperator x ∈ U) :
    Submodule.span ℚ (Set.range C.hodgeOrbit) ≤ U := by
  have horbit : ∀ n : ℕ, C.hodgeOrbit n ∈ U := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact hstable _ ih
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  exact horbit n

/-- Exact criterion: no proper invariant channel can contain the seed.
The converse uses the actual orbit span as the test channel. -/
theorem cyclic_iff_no_invariant_seed_channel
    (C : RealizedCorrespondenceKrylovCertificate V H p) :
    C.IsKrylovCyclic ↔
      ∀ U : Submodule ℚ (ClassicalHodgeFiber V H p),
        C.seed ∈ U →
        (∀ x ∈ U, C.hodgeOperator x ∈ U) → U = ⊤ := by
  constructor
  · intro hc U hs ht
    apply top_unique
    unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic at hc
    rw [← hc]
    exact orbit_le_invariant_channel C U hs ht
  · intro h
    let O := Submodule.span ℚ (Set.range C.hodgeOrbit)
    have hs : C.seed ∈ O := Submodule.subset_span ⟨0, rfl⟩
    have hmap : O.map C.hodgeOperator ≤ O := by
      change Submodule.map C.hodgeOperator (Submodule.span ℚ (Set.range C.hodgeOrbit)) ≤ O
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨n + 1, rfl⟩
    exact h O hs (fun x hx => hmap (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))

/-- A candidate is rejected immediately if an explicit missing channel lies
outside an invariant containing the seed. No rank bound is required. -/
theorem not_cyclic_of_missing_channel
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (U : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hs : C.seed ∈ U)
    (hstable : ∀ x ∈ U, C.hodgeOperator x ∈ U)
    (a : ClassicalHodgeFiber V H p) (ha : a ∉ U) :
    ¬ C.IsKrylovCyclic := by
  intro hc
  have hU := (cyclic_iff_no_invariant_seed_channel C).mp hc U hs hstable
  exact ha (hU.symm ▸ Submodule.mem_top)

/-- Finite period-error budget for an actual source subspace. No exact
basis-vector matches, denominator cap, or determinant witness is required.
This is the quantitative finite version of the GST residual separation:
a detector annihilating all the sources would have to contract its entire
coordinate mass by a factor strictly smaller than one. -/
theorem span_eq_top_of_approximate_frame
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M)
    (z : ι → M) (hz : ∀ i, z i ∈ U) (ε : ℚ)
    (hbudget : (Fintype.card ι : ℚ) * ε < 1)
    (herror : ∀ i j, |b.repr (b i - z i) j| ≤ ε) :
    U = ⊤ := by
  classical
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨ell, hell, hdetect⟩ :=
    GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule U x hx
  let S : ℚ := ∑ j : ι, |ell (b j)|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hle : ∀ i : ι, |ell (b i)| ≤ ε * S := by
    intro i
    have heq : ell (b i) = ∑ j : ι, b.repr (b i - z i) j * ell (b j) := by
      calc
        ell (b i) = ell (b i - z i) := by
          rw [map_sub, hell _ (hz i), sub_zero]
        _ = _ := by
          conv_lhs => rw [← b.sum_repr (b i - z i)]
          simp only [map_sum, map_smul, smul_eq_mul]
    rw [heq]
    calc
      |∑ j : ι, b.repr (b i - z i) j * ell (b j)| ≤
          ∑ j : ι, |b.repr (b i - z i) j * ell (b j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ι, ε * |ell (b j)| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (herror i j) (abs_nonneg _)
      _ = ε * S := by rw [Finset.mul_sum]
  have htotal : S ≤ (Fintype.card ι : ℚ) * ε * S := by
    calc
      S ≤ ∑ _ : ι, ε * S := Finset.sum_le_sum (fun i _ => hle i)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hSzero : S = 0 := by
    by_contra hne
    have hp : 0 < S := lt_of_le_of_ne hS (Ne.symm hne)
    have hstrict := mul_lt_mul_of_pos_right hbudget hp
    rw [one_mul] at hstrict
    exact (not_lt_of_ge htotal) hstrict
  have hzBasis : ∀ i : ι, ell (b i) = 0 := by
    intro i
    have h := hle i
    rw [hSzero, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  apply hdetect
  calc
    ell x = ell (∑ i : ι, b.repr x i • b i) :=
      congrArg ell (b.sum_repr x).symm
    _ = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [map_smul, hzBasis i, smul_zero]

/-- GST single-target native approximation return. Unlike the bounded
lattice test, the denominator and degree of the approximants may be
unbounded. The finite rational separator gives a strictly positive
error threshold whenever the target is outside the actual source span. -/
theorem mem_of_arbitrarily_close_native_sources
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ M) (U : Submodule ℚ M) (x : M)
    (happrox : ∀ ε : ℚ, 0 < ε → ∃ z ∈ U,
      ∀ j, |b.repr (x - z) j| ≤ ε) : x ∈ U := by
  classical
  by_contra hx
  obtain ⟨ell, hell, hdetect⟩ :=
    GSTClassicalHodgeAtomicAnnihilator.exists_linearFunctional_separating_submodule U x hx
  let S : ℚ := ∑ j : ι, |ell (b j)|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hS' : 0 < S + 1 := by linarith
  let ε : ℚ := |ell x| / (S + 1)
  have heps : 0 < ε := div_pos (abs_pos.mpr hdetect) hS'
  obtain ⟨z, hz, herr⟩ := happrox ε heps
  have heq : ell x = ∑ j : ι, b.repr (x - z) j * ell (b j) := by
    calc
      ell x = ell (x - z) := by rw [map_sub, hell _ hz, sub_zero]
      _ = _ := by
        conv_lhs => rw [← b.sum_repr (x - z)]
        simp only [map_sum, map_smul, smul_eq_mul]
  have hbound : |ell x| ≤ ε * S := by
    rw [heq]
    calc
      |∑ j : ι, b.repr (x - z) j * ell (b j)| ≤
          ∑ j : ι, |b.repr (x - z) j * ell (b j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ι, ε * |ell (b j)| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (herr j) (abs_nonneg _)
      _ = ε * S := by rw [Finset.mul_sum]
  have hprod : ε * (S + 1) = |ell x| := by
    dsimp [ε]
    exact div_mul_cancel₀ _ (ne_of_gt hS')
  have hstrict : ε * S < |ell x| := by
    rw [← hprod]
    exact mul_lt_mul_of_pos_left (by linarith) heps
  exact (not_lt_of_ge hbound) hstrict

/-- Return an actual cycle on the unchanged X from arbitrarily fine
approximation by actual native cycles. This removes the denominator
bound from the geometric source criterion, but never replaces actual
native approximants with information-space signals. -/
theorem actual_native_source_of_arbitrary_approximation
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (RationalSingularCohomology H.analytification (2 * p)))
    (alpha : RationalSingularCohomology H.analytification (2 * p))
    (happrox : ∀ ε : ℚ, 0 < ε → ∃ Z : codimensionCycles V.X p,
      ∀ j, |b.repr (alpha - H.cycleClass p Z) j| ≤ ε) :
    ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = alpha := by
  change alpha ∈ LinearMap.range (H.cycleClass p)
  apply mem_of_arbitrarily_close_native_sources b (LinearMap.range (H.cycleClass p)) alpha
  intro ε hε
  obtain ⟨Z, hZ⟩ := happrox ε hε
  exact ⟨H.cycleClass p Z, ⟨Z, rfl⟩, hZ⟩

#print axioms mem_of_arbitrarily_close_native_sources
#print axioms actual_native_source_of_arbitrary_approximation

/-- Work only in the still-missing GST residual directions. The old
source subspace W is already present inside U; an approximate frame in
the quotient by W then forces U to be the entire original fiber. -/
theorem span_eq_top_of_approximate_residual_frame
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [Fintype ι]
    (W U : Submodule ℚ M) (hWU : W ≤ U)
    (b : Module.Basis ι ℚ (M ⧸ W))
    (z : ι → M) (hz : ∀ i, z i ∈ U) (ε : ℚ)
    (hbudget : (Fintype.card ι : ℚ) * ε < 1)
    (herror : ∀ i j, |b.repr (b i - W.mkQ (z i)) j| ≤ ε) :
    U = ⊤ := by
  have hmap : U.map W.mkQ = ⊤ :=
    span_eq_top_of_approximate_frame b _ (fun i => W.mkQ (z i))
      (fun i => Submodule.mem_map.mpr ⟨z i, hz i, rfl⟩) ε hbudget herror
  apply top_unique
  intro x _
  have hx : W.mkQ x ∈ U.map W.mkQ := by
    rw [hmap]
    exact Submodule.mem_top
  obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx
  have hxy : x - y ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (x - y) = 0
    rw [map_sub, heq, sub_self]
  have hsum := U.add_mem (hWU hxy) hy
  simpa only [sub_add_cancel] using hsum

/-- It suffices to obtain a finite approximate frame in the residual
quotient after the already reached orbit channels have been removed.
The budget depends on the residual dimension, not the full Hodge rank. -/
theorem cyclic_of_approximate_residual_orbit_frame
    {ι : Type*} [Fintype ι]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (W : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hW : W ≤ Submodule.span ℚ (Set.range C.hodgeOrbit))
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p ⧸ W))
    (z : ι → ClassicalHodgeFiber V H p)
    (hz : ∀ i, z i ∈ Submodule.span ℚ (Set.range C.hodgeOrbit))
    (ε : ℚ) (hbudget : (Fintype.card ι : ℚ) * ε < 1)
    (herror : ∀ i j, |b.repr (b i - W.mkQ (z i)) j| ≤ ε) :
    C.IsKrylovCyclic :=
  span_eq_top_of_approximate_residual_frame W _ hW b z hz ε hbudget herror

#print axioms span_eq_top_of_approximate_residual_frame
#print axioms cyclic_of_approximate_residual_orbit_frame

/-- The actual single-fold orbit needs only a finite approximate frame
inside its span. The return is to the UNCHANGED original-X certificate,
not a new model, and no arithmetic assumption on Chow denominators
is needed. -/
theorem cyclic_of_approximate_orbit_frame
    {ι : Type*} [Fintype ι]
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (z : ι → ClassicalHodgeFiber V H p)
    (hz : ∀ i, z i ∈ Submodule.span ℚ (Set.range C.hodgeOrbit))
    (ε : ℚ) (hbudget : (Fintype.card ι : ℚ) * ε < 1)
    (herror : ∀ i j, |b.repr (b i - z i) j| ≤ ε) :
    C.IsKrylovCyclic :=
  span_eq_top_of_approximate_frame b _ z hz ε hbudget herror

/-- A finite family of independently produced actual native cycles can be
tested by the same GST budget, even if the cycles are not themselves orbit
outputs. This gives exact native representatives on X; a single realized
word still requires the stronger orbit-frame test above. -/
theorem actual_native_sources_of_approximate_frame
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p))
    (Z : ι → codimensionCycles V.X p)
    (hZ : ∀ i, H.cycleClass p (Z i) ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (ε : ℚ) (hbudget : (Fintype.card ι : ℚ) * ε < 1)
    (herror : ∀ i j, |b.repr (b i - ⟨H.cycleClass p (Z i), hZ i⟩) j| ≤ ε)
    (alpha : ClassicalHodgeFiber V H p) :
    ∃ Y : codimensionCycles V.X p,
      H.cycleClass p Y = alpha.1 := by
  let z : ι → ClassicalHodgeFiber V H p := fun i => ⟨H.cycleClass p (Z i), hZ i⟩
  have hz : ∀ i, z i ∈ AlgebraicHodgeSubspace V H p := by
    intro i
    rw [mem_AlgebraicHodgeSubspace_iff, ← smoothProjective_cycleClass_range_eq_atomic_span V H p]
    exact ⟨Z i, rfl⟩
  have htop := span_eq_top_of_approximate_frame b _ z hz ε hbudget herror
  have hmem : alpha ∈ AlgebraicHodgeSubspace V H p := by
    rw [htop]
    exact Submodule.mem_top
  rw [mem_AlgebraicHodgeSubspace_iff, ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hmem
  exact hmem

/-- Native birth is tested only on the missing residual quotient of a
known algebraic span. Existing sources can be reused without perturbing
their exact classes. -/
theorem actual_native_sources_of_approximate_residual_frame
    {ι : Type*} [Fintype ι]
    (W : Submodule ℚ (ClassicalHodgeFiber V H p))
    (hW : W ≤ AlgebraicHodgeSubspace V H p)
    (b : Module.Basis ι ℚ (ClassicalHodgeFiber V H p ⧸ W))
    (Z : ι → codimensionCycles V.X p)
    (hZ : ∀ i, H.cycleClass p (Z i) ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (ε : ℚ) (hbudget : (Fintype.card ι : ℚ) * ε < 1)
    (herror : ∀ i j, |b.repr (b i - W.mkQ ⟨H.cycleClass p (Z i), hZ i⟩) j| ≤ ε)
    (alpha : ClassicalHodgeFiber V H p) :
    ∃ Y : codimensionCycles V.X p, H.cycleClass p Y = alpha.1 := by
  let z : ι → ClassicalHodgeFiber V H p := fun i => ⟨H.cycleClass p (Z i), hZ i⟩
  have hz : ∀ i, z i ∈ AlgebraicHodgeSubspace V H p := by
    intro i
    rw [mem_AlgebraicHodgeSubspace_iff, ← smoothProjective_cycleClass_range_eq_atomic_span V H p]
    exact ⟨Z i, rfl⟩
  have htop := span_eq_top_of_approximate_residual_frame W _ hW b z hz ε hbudget herror
  have hmem : alpha ∈ AlgebraicHodgeSubspace V H p := by
    rw [htop]
    exact Submodule.mem_top
  rw [mem_AlgebraicHodgeSubspace_iff, ← smoothProjective_cycleClass_range_eq_atomic_span V H p] at hmem
  exact hmem

#print axioms actual_native_sources_of_approximate_residual_frame

#print axioms actual_native_sources_of_approximate_frame

#print axioms span_eq_top_of_approximate_frame
#print axioms cyclic_of_approximate_orbit_frame

#print axioms orbit_le_invariant_channel
#print axioms cyclic_iff_no_invariant_seed_channel
#print axioms not_cyclic_of_missing_channel

end GSTHodgeProofSpine

/-! ## Classical representation-span compiler

A graph representation can be irreducible without containing a single
matrix with simple spectrum (weight multiplicities are possible). The exact
GST word is a *finite rational sum* of individually realized letters.
This compiler makes the passage from a representation span to such a word.
No aggregate-only or multiplicity-corrected letters are used. -/

open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

theorem realizedWordPair_append_cohomology
    (A B : RealizedCorrespondenceWord V H p) :
    (realizedWordPair (A ++ B)).cohomologyOperator =
      (realizedWordPair A).cohomologyOperator +
      (realizedWordPair B).cohomologyOperator := by
  induction A with
  | nil => simp [realizedWordPair, CycleClassOperatorPair.zero]
  | cons a A ih =>
    rcases a with ⟨q, R⟩
    simp only [List.cons_append, realizedWordPair, CycleClassOperatorPair.add,
      CycleClassOperatorPair.smul] at ih ⊢
    rw [ih, add_assoc]

/-- Multiply all coefficients, leaving each geometric letter unchanged. -/
def scaleRealizedWord (q : ℚ)
    (A : RealizedCorrespondenceWord V H p) : RealizedCorrespondenceWord V H p :=
  A.map (fun a => (q * a.1, a.2))

theorem scaleRealizedWord_cohomology
    (q : ℚ) (A : RealizedCorrespondenceWord V H p) :
    (realizedWordPair (scaleRealizedWord q A)).cohomologyOperator =
      q • (realizedWordPair A).cohomologyOperator := by
  induction A with
  | nil => simp [scaleRealizedWord, realizedWordPair, CycleClassOperatorPair.zero]
  | cons a A ih =>
    rcases a with ⟨r, R⟩
    change (realizedWordPair ((q * r, R) :: scaleRealizedWord q A)).cohomologyOperator = _
    simp only [realizedWordPair, CycleClassOperatorPair.add, CycleClassOperatorPair.smul]
    rw [ih, smul_add, mul_smul]

/-- Every operator in the rational span of individually Hodge-compatible
realized letters has an actual word in the ORIGINAL target type. In
particular this applies to a representation of genuine endomorphism graphs. -/
theorem word_of_mem_realized_span
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (hT : T ∈ Submodule.span ℚ
      (Set.range (fun i => (R i).hodgeOperator (hR i)))) :
    ∃ W : RealizedCorrespondenceWord V H p, ∀ x : ClassicalHodgeFiber V H p,
      (realizedWordPair W).cohomologyOperator x.1 = (T x).1 := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
  · intro A hA
    obtain ⟨i, rfl⟩ := hA
    refine ⟨[(1, R i)], ?_⟩
    intro x
    simp [realizedWordPair, CycleClassOperatorPair.add, CycleClassOperatorPair.smul,
      CycleClassOperatorPair.zero, RealizedFiniteClosedCorrespondence.hodgeOperator]
  · refine ⟨[], ?_⟩
    intro x
    rfl
  · intro A B _ _ hA hB
    obtain ⟨W, hW⟩ := hA
    obtain ⟨Y, hY⟩ := hB
    refine ⟨W ++ Y, ?_⟩
    intro x
    rw [realizedWordPair_append_cohomology, LinearMap.add_apply, hW, hY] <;> rfl
  · intro q A _ hA
    obtain ⟨W, hW⟩ := hA
    refine ⟨scaleRealizedWord q W, ?_⟩
    intro x
    rw [scaleRealizedWord_cohomology, LinearMap.smul_apply, hW] <;> rfl

/-- Compile a cyclic fold in the realized representation span, preserving
the same independently supplied native seed and exact cohomological orbit. -/
theorem weight_of_realized_span_cyclic_fold
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (hT : T ∈ Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))))
    (v : ℕ → ClassicalHodgeFiber V H p)
    (hzero : v 0 = ⟨H.cycleClass p Z, hZ⟩)
    (hstep : ∀ n, v (n + 1) = T (v n))
    (hspan : Submodule.span ℚ (Set.range v) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨W, hW⟩ := word_of_mem_realized_span R hR T hT
  let C : RealizedCorrespondenceKrylovCertificate V H p :=
    { word := W
      word_hodge := by
        intro x
        rw [hW]
        exact (T x).2
      seedCycle := Z
      seed_hodge := hZ }
  have hOp : ∀ x, C.hodgeOperator x = T x := by
    intro x
    apply Subtype.ext
    exact hW x
  have heq : ∀ n, C.hodgeOrbit n = v n := by
    intro n
    induction n with
    | zero => exact hzero.symm
    | succ n ih =>
      change C.hodgeOperator (C.hodgeOrbit n) = v (n + 1)
      rw [hOp, ih, hstep]
  refine ⟨C, ?_⟩
  unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic
  rw [funext heq]
  exact hspan

/-- Full realized endomorphism span gives a single GST shift from any
native seed that is the first vector of a finite Hodge basis. The other
basis vectors are NOT assumed algebraic. -/
theorem weight_of_full_realized_span
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hfull : Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤)
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : b 0 = ⟨H.cycleClass p Z, hZ⟩) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  classical
  let T : Module.End ℚ (ClassicalHodgeFiber V H p) :=
    b.constr ℚ (fun i => if h : i.val + 1 < d + 1 then b ⟨i.val + 1, h⟩ else 0)
  have hT : T ∈ Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) := by
    rw [hfull]
    exact Submodule.mem_top
  let v : ℕ → ClassicalHodgeFiber V H p := fun n => (T ^ n) (b 0)
  have hzero : v 0 = ⟨H.cycleClass p Z, hZ⟩ := by
    simpa [v] using hseed
  have hstep : ∀ n, v (n + 1) = T (v n) := by
    intro n
    simp only [v, pow_succ', Module.End.mul_apply]
  have hb : ∀ n (h : n < d + 1), v n = b ⟨n, h⟩ := by
    intro n
    induction n with
    | zero => intro h; simp [v]
    | succ n ih =>
      intro h
      rw [hstep, ih (by omega)]
      simp only [T, Module.Basis.constr_basis]
      exact dif_pos h
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, hb i.val i.isLt⟩
  exact weight_of_realized_span_cyclic_fold R hR Z hZ T hT v hzero hstep hspan

#print axioms word_of_mem_realized_span
#print axioms weight_of_realized_span_cyclic_fold
#print axioms weight_of_full_realized_span

end GSTHodgeProofSpine
