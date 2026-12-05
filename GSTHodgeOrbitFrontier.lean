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
