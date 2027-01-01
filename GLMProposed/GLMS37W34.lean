import Mathlib

/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W34)

Monogenic chart, cyclic with the identity letter; boundary grades (task E.34).
Pure ℚ-linear algebra, Mathlib only; written WITHOUT a Lean toolchain, so never compiled.
No placeholders, no decision procedures, no new axiom.

`F` is a ℚ-vector space (the abstract Hodge fibre `ClassicalHodgeFiber V H p`), `z : F`
the seed (the class of a genuine cycle), `T : Module.End ℚ F` the word operator.

* `cyclic_of_rank_one` (MAIN rank-one span law): `finrank ℚ F = 1` and `z ≠ 0` ⇒
  `span ℚ {z} = ⊤`.
* `rank_one_iff_span_singleton`: for a nonzero finite-dimensional `F`,
  `finrank ℚ F = 1 ↔ ∀ z, (span ℚ {z} = ⊤ ↔ z ≠ 0)`.
* `cyclic_iff_ne_zero_of_rank_one`: the same in orbit form — on a rank-one fibre the
  identity letter `1` is cyclic from `z` iff `z ≠ 0`.
* `finrank_le_one_of_span_singleton_eq_top`: a singleton that spans forces rank ≤ 1
  (converse direction; a zero-or-identity letter is cyclic only on fibres of rank ≤ 1).
* `not_cyclic_zero_op`: on a fibre of rank ≥ 2 the zero operator has no cyclic seed.
* `not_cyclic_zero_seed`: a zero seed is never cyclic on a nontrivial fibre, for ANY word
  (abstract form of the degenerate zero-cycle-class record,
  `GSTHodgeProofScope.lean:14-18` `noOrbitLawForZeroCycleClass`).
-/

open scoped BigOperators

namespace GLMS37W34

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-! ## 1. The rank-one span law -/

/-- In a ℚ-vector space of rank zero every vector is zero (a basis is indexed by an
empty set, so its expansions are empty sums). -/
theorem eq_zero_of_finrank_eq_zero [FiniteDimensional ℚ F] (hF : Module.finrank ℚ F = 0)
    (x : F) : x = 0 := by
  classical
  obtain ⟨s, ⟨b⟩⟩ := Module.exists_basis ℚ F
  haveI : Finite s := Module.Finite.finite_basis b
  haveI : Fintype s := Fintype.ofFinite s
  haveI : IsEmpty s :=
    Fintype.card_eq_zero_iff.mp (by rw [← Module.finrank_eq_card_basis b, hF])
  have h := b.sum_repr x
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact h.symm

/-- **Rank-one span law.** On a ℚ-vector space of dimension `1`, every nonzero vector
spans the whole space. -/
theorem cyclic_of_rank_one [FiniteDimensional ℚ F] (hF : Module.finrank ℚ F = 1) {z : F}
    (hz : z ≠ 0) : Submodule.span ℚ ({z} : Set F) = ⊤ := by
  classical
  obtain ⟨s, ⟨b⟩⟩ := Module.exists_basis ℚ F
  haveI : Finite s := Module.Finite.finite_basis b
  haveI : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = 1 := by rw [← Module.finrank_eq_card_basis b, hF]
  let e : s ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  haveI hsub : Subsingleton (Fin 1) :=
    ⟨fun a c => Fin.ext (by have := a.isLt; have := c.isLt; omega)⟩
  have hs : ∀ i : s, i = e.symm 0 := by
    intro i
    have he : e i = 0 := Subsingleton.elim _ _
    calc i = e.symm (e i) := (e.symm_apply_apply i).symm
      _ = e.symm 0 := by rw [he]
  -- Every vector of `F` is a multiple of the single basis vector `b (e.symm 0)`.
  have key : ∀ y : F, ∃ c : ℚ, c • b (e.symm 0) = y := by
    intro y
    refine ⟨∑ i, b.repr y i, ?_⟩
    rw [Finset.sum_smul]
    calc ∑ i, b.repr y i • b (e.symm 0) = ∑ i, b.repr y i • b i :=
          Finset.sum_congr rfl fun i _ => by rw [hs i]
      _ = y := b.sum_repr y
  obtain ⟨cz, hcz⟩ := key z
  have hcz0 : cz ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hcz
    exact hz hcz.symm
  rw [Submodule.eq_top_iff']
  intro y _
  obtain ⟨cy, hcy⟩ := key y
  refine Submodule.mem_span_singleton.mpr ⟨cy / cz, ?_⟩
  rw [← hcz, smul_smul, div_mul_cancel₀ hcz0]
  exact hcy

/-- A singleton that spans forces rank at most `1`: a line can only be the whole space
when the space has rank ≤ 1. -/
theorem finrank_le_one_of_span_singleton_eq_top [FiniteDimensional ℚ F] {z : F}
    (h : Submodule.span ℚ ({z} : Set F) = ⊤) : Module.finrank ℚ F ≤ 1 := by
  by_contra hle
  have hlt : 1 < Module.finrank ℚ F := by omega
  haveI : Nontrivial F := Module.nontrivial_of_finrank_pos (by omega)
  have hz : z ≠ 0 := by
    intro h0
    obtain ⟨z₀, hz₀⟩ := exists_ne (0 : F)
    have hv : z₀ ∈ Submodule.span ℚ ({z} : Set F) := by rw [h]; exact Submodule.mem_top
    rw [h0] at hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
    rw [smul_zero] at ha
    exact hz₀ ha.symm
  obtain ⟨v, hli⟩ := exists_linearIndependent_pair_of_one_lt_finrank hlt hz
  have hv : v ∈ Submodule.span ℚ ({z} : Set F) := by rw [h]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
  have h2 : v ≠ 0 ∧ ∀ r : ℚ, r • v ≠ z := by simpa using (linearIndependent_fin2.mp hli)
  rcases eq_or_ne c 0 with h0 | h0
  · exact h2.1 (by rw [← hc, h0, zero_smul])
  · exact h2.2 c⁻¹ (by rw [← hc, inv_smul h0])

/-- **Rank-one chart law.** For a nonzero finite-dimensional ℚ-vector space `F`:
`F` has dimension `1` iff for every vector `z`, the singleton `{z}` spans exactly
when `z ≠ 0`. -/
theorem rank_one_iff_span_singleton [FiniteDimensional ℚ F] [Nontrivial F] :
    Module.finrank ℚ F = 1 ↔
      ∀ z : F, (Submodule.span ℚ ({z} : Set F) = ⊤ ↔ z ≠ 0) := by
  constructor
  · intro hF z
    by_cases hz : z = 0
    · subst hz
      refine ⟨fun hcyc => ?_, fun h => (h rfl).elim⟩
      obtain ⟨z₀, hz₀⟩ := exists_ne (0 : F)
      have hv : z₀ ∈ Submodule.span ℚ ({0} : Set F) := by rw [hcyc]; exact Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
      rw [smul_zero] at ha
      exact (hz₀ ha.symm).elim
    · exact ⟨fun _ => cyclic_of_rank_one hF hz, fun _ => hz⟩
  · intro hall
    by_contra hF
    have hpos : Module.finrank ℚ F ≠ 0 := by
      intro h0
      obtain ⟨z₀, hz₀⟩ := exists_ne (0 : F)
      exact hz₀ (eq_zero_of_finrank_eq_zero h0 z₀)
    obtain ⟨z₀, hz₀⟩ := exists_ne (0 : F)
    have htop : Submodule.span ℚ ({z₀} : Set F) = ⊤ := (hall z₀).mpr hz₀
    have hle := finrank_le_one_of_span_singleton_eq_top htop
    omega

/-! ## 2. Krylov orbits: the identity letter, the zero letter, the zero seed -/

/-- Abstract Krylov orbit of a seed `z` under a word operator `T` (the shape of
`RealizedCorrespondenceKrylovCertificate.hodgeOrbit`, Finale :92-96). -/
noncomputable def orbit (T : Module.End ℚ F) (z : F) : ℕ → F
  | 0 => z
  | n + 1 => T (orbit T z n)

theorem orbit_succ (T : Module.End ℚ F) (z : F) (n : ℕ) :
    orbit T z (n + 1) = T (orbit T z n) := rfl

/-- The identity letter has the constant orbit `z, z, z, …`. -/
theorem orbit_one (z : F) (n : ℕ) : orbit (1 : Module.End ℚ F) z n = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit_succ, ih, Module.End.one_apply]

/-- The zero seed has the zero orbit under any letter. -/
theorem orbit_zero (T : Module.End ℚ F) (n : ℕ) : orbit T 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit_succ, ih, map_zero]

/-- The zero seed is never cyclic on a nontrivial fibre, for ANY word: its orbit is
identically zero, so its Krylov span is `⊥`. -/
theorem not_cyclic_zero_seed [Nontrivial F] (T : Module.End ℚ F) :
    Submodule.span ℚ (Set.range (orbit T 0)) ≠ ⊤ := by
  have hle : Submodule.span ℚ (Set.range (orbit T 0)) ≤ (⊥ : Submodule ℚ F) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun n => by
      rw [orbit_zero T n]; exact Submodule.zero_mem _)
  rw [le_bot_iff] at hle
  intro hcyc
  have hbt : (⊥ : Submodule ℚ F) = ⊤ := by rw [← hle]; exact hcyc
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  have hx' : x ∈ (⊥ : Submodule ℚ F) := by rw [hbt]; exact Submodule.mem_top
  exact hx (Submodule.mem_bot.mp hx')

/-- The span of an orbit contained in a line, which contains its seed, is the seed line. -/
theorem span_orbit_of_mem_line {T : Module.End ℚ F} {z : F}
    (hmem : ∀ n, orbit T z n ∈ Submodule.span ℚ ({z} : Set F)) :
    Submodule.span ℚ (Set.range (orbit T z)) = Submodule.span ℚ ({z} : Set F) := by
  apply le_antisymm
  · exact Submodule.span_le.2 (Set.range_subset_iff.2 hmem)
  · refine Submodule.span_le.2 fun y hy => ?_
    have hyz : y = z := Set.mem_singleton_iff.mp hy
    subst hyz
    exact Submodule.subset_span (Set.mem_range_self 0)

/-- The orbit of the identity letter spans exactly the seed line. -/
theorem span_orbit_one (z : F) :
    Submodule.span ℚ (Set.range (orbit (1 : Module.End ℚ F) z)) =
      Submodule.span ℚ ({z} : Set F) :=
  span_orbit_of_mem_line fun n => by rw [orbit_one z n]; exact Submodule.subset_span rfl

/-- The orbit of the zero letter is `z, 0, 0, …` and spans exactly the seed line. -/
theorem span_orbit_zero (z : F) :
    Submodule.span ℚ (Set.range (orbit (0 : Module.End ℚ F) z)) =
      Submodule.span ℚ ({z} : Set F) := by
  refine span_orbit_of_mem_line fun n => ?_
  cases n with
  | zero => exact Submodule.subset_span rfl
  | succ n => rw [orbit_succ, map_zero]; exact Submodule.zero_mem _

/-- **The identity letter at a monogenic chart.** On a fibre of rank one the identity
letter is cyclic from a seed iff the seed is nonzero. -/
theorem cyclic_iff_ne_zero_of_rank_one [FiniteDimensional ℚ F] (hF : Module.finrank ℚ F = 1)
    (z : F) : Submodule.span ℚ (Set.range (orbit (1 : Module.End ℚ F) z)) = ⊤ ↔ z ≠ 0 := by
  haveI : Nontrivial F := Module.nontrivial_of_finrank_pos (by omega)
  rw [span_orbit_one]
  exact (rank_one_iff_span_singleton.mpr hF) z

/-- **Degenerate record check (zero letter).** On a fibre of rank ≥ 2 the zero operator
has no cyclic seed.  (On a rank-one fibre the zero letter IS cyclic from every nonzero
seed — the degenerate case that makes the rank-one discharge word-free.) -/
theorem not_cyclic_zero_op [FiniteDimensional ℚ F] (hF : 2 ≤ Module.finrank ℚ F) (z : F) :
    Submodule.span ℚ (Set.range (orbit (0 : Module.End ℚ F) z)) ≠ ⊤ := by
  rw [span_orbit_zero]
  intro hcyc
  have hle := finrank_le_one_of_span_singleton_eq_top hcyc
  omega

end GLMS37W34

#print axioms GLMS37W34.eq_zero_of_finrank_eq_zero
#print axioms GLMS37W34.cyclic_of_rank_one
#print axioms GLMS37W34.finrank_le_one_of_span_singleton_eq_top
#print axioms GLMS37W34.rank_one_iff_span_singleton
#print axioms GLMS37W34.orbit_succ
#print axioms GLMS37W34.orbit_one
#print axioms GLMS37W34.orbit_zero
#print axioms GLMS37W34.not_cyclic_zero_seed
#print axioms GLMS37W34.span_orbit_of_mem_line
#print axioms GLMS37W34.span_orbit_one
#print axioms GLMS37W34.span_orbit_zero
#print axioms GLMS37W34.cyclic_iff_ne_zero_of_rank_one
#print axioms GLMS37W34.not_cyclic_zero_op
