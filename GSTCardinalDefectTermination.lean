import GSTCardinalWaveProducer
import GSTExoticSpaceConstruction
import GSTCarryLawFiniteWorld

/-!
# GST CARDINAL DEFECT TERMINATION — WAVE 3

The cardinal wave producer's label surplus (`GSTCardinalWaveProducer.
label_surplus_sources`, `recurrent_label_surplus`, ratcheted by
`window_capacity_ratchet`) becomes a termination law for the defect operator
and a permanence law for the owner's reserve.  HONEST INPUTS: the wave-index
laws are the two fields of `CardinalWaveDefect` (discharged in §3 for the
successor fold; any other defect must supply them); the reserve invariance
consumes the cut-repair law `∀ x, x - E x ∈ W` as a named hypothesis.
-/

noncomputable section
namespace GSTCardinalDefectTermination

/-! ## §1 The label-surplus recurrence (the producer's measure) -/

/-- **THE SURPLUS BUDGET RECURRENCE**: while the budget `c` exceeds the
ternary capacity `3 ^ n`, each depth step strictly decreases `c - 3 ^ n` —
the recurrence driving `window_capacity_ratchet`. -/
theorem surplus_budget_recurrence {n c : ℕ} (h : 3 ^ n < c) :
    c - 3 ^ (n + 1) < c - 3 ^ n := by
  rw [pow_succ]
  -- omega needs the atom `3 ^ n` positive: without it its witness collapses
  -- the atom to 0 and `c - 3 ^ n * 3 < c - 3 ^ n` admits the false model.
  have h3 : 0 < 3 ^ n := Nat.pow_pos (by omega)
  omega

/-- **EVERY DEPTH IS OUTSTRIPPED BY ITS OWN TERNARY CAPACITY**: standalone
(no context hypotheses) so that `induction m` leaves the induction hypothesis
directly usable — in context, `induction m` auto-generalizes the dependent
hypothesis `L.card ≤ m` into the goal and strands the IH behind it. -/
theorem nat_lt_three_pow (m : ℕ) : m < 3 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [pow_succ]
      have hpos : 0 < 3 ^ m := Nat.pow_pos (by omega)
      omega

/-- **THE PRODUCER'S LABEL BUDGET IS A TERMINATING WAVE MEASURE**: the surplus
extraction (`GSTCardinalWaveProducer.label_surplus_sources` : `3 ^ n < L.card`)
is live at depth `n`, strictly decreasing per depth step, and exhausted from
depth `L.card` on (its labels recurrent, `recurrent_label_surplus`). -/
theorem producer_label_budget_terminates {n : ℕ}
    {labels : Set (Fin (n + 1) → ZMod 3)} (h : 3 ^ n < Nat.card labels) :
    ∃ L : Finset (Fin (n + 1) → ZMod 3),
      0 < L.card - 3 ^ n ∧
      (∀ m : ℕ, 3 ^ m < L.card → L.card - 3 ^ (m + 1) < L.card - 3 ^ m) ∧
      (∀ m : ℕ, L.card ≤ m → L.card - 3 ^ m = 0) := by
  obtain ⟨L, -, hcard⟩ := GSTCardinalWaveProducer.label_surplus_sources labels h
  refine ⟨L, ?_, ?_, ?_⟩
  · omega
  · exact fun m hm => surplus_budget_recurrence hm
  · intro m hm
    have h1 := nat_lt_three_pow m
    omega

/-! ## §2 The cardinal-recursive defect system and termination -/

/-- **THE CARDINAL-RECURSIVE DEFECT SYSTEM**: a defect operator with a
wave-index measure (modeled on the §1 surplus) annihilating the index-zero
sector, strictly decreasing on the live sector. -/
structure CardinalWaveDefect (B : Type*) [AddCommGroup B] [Module ℚ B] where
  defect : Module.End ℚ B
  waveIndex : B → ℕ
  annihilation : ∀ x, waveIndex x = 0 → defect x = 0
  recurrence : ∀ x, 0 < waveIndex x → waveIndex (defect x) < waveIndex x

/-- **THE TERMINATION MEASURE**: each application of the defect operator
strictly decreases the wave index on the nonzero defect sector. -/
theorem defect_measure_decrease {B : Type*} [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B) {x : B} (hx : 0 < D.waveIndex x) :
    D.waveIndex (D.defect x) < D.waveIndex x :=
  D.recurrence x hx

/-- **ITERATED VANISHING BELOW ANY BOUND**: if the wave index of `x` is at
most `m`, the `(m + 1)`-st iterate kills `x` (strong induction on the measure). -/
theorem defect_iterates_vanish_of_le {B : Type*} [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B) :
    ∀ (m : ℕ) (x : B), D.waveIndex x ≤ m → (D.defect ^ (m + 1)) x = 0 := by
  intro m
  induction m with
  | zero =>
      intro x hx; rw [Nat.zero_add, pow_one]; exact D.annihilation x (by omega)
  | succ m ih =>
      intro x hx
      have hstep : (D.defect ^ (m + 1 + 1)) x = (D.defect ^ (m + 1)) (D.defect x) := by
        rw [pow_succ, Module.End.mul_apply]
      by_cases hz : D.waveIndex x = 0
      · rw [hstep, D.annihilation x hz, map_zero]
      · have hle : D.waveIndex (D.defect x) ≤ m :=
          Nat.le_of_lt_succ (lt_of_lt_of_le (D.recurrence x (by omega)) hx)
        rw [hstep]
        exact ih (D.defect x) hle

/-- **THE TERMINATION THEOREM**: the iterates reach zero in `waveIndex x` steps. -/
theorem defect_iterates_terminate {B : Type*} [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B) (x : B) :
    (D.defect ^ (D.waveIndex x + 1)) x = 0 :=
  defect_iterates_vanish_of_le D (D.waveIndex x) x (Nat.le_refl _)

/-- **BOUNDED WAVE INDEX ⟹ NILPOTENCE** (the telescope's nilpotence input,
`GSTOwnerExoticGluing.surjective_return_of_nilpotent`). -/
theorem defect_nilpotent_of_bounded_index {B : Type*} [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B) (hbound : ∃ N, ∀ x, D.waveIndex x ≤ N) :
    IsNilpotent D.defect := by
  obtain ⟨N, hN⟩ := hbound
  exact ⟨N + 1, LinearMap.ext fun x => defect_iterates_vanish_of_le D N x (hN x)⟩

/-! ## §3 The producer discharges the system: the successor fold -/

/-- THE SUCCESSOR-FOLD DEFECT on the surplus-label budget `Fin k → ℚ`: every
live label folds onto its successor; the last falls off the capacity cliff. -/
def successorFold (k : ℕ) : (Fin k → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun x i := if h : (i : ℕ) + 1 < k then x ⟨(i : ℕ) + 1, h⟩ else 0
  map_add' x y := by
    funext i
    show (if h : (i : ℕ) + 1 < k then (x + y) ⟨(i : ℕ) + 1, h⟩ else 0) =
      (if h : (i : ℕ) + 1 < k then x ⟨(i : ℕ) + 1, h⟩ else 0) +
        (if h : (i : ℕ) + 1 < k then y ⟨(i : ℕ) + 1, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    show (if h : (i : ℕ) + 1 < k then (c • x) ⟨(i : ℕ) + 1, h⟩ else 0) =
      (RingHom.id ℚ) c • (if h : (i : ℕ) + 1 < k then x ⟨(i : ℕ) + 1, h⟩ else 0)
    split_ifs <;> simp

/-- The wave index of a budget state: its leading live label plus one. -/
def liveCutoff {k : ℕ} (x : Fin k → ℚ) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => x i ≠ 0)).sup (fun i => (i : ℕ) + 1)

private theorem liveCutoff_ge_of_ne_zero {k : ℕ} (x : Fin k → ℚ)
    (i : Fin k) (hi : x i ≠ 0) : (i : ℕ) + 1 ≤ liveCutoff x := by
  have hmem : i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => x j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  exact Finset.le_sup (f := fun j : Fin k => (j : ℕ) + 1) hmem

/-- **THE FOLD STRICTLY LOWERS THE CUTOFF** while any label is live. -/
theorem liveCutoff_successorFold_lt {k : ℕ} (x : Fin k → ℚ) (hx : 0 < liveCutoff x) :
    liveCutoff (successorFold k x) < liveCutoff x := by
  have hsup : liveCutoff (successorFold k x) ≤ liveCutoff x - 1 := by
    unfold liveCutoff; rw [Finset.sup_le_iff]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hj' : (j : ℕ) + 1 < k
    · have hxj : x ⟨(j : ℕ) + 1, hj'⟩ ≠ 0 := by
        simp only [successorFold, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hj'] at hj
        exact hj
      have h2 : (j : ℕ) + 1 + 1 ≤ liveCutoff x :=
        liveCutoff_ge_of_ne_zero x ⟨(j : ℕ) + 1, hj'⟩ hxj
      show (j : ℕ) + 1 ≤ liveCutoff x - 1
      omega
    · simp only [successorFold, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hj'] at hj
      exact absurd rfl hj
  omega

/-- **THE PRODUCER'S DEFECT IS A CARDINAL WAVE DEFECT**: the successor fold
carries the cutoff measure (its index-zero sector is the zero state). -/
-- `CardinalWaveDefect` is a STRUCTURE carrying data (`defect`, `waveIndex`),
-- so this instance is a data term, not a proof: the `theorem` keyword is
-- rejected ("type of theorem ... is not a proposition"), and downstream files
-- (`GSTExoticLedger`, `GSTExoticDefectOperator`, `GSTCardinalWaveArbitraryV`)
-- consume it as data, e.g. `(successorFold_cardinalWaveDefect k).annihilation`.
def successorFold_cardinalWaveDefect (k : ℕ) :
    CardinalWaveDefect (Fin k → ℚ) where
  defect := successorFold k
  waveIndex := liveCutoff
  annihilation := by
    intro x hx
    have hx0 : x = 0 := by
      funext i
      by_cases hxi : x i = 0
      · exact hxi
      · exfalso
        have h2 := liveCutoff_ge_of_ne_zero x i hxi
        omega
    rw [hx0, map_zero]
  recurrence := fun x hx => liveCutoff_successorFold_lt x hx

/-! ## §4 The permanence law -/

/-- **THE PERMANENT RESERVE**: the owner's quotient read by the permanent
source sector `W` — the cut-repair field of `GSTOwnerExoticGluing.
compose_cut_repair` (`∀ y, y - A y ∈ W`). -/
def reserve {B : Type*} [AddCommGroup B] [Module ℚ B] (W : Submodule ℚ B) :
    B → B ⧸ W := W.mkQ

/-- **THE PERMANENCE LAW**: the reserve is invariant under any cut-repair
defect — `x - E x ∈ W` for every `x` gives `reserve (E x) = reserve x`: the
permanent data survives the defect exactly.  (Worldtrace archetype:
`GSTOwnerWorldtraceSubgroupFusion.weighted_norm_fusion`.) -/
theorem reserve_invariant {B : Type*} [AddCommGroup B] [Module ℚ B]
    (W : Submodule ℚ B) (E : B →ₗ[ℚ] B) (hrepair : ∀ x, x - E x ∈ W) (x : B) :
    reserve W (E x) = reserve W x := by
  have hsub : E x - x ∈ W := by
    rw [show E x - x = -(x - E x) by abel]
    exact W.neg_mem (hrepair x)
  have h0 : W.mkQ (E x) - W.mkQ x = 0 := by
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero W).mpr hsub
  exact sub_eq_zero.mp h0

/-- **TERMINATION MAKES THE RESERVE TOTAL**: a nilpotent cut-repair defect
turns every state into a permanent source (`x - E ^ N x ∈ W` collapses to
`x ∈ W`). -/
theorem reserve_total_of_nilpotent {B : Type*} [AddCommGroup B] [Module ℚ B]
    (W : Submodule ℚ B) (E : B →ₗ[ℚ] B) (hrepair : ∀ x, x - E x ∈ W)
    (hn : IsNilpotent E) : W = ⊤ := by
  obtain ⟨N, hN⟩ := hn
  apply top_unique
  intro y _
  have hkey : ∀ (m : ℕ) (y : B), y - (E ^ m) y ∈ W := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
        intro y
        rw [show (E ^ (m + 1)) y = (E ^ m) (E y) by rw [pow_succ, Module.End.mul_apply],
          show y - (E ^ m) (E y) = (y - E y) + (E y - (E ^ m) (E y)) by abel]
        exact W.add_mem (hrepair y) (ih (E y))
  have hfinal := hkey N y
  rw [hN] at hfinal
  simpa using hfinal

/-! ## §5 The composite: the telescope's nilpotence input -/

/-- **THE COMPOSITE: TERMINATION + PERMANENCE ⟹ THE TELESCOPE**: nilpotence
(the telescope's nilpotence input), satellite surjectivity
(`satellite_sources`), satellite charge-freeness under the carry law
(`satellite_charge_vanishes` — the charge is defect-blind), vanishing of the
carrying charge (`GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing` —
a terminating defect cannot carry a nonzero charge; detection is consigned
to the reserve), and totality of the reserve. -/
theorem defect_telescope_composite {B : Type*} [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B) (hbound : ∃ N, ∀ x, D.waveIndex x ≤ N)
    (W : Submodule ℚ B) (hrepair : ∀ x, x - D.defect x ∈ W)
    {T : Type*} [AddCommGroup T] (delta : B →+ T)
    (hcarry : ∀ b, delta (D.defect b) = delta b) :
    IsNilpotent D.defect ∧
      Function.Surjective (GSTExoticSpaceConstruction.satelliteRead D.defect) ∧
      (∀ b, delta (GSTExoticSpaceConstruction.satelliteRead D.defect b) = 0) ∧
      delta = 0 ∧ W = ⊤ :=
  ⟨defect_nilpotent_of_bounded_index D hbound,
    GSTExoticSpaceConstruction.satellite_sources D.defect
      (defect_nilpotent_of_bounded_index D hbound),
    GSTExoticSpaceConstruction.satellite_charge_vanishes D.defect delta hcarry,
    GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta D.defect
      (defect_nilpotent_of_bounded_index D hbound) hcarry,
    reserve_total_of_nilpotent W D.defect hrepair
      (defect_nilpotent_of_bounded_index D hbound)⟩

#print axioms GSTCardinalDefectTermination.defect_iterates_terminate
#print axioms GSTCardinalDefectTermination.reserve_invariant
#print axioms GSTCardinalDefectTermination.defect_telescope_composite

end GSTCardinalDefectTermination
