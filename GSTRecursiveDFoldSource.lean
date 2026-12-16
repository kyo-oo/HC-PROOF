import GSTPersistentHilbertReturn

/-!
# Recursive D-fold source existence

Owner proposal, 2026-12-08. The recursive D-fold machinery
(`GSTPersistentHilbertReturn.successorFold`, `GSTPersistentDFoldCore`,
`GSTOwnerWorldtraceSubgroupFusion`) is a source-existence engine: each fold
step either mints a new ordinary cycle or strictly grows the charge-free
sector. This module abstracts that engine over the additive layers of the
coefficient doctrine and proves the recursive source-existence law with an
explicit termination bound.

## Ledger

* The recursive source mechanism (`FoldSourceState`): an actual-cycle group
  `A` (an `AddCommGroup` only, never rationalized), the integral read
  `red : A →+ B` into the finite-coefficient read space, the torsion
  Bockstein charge `delta : B →+ T` with `hzero`/`hexact`, the produced-cycle
  lattices `P n : Submodule ℤ A` (the ℤ-span of the cycles minted by step
  `n`), and the charge-free recycled sectors `K n : Submodule ℤ B`.
* The step law (`hstep`) is the geometric input (the owner's fold
  alternative), not a proved theorem: each step either exhibits a cycle in
  `P (n+1)` outside `P n`, or a charge-free direction in `K (n+1)` outside
  `K n`. Strictness is formulated through non-membership witnesses, which
  is the safest submodule-closure form.
* The bookkeeping theorem (`recursive_source_existence`): the first `n`
  fold steps decompose exactly into `prodCount n` cycle-production steps and
  `growCount n` pure charge-free-growth steps.
* The termination bound (`fold_termination_bound`,
  `forced_production_window`): if the charge-free sector has bounded height
  `h` — measured by any dimension function on ℤ-submodules of the read
  space that is monotone and strictly monotone on strict growth — then at
  most `h` of the first `n` steps fail to mint a new cycle. Geometric
  reading: a world with bounded charge recycling is FORCED to produce
  cycles indefinitely; every window of `h + 1` consecutive steps contains a
  cycle-minting step.
* Honesty note: the literal statement "after `h` steps every further step
  mints a new cycle" is false in general, because recycling steps may be
  sparse; the true statement is the window/density form above.
* The operator side (`successorFold_outputs_have_produced_cycle_classes`,
  `fold_step_production_of_escape`, `fold_step_word_realization`): the
  corpus fold operator `successorFold` lands in the rational native frame
  span (`GSTPersistentHilbertReturn.successorFold_range`); when the frame
  span is spanned by cycle classes of produced cycles, every fold output is
  the class of an actual produced cycle, and escape from the previous
  produced sector certifies the production branch of the step law. The
  `strictNativeFrame` hypothesis (span membership of the fold operator in
  the realized letters) makes the fold step an actual word of realized
  correspondences.
-/

open scoped BigOperators

noncomputable section

namespace GSTRecursiveDFoldSource

/-! ## The recursive source datum -/

/-- One fold step's data, bundled over the additive layers of the
coefficient doctrine. `A` is the actual-cycle group (integral lattice,
`AddCommGroup` only), `B` the finite-coefficient read space, `T` the
torsion charge group. `P n` is the ℤ-span of the cycles produced by step
`n`; `K n` is the charge-free recycled sector after step `n`. -/
structure FoldSourceState (A B T : Type*) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] where
  /-- The integral read of actual cycles into the read space. -/
  red : A →+ B
  /-- The torsion Bockstein charge on the read space. -/
  delta : B →+ T
  /-- Actual cycles carry no charge. -/
  hzero : ∀ a : A, delta (red a) = 0
  /-- Every uncharged read lifts to an actual cycle. -/
  hexact : ∀ b : B, delta b = 0 → ∃ a : A, red a = b
  /-- The lattice span of cycles produced by fold step `n`. -/
  P : ℕ → Submodule ℤ A
  /-- The charge-free recycled sector after fold step `n`. -/
  K : ℕ → Submodule ℤ B
  /-- Produced cycles accumulate. -/
  hPmono : ∀ n : ℕ, P n ≤ P (n + 1)
  /-- Recycled directions accumulate. -/
  hKmono : ∀ n : ℕ, K n ≤ K (n + 1)
  /-- The recycled sector is charge-free. -/
  hKfree : ∀ n : ℕ, ∀ b ∈ K n, delta b = 0
  /-- The fold alternative — the geometric input of the recursive D-fold
  source construction: each step either mints a cycle outside the
  previously produced lattice, or exhibits a charge-free direction outside
  the previously recycled sector. -/
  hstep : ∀ n : ℕ, (∃ a : A, a ∈ P (n + 1) ∧ a ∉ P n) ∨
    (∃ b : B, b ∈ K (n + 1) ∧ b ∉ K n)

variable {A B T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]

/-- A production step: a cycle appears that no earlier step had produced. -/
def isProdStep (S : FoldSourceState A B T) (n : ℕ) : Prop :=
  ∃ a : A, a ∈ S.P (n + 1) ∧ a ∉ S.P n

/-- A recycling step: a charge-free direction appears that no earlier
step had recycled. -/
def isGrowStep (S : FoldSourceState A B T) (n : ℕ) : Prop :=
  ∃ b : B, b ∈ S.K (n + 1) ∧ b ∉ S.K n

open Classical in
/-- Number of cycle-production steps among the first `n` fold steps. -/
def prodCount (S : FoldSourceState A B T) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prodCount S n + if isProdStep S n then 1 else 0

open Classical in
/-- Number of pure charge-free-growth steps among the first `n` fold
steps (a step counts here only when it mints no new produced cycle). -/
def growCount (S : FoldSourceState A B T) : ℕ → ℕ
  | 0 => 0
  | n + 1 => growCount S n + if ¬ isProdStep S n ∧ isGrowStep S n then 1 else 0

open Classical in
/-- Recurrence for the production-step count. -/
theorem prodCount_succ (S : FoldSourceState A B T) (n : ℕ) :
    prodCount S (n + 1) = prodCount S n + if isProdStep S n then 1 else 0 :=
  rfl

open Classical in
/-- Recurrence for the pure-growth-step count. -/
theorem growCount_succ (S : FoldSourceState A B T) (n : ℕ) :
    growCount S (n + 1) = growCount S n +
      if ¬ isProdStep S n ∧ isGrowStep S n then 1 else 0 :=
  rfl

open Classical in
/-- The empty prefix has no pure growth steps. -/
theorem growCount_zero (S : FoldSourceState A B T) : growCount S 0 = 0 := rfl

/-! ## The recursive source-existence law -/

/-- The bookkeeping theorem: the first `n` fold steps decompose exactly
into cycle-production steps and pure charge-free-growth steps. By the
step law every step is one or the other, and a step that both produces
and grows is booked as a production step. -/
theorem recursive_source_existence (S : FoldSourceState A B T) (n : ℕ) :
    prodCount S n + growCount S n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hp : isProdStep S n
    · rw [prodCount_succ, growCount_succ, if_pos hp,
        if_neg (fun hq => hq.1 hp)]
      omega
    · have hg : isGrowStep S n := by
        rcases S.hstep n with hp' | hg
        · exact absurd hp' hp
        · exact hg
      rw [prodCount_succ, growCount_succ, if_neg hp, if_pos ⟨hp, hg⟩]
      omega

/-- Every element of the charge-free sector is the read of an actual
cycle: recycling never leaves the integral lattice. -/
theorem charge_free_sector_reads (S : FoldSourceState A B T) (n : ℕ)
    {b : B} (hb : b ∈ S.K n) : ∃ a : A, S.red a = b :=
  S.hexact b (S.hKfree n b hb)

/-- Reads of produced cycles are charge-free. -/
theorem produced_reads_charge_free (S : FoldSourceState A B T) (n : ℕ)
    {a : A} (ha : a ∈ S.P n) : S.delta (S.red a) = 0 :=
  S.hzero a

/-- A recycling step also mints an actual cycle: the new charge-free
direction is the read of an actual cycle not previously readable in the
recycled sector. -/
theorem grow_step_yields_new_readable_cycle (S : FoldSourceState A B T)
    (n : ℕ) (hg : isGrowStep S n) :
    ∃ a : A, S.red a ∈ S.K (n + 1) ∧ S.red a ∉ S.K n := by
  obtain ⟨b, hb, hb'⟩ := hg
  obtain ⟨a, ha⟩ := S.hexact b (S.hKfree (n + 1) b hb)
  exact ⟨a, by rw [ha]; exact hb, by rw [ha]; exact hb'⟩

/-- Every fold step mints an actual cycle: either a strictly new produced
cycle, or a cycle whose read is a strictly new charge-free direction. -/
theorem every_step_mints_a_cycle (S : FoldSourceState A B T) (n : ℕ) :
    (∃ a : A, a ∈ S.P (n + 1) ∧ a ∉ S.P n) ∨
      (∃ a : A, S.red a ∈ S.K (n + 1) ∧ S.red a ∉ S.K n) := by
  rcases S.hstep n with hp | hg
  · exact Or.inl hp
  · exact Or.inr (grow_step_yields_new_readable_cycle S n hg)

/-! ## The termination bound

The geometric input is a dimension (height) function on the ℤ-submodules
of the read space. `dim_mono` makes it monotone; `dim_strict` makes it
strictly monotone on strict submodule growth. It is instantiated by the
rank of the charge-free sector when the read space carries a finite
coefficient field structure. -/
variable (S : FoldSourceState A B T)

/-- The number of pure charge-free-growth steps is bounded by the charge
height: each such step strictly grows the sector. -/
theorem growCount_le_charge_height
    (dim : Submodule ℤ B → ℕ)
    (dim_mono : ∀ U V : Submodule ℤ B, U ≤ V → dim U ≤ dim V)
    (dim_strict : ∀ U V : Submodule ℤ B, U ≤ V → (∃ b : B, b ∈ V ∧ b ∉ U) →
      dim U < dim V) :
    ∀ n : ℕ, growCount S n + dim (S.K 0) ≤ dim (S.K n) := by
  intro n
  induction n with
  | zero => simp [growCount_zero]
  | succ n ih =>
    by_cases hq : ¬ isProdStep S n ∧ isGrowStep S n
    · have hle : S.K n ≤ S.K (n + 1) := S.hKmono n
      obtain ⟨b, hb, hb'⟩ := hq.2
      have hlt : dim (S.K n) < dim (S.K (n + 1)) :=
        dim_strict _ _ hle ⟨b, hb, hb'⟩
      rw [growCount_succ, if_pos hq]
      omega
    · have hle : dim (S.K n) ≤ dim (S.K (n + 1)) :=
        dim_mono _ _ (S.hKmono n)
      rw [growCount_succ, if_neg hq]
      omega

/-- At most `h` steps can be pure charge-free-growth steps when the
charge-free sector has height at most `h`. -/
theorem growth_steps_bounded
    (dim : Submodule ℤ B → ℕ) (h : ℕ)
    (dim_mono : ∀ U V : Submodule ℤ B, U ≤ V → dim U ≤ dim V)
    (dim_strict : ∀ U V : Submodule ℤ B, U ≤ V → (∃ b : B, b ∈ V ∧ b ∉ U) →
      dim U < dim V)
    (dim_bound : ∀ n : ℕ, dim (S.K n) ≤ h) :
    ∀ n : ℕ, growCount S n ≤ h := by
  intro n
  have h1 := growCount_le_charge_height S dim dim_mono dim_strict n
  have h2 := dim_bound n
  omega

/-- The termination bound: in a world whose charge-free sector has
bounded height `h`, at most `h` of the first `n` fold steps fail to mint
a new cycle. This is the source-existence content of the recursive
D-folds: bounded charge recycling forces cycle production. -/
theorem fold_termination_bound
    (dim : Submodule ℤ B → ℕ) (h : ℕ)
    (dim_mono : ∀ U V : Submodule ℤ B, U ≤ V → dim U ≤ dim V)
    (dim_strict : ∀ U V : Submodule ℤ B, U ≤ V → (∃ b : B, b ∈ V ∧ b ∉ U) →
      dim U < dim V)
    (dim_bound : ∀ n : ℕ, dim (S.K n) ≤ h)
    (n : ℕ) : n ≤ prodCount S n + h := by
  have h1 := recursive_source_existence S n
  have h2 := growth_steps_bounded S dim h dim_mono dim_strict dim_bound n
  omega

/-- Deficit form of the termination bound: the number of steps without a
new produced cycle is at most the charge height. -/
theorem production_deficit_bounded
    (dim : Submodule ℤ B → ℕ) (h : ℕ)
    (dim_mono : ∀ U V : Submodule ℤ B, U ≤ V → dim U ≤ dim V)
    (dim_strict : ∀ U V : Submodule ℤ B, U ≤ V → (∃ b : B, b ∈ V ∧ b ∉ U) →
      dim U < dim V)
    (dim_bound : ∀ n : ℕ, dim (S.K n) ≤ h)
    (n : ℕ) : n - prodCount S n ≤ h := by
  have h1 := fold_termination_bound S dim h dim_mono dim_strict dim_bound n
  omega

/-- Interval form of the growth count: if every step in a window is a pure
charge-free-growth step, the count grows over the whole window. -/
theorem growCount_interval_lower (k n : ℕ)
    (hall : ∀ m, n ≤ m → m < n + k → ¬ isProdStep S m ∧ isGrowStep S m) :
    k + growCount S n ≤ growCount S (n + k) := by
  revert hall
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hall
    have h1 : k + growCount S n ≤ growCount S (n + k) :=
      ih (fun m hm hm' => hall m hm (by omega))
    have hq : ¬ isProdStep S (n + k) ∧ isGrowStep S (n + k) :=
      hall (n + k) (by omega) (by omega)
    show k + 1 + growCount S n ≤ growCount S (n + k + 1)
    rw [growCount_succ, if_pos hq]
    omega

/-- The forced-production window: when the charge-free sector has height
at most `h`, every window of `h + 1` consecutive fold steps contains a
cycle-minting step. A world with bounded charge recycling cannot stall. -/
theorem forced_production_window
    (dim : Submodule ℤ B → ℕ) (h : ℕ)
    (dim_mono : ∀ U V : Submodule ℤ B, U ≤ V → dim U ≤ dim V)
    (dim_strict : ∀ U V : Submodule ℤ B, U ≤ V → (∃ b : B, b ∈ V ∧ b ∉ U) →
      dim U < dim V)
    (dim_bound : ∀ n : ℕ, dim (S.K n) ≤ h)
    (n : ℕ) : ∃ m, n ≤ m ∧ m ≤ n + h ∧ isProdStep S m := by
  by_contra H
  push_neg at H
  have hall : ∀ m, n ≤ m → m < n + (h + 1) →
      ¬ isProdStep S m ∧ isGrowStep S m := by
    intro m hm hm'
    refine ⟨H m hm (by omega), ?_⟩
    rcases S.hstep m with hp | hg
    · exact absurd hp (H m hm (by omega))
    · exact hg
  have hI := growCount_interval_lower S (h + 1) n hall
  have hB := growth_steps_bounded S dim h dim_mono dim_strict dim_bound
    (n + (h + 1))
  omega

/-! ## The composition with the corpus fold engine -/

/-- Operator-side composition: the corpus successor fold
(`GSTPersistentHilbertReturn.successorFold`) confines every output to the
rational native frame span (`successorFold_range`). If every element of
that frame span is the class of an actual produced cycle, then every fold
output is the class of an actual produced cycle at the same step. Here `F`
is the OUTPUT-side rational Hodge fiber (doctrine layer 6); the cycles
themselves stay in the integral lattice `A`. -/
theorem successorFold_outputs_have_produced_cycle_classes
    (S : FoldSourceState A B T) (n : ℕ)
    {F : Type*} [AddCommGroup F] [Module ℚ F] (cl : A →+ F)
    (d : ℕ) (v : Fin (d + 1) → F) (ell : Fin (d + 1) → F →ₗ[ℚ] ℚ)
    (hframe : ∀ y ∈ Submodule.span ℚ (Set.range v),
      ∃ a : A, a ∈ S.P n ∧ cl a = y)
    (x : F) :
    ∃ a : A, a ∈ S.P n ∧
      cl a = GSTPersistentHilbertReturn.successorFold d v ell x :=
  hframe _ (GSTPersistentHilbertReturn.successorFold_range d v ell x)

/-- If one fold output escapes the classes of all previously produced
cycles, the step is a production step of the datum. This is the honest
bridge between the operator side (the corpus fold) and the lattice side
(the step law `hstep`). -/
theorem fold_step_production_of_escape
    (S : FoldSourceState A B T) (n : ℕ)
    {F : Type*} [AddCommGroup F] [Module ℚ F] (cl : A →+ F)
    (d : ℕ) (v : Fin (d + 1) → F) (ell : Fin (d + 1) → F →ₗ[ℚ] ℚ)
    (hframe : ∀ y ∈ Submodule.span ℚ (Set.range v),
      ∃ a : A, a ∈ S.P (n + 1) ∧ cl a = y)
    (x : F)
    (hesc : ∀ b ∈ S.P n,
      cl b ≠ GSTPersistentHilbertReturn.successorFold d v ell x) :
    isProdStep S n := by
  obtain ⟨a, haP, hacl⟩ :=
    successorFold_outputs_have_produced_cycle_classes S (n + 1) cl d v ell
      hframe x
  refine ⟨a, haP, ?_⟩
  intro haPrev
  exact hesc a haPrev hacl

/- The corpus-level composition: the `strictNativeFrame` hypothesis —
membership of the successor fold operator in the rational span of the
Hodge operators of the realized letters — realizes the fold step as an
actual word of realized closed correspondences. This is the operator-side
supply of the step law at the abstract level. -/
open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
  {p : ℕ}

/-- The corpus-level composition: if the successor fold operator lies in
the rational span of the Hodge operators of the realized letters (the
`GSTPersistentHilbertReturn.strictNativeFrame` hypothesis `hT`), then the
fold step is realized by an actual word of genuine realized closed
correspondences. This is the operator-side supply of the step law at the
abstract level. -/
theorem fold_step_word_realization
    (d : ℕ) (v : Fin (d + 1) → ClassicalHodgeFiber V H p)
    (ell : Fin (d + 1) → ClassicalHodgeFiber V H p →ₗ[ℚ] ℚ)
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hT : GSTPersistentHilbertReturn.successorFold d v ell ∈
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i)))) :
    ∃ W : RealizedCorrespondenceWord V H p, ∀ x : ClassicalHodgeFiber V H p,
      (realizedWordPair W).cohomologyOperator x.1 =
        (GSTPersistentHilbertReturn.successorFold d v ell x).1 :=
  GSTHodgeProofSpine.word_of_mem_realized_span R hR _ hT

#check FoldSourceState
#check recursive_source_existence
#check every_step_mints_a_cycle
#check fold_termination_bound
#check production_deficit_bounded
#check forced_production_window
#check successorFold_outputs_have_produced_cycle_classes
#check fold_step_production_of_escape
#check fold_step_word_realization

#print axioms recursive_source_existence
#print axioms every_step_mints_a_cycle
#print axioms fold_termination_bound
#print axioms production_deficit_bounded
#print axioms forced_production_window
#print axioms successorFold_outputs_have_produced_cycle_classes
#print axioms fold_step_production_of_escape
#print axioms fold_step_word_realization

end GSTRecursiveDFoldSource
