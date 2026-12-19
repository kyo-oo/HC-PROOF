import GSTPersistentDFoldCore
import GSTDFoldSupportExistence

/-!
# GST genuine birth coverage (obligation B — surgical retry R4-B-1r)

The surgical replacement of the over-scoped draft formerly at this path
(prior version preserved in git; nothing imported it). One law, one
stability theorem, and the hole-packet corollary.

## The genuine content

`GSTDFoldSupportExistence.dfold_support_existence` is definitional
bookkeeping: the uniform finite support it exhibits is the initial
packet's own support, permanent along the run by
`GSTPersistentDFold.Program.run_permanent` (GSTPersistentDFoldCore.lean:176).
The genuine content of a birth law is span-level, not support-level:
`GenuineBirthCoverage.cover` says the new wave contributed by each fold
step lies in the span of the step's OWN source letters.

## Why the stability theorem tracks the extracted birth

The literal run wave `(nativeRun schedule x N).2.2 - x.2.2` is NOT in
the source span in general: every step also adds the FOLDED old wave
`nativeFold d (old wave)` and the reserve, and `nativeFold` is an
arbitrary module endomorphism that can move elements out of any span.
The genuine run-level statement is therefore about the per-step
extracted birth `(nativeStep d x).2.2 - nativeFold d x.2.2 - x.2.1`,
which `GSTPersistentDFold.Program.extract_source`
(GSTPersistentDFoldCore.lean:112) identifies exactly with `birth d x.1`.
`run_wave_in_span` says the TOTAL of these defects over depths `0..N`
lies in the span of the union of the sources along the schedule. By
`run_permanent` the packet sector never changes, so this total is the
run's entire born source content.

The law is genuine, not vacuous: `genuineBirthCoverage` proves EVERY
program satisfies it, via `Program.birth_covers_packet`
(GSTDFoldSupportExistence.lean:98) — the birth of any packet is the
finite combination `∑ i ∈ p.support, p i • source d i` of the step's
own source letters.
-/

open scoped BigOperators

universe u v w x

section SpanHelpers

/-- Membership transport along inclusion of spanning sets. -/
private theorem mem_span_of_subset {A : Type w} [AddCommGroup A] [Module ℚ A]
    {S T : Set A} (h : S ⊆ T) {a : A} (ha : a ∈ Submodule.span ℚ S) :
    a ∈ Submodule.span ℚ T :=
  Submodule.span_mono h ha

/-- The range-indexed union of a family of sets is monotone in the bound. -/
private theorem bUnion_range_subset {A : Type w} (f : ℕ → Set A) {m n : ℕ}
    (h : m ≤ n) : (⋃ k ∈ Finset.range m, f k) ⊆ ⋃ k ∈ Finset.range n, f k := by
  intro a ha
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
  obtain ⟨hk', hak⟩ := Set.mem_iUnion.1 hk
  exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2
    ⟨Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk') h), hak⟩⟩

end SpanHelpers

/-- **Genuine birth coverage.** At every fold `d` and every state `x`, the
part of the new wave that the step genuinely BIRTHS — new wave minus the
folded old wave minus the reserve, which `Program.extract_source`
identifies with `birth d x.1` — lies in the span of the step's own source
letters `range (source d)`. This is the span-level upgrade of the support
bookkeeping (`dfold_support_existence`): a finite support is replaced by
span membership. -/
structure GenuineBirthCoverage {I : Type u} {D : Type v} {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B} (P : GSTPersistentDFold.Program I D A B cl) : Prop where
  /-- The new wave of each fold step lies in the span of the step's own
  source letters (not merely supported on a finite set). -/
  cover : ∀ (d : D) (x : GSTPersistentDFold.Program.State I A),
    (P.nativeStep d x).2.2 - (P.nativeFold d) x.2.2 - x.2.1 ∈
      Submodule.span ℚ (Set.range (P.source d))

/-- Every program satisfies genuine birth coverage: by
`Program.birth_covers_packet` the birth of any packet is the finite
combination `∑ i ∈ p.support, p i • source d i` of the step's own source
letters, and each letter lies in the span of the source range. The
coverage law is therefore genuine, not an extra assumption. -/
theorem genuineBirthCoverage {I : Type u} {D : Type v} {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B} (P : GSTPersistentDFold.Program I D A B cl) :
    GenuineBirthCoverage P where
  cover d x := by
    rw [P.extract_source, P.birth_covers_packet]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Stability of genuine birth coverage along a run.** At every depth
`N`, the run's total born source content — the sum over depths `0..N` of
the per-step extracted births, each written as the new-wave defect
`new wave - folded old wave - reserve` of the step applied to the run
state — lies in the span of the union of the sources along the schedule.
The proof is induction on `N`; the span additivity is
`Submodule.add_mem`, the depth bump is `Submodule.span_mono` transport
over the monotone range-indexed union. The literal wave
`(nativeRun schedule x N).2.2 - x.2.2` need NOT lie in this span: the
folded old wave and the reserve can escape it. -/
theorem run_wave_in_span {I : Type u} {D : Type v} {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B} (P : GSTPersistentDFold.Program I D A B cl)
    (hcov : GenuineBirthCoverage P) (schedule : ℕ → D)
    (x : GSTPersistentDFold.Program.State I A) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      ((P.nativeStep (schedule k) (P.nativeRun schedule x k)).2.2
        - P.nativeFold (schedule k) (P.nativeRun schedule x k).2.2
        - (P.nativeRun schedule x k).2.1)
      ∈ Submodule.span ℚ
        (⋃ k ∈ Finset.range (N + 1), Set.range (P.source (schedule k))) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      P.extract_source, P.run_permanent]
    have hb := hcov.cover (schedule 0) x
    rw [P.extract_source] at hb
    exact mem_span_of_subset
      (fun a ha => Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega), ha⟩⟩)
      hb
  | succ N ih =>
    have hb := hcov.cover (schedule (N + 1)) x
    rw [P.extract_source] at hb
    rw [Finset.sum_range_succ, P.extract_source, P.run_permanent]
    apply Submodule.add_mem
    · exact mem_span_of_subset
        (bUnion_range_subset (fun k => Set.range (P.source (schedule k))) (by omega)) ih
    · exact mem_span_of_subset
        (fun a ha =>
          Set.mem_iUnion.2 ⟨N + 1, Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega), ha⟩⟩)
        hb

/-- **Per-depth wave defect.** The depth-`N + 1` new wave of the run,
minus the folded depth-`N` wave and minus the reserve — the part that is
genuinely born at that depth — lies in the union span of the sources met
up to depth `N`. This is the single-step reading of `run_wave_in_span`;
the folded and reserve parts are exactly what the span claim does NOT
cover. -/
theorem run_step_defect_in_span {I : Type u} {D : Type v} {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B} (P : GSTPersistentDFold.Program I D A B cl)
    (hcov : GenuineBirthCoverage P) (schedule : ℕ → D)
    (x : GSTPersistentDFold.Program.State I A) (N : ℕ) :
    (P.nativeRun schedule x (N + 1)).2.2
      - P.nativeFold (schedule N) (P.nativeRun schedule x N).2.2
      - (P.nativeRun schedule x N).2.1
      ∈ Submodule.span ℚ
        (⋃ k ∈ Finset.range (N + 1), Set.range (P.source (schedule k))) := by
  have hb := hcov.cover (schedule N) (P.nativeRun schedule x N)
  rw [P.extract_source, P.run_permanent] at hb
  simp only [GSTPersistentDFold.Program.nativeRun]
  rw [P.extract_source, P.run_permanent]
  exact mem_span_of_subset
    (fun a ha => Set.mem_iUnion.2 ⟨N, Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega), ha⟩⟩)
    hb

/-- **Corollary (hole packets, per fold).** The genuine version of
`GSTDFoldSupportExistence.dfold_holePacket_support_existence`: the birth
of every hole packet lies in the span of the fold's own source letters —
span membership, not merely "supported on some finite set". One line:
`cover` at the state whose packet is the hole packet and whose two memory
components are zero. -/
theorem holePacket_birth_in_span {I : Type u} {D : Type v} {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B} (P : GSTPersistentDFold.Program I D A B cl)
    (hcov : GenuineBirthCoverage P) (d : D)
    (s : GSTNCohomology.NShape) (label : Fin s.holes → I)
    (c : GSTNCohomologyV3.HoleCoordinates s) :
    P.birth d (GSTPersistentDFold.Program.holePacket s label c) ∈
      Submodule.span ℚ (Set.range (P.source d)) := by
  have h := hcov.cover d (GSTPersistentDFold.Program.holePacket s label c, (0, 0))
  rwa [P.extract_source] at h

/-- **Corollary (hole packets, at every depth).** Along any schedule, at
depth `N` the birth of every hole packet under the depth-`N` fold lies
in the span of the union of the sources met up to depth `N`. -/
theorem run_holePacket_birth_in_span {I : Type u} {D : Type v} {A : Type w} {B : Type x}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B} (P : GSTPersistentDFold.Program I D A B cl)
    (hcov : GenuineBirthCoverage P) (schedule : ℕ → D) (N : ℕ)
    (s : GSTNCohomology.NShape) (label : Fin s.holes → I)
    (c : GSTNCohomologyV3.HoleCoordinates s) :
    P.birth (schedule N) (GSTPersistentDFold.Program.holePacket s label c) ∈
      Submodule.span ℚ
        (⋃ k ∈ Finset.range (N + 1), Set.range (P.source (schedule k))) := by
  exact mem_span_of_subset
    (fun a ha => Set.mem_iUnion.2 ⟨N, Set.mem_iUnion.2 ⟨Finset.mem_range.2 (by omega), ha⟩⟩)
    (holePacket_birth_in_span P hcov (schedule N) s label c)
