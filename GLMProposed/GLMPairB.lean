/-
GLM-PROPOSED (Wave 2, pair B, builder). UNCHECKED. Not part of kyo-oo/HC-PROOF and
not compiled against its pinned toolchain (leanprover/lean4:v4.33.0-rc2).
Mathlib is the only dependency. No `sorry`, `admit`, `native_decide`, axiom, or
altered target. Nothing below is an owner statement.

Purpose: the exact reduction that would turn the forced-two / conic-exchange birth
(a per-target cycle) into ONE word and ONE seed fixed before the target.

What the repository's forced-two modules actually deliver (all `research/archive`):

* `GSTNativeForcedTwoWorldtrace.actual_source_of_mod3_span`
  (GSTNativeForcedTwoWorldtrace.lean:95-104): from a whole-pulse family
  `P : BitAddress n → A` whose class reads have the tensor-mask form (`hP`) and
  whose latent digits span mod 3 (`hspan`), the class map `cl : A →ₗ[ℚ] M` is
  SURJECTIVE. The cycle it produces for a target `y` is a rational combination of
  the recovered branches `Z t`, each of which is an integer combination of the
  whole pulses (`native_branch_of_whole_reads`, :36-51). So the birth has the form
  `∀ y, ∃ x ∈ span ℚ (range P), cl x = y` — a cycle for each target, no letter.
* `GSTNativeForcedTwoCutAlgebra.quadCRT` (GSTNativeForcedTwoCutAlgebra.lean:229-232):
  a ring isomorphism `R⧸quadIdeal x a ≃+* ∀ s, R⧸signIdeal x a s`. No cycle, no
  operator on cycles, no correspondence.
* `GSTNativeConicExchange.conic_divergence` / `.positive_no_return`
  (GSTNativeConicExchange.lean:26-50): a finite identity on the eight-element
  `Pattern` type; `divg = -6 * parity` (independently re-checked arithmetically).

The lemmas below isolate the one missing link (`hP` in the main lemma): the whole
pulses must already lie in the native Krylov span of ONE seed under ONE honest
letter. The forced-two modules produce no letter, so this is exactly the gap.
-/

import Mathlib

set_option maxHeartbeats 400000

namespace GLMPairB

/-! ## 1. Honest letters (verbatim shape of `GLMSingleWord.HonestLetter`) -/

section Honest

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- An honest letter: a cycle operator and a cohomology operator commuting with `cl`. -/
structure HonestLetter (cl : C →ₗ[ℚ] F) where
  cyc : C →ₗ[ℚ] C
  coh : F →ₗ[ℚ] F
  natural : cl ∘ₗ cyc = coh ∘ₗ cl

variable (cl : C →ₗ[ℚ] F) (T : HonestLetter cl)

/-- Native orbit of a seed cycle under the letter. -/
def nativeOrbit (z : C) : ℕ → C
  | 0 => z
  | n + 1 => T.cyc (nativeOrbit z n)

/-- Hodge orbit of the seed's class. -/
def hodgeOrbit (z : C) : ℕ → F
  | 0 => cl z
  | n + 1 => T.coh (hodgeOrbit z n)

theorem hodgeOrbit_eq (z : C) (n : ℕ) :
    hodgeOrbit cl T z n = cl (nativeOrbit cl T z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [hodgeOrbit, nativeOrbit, ih]
      exact (LinearMap.congr_fun T.natural (nativeOrbit cl T z n)).symm

/-- The class map carries the native Krylov span onto the Hodge Krylov span. -/
theorem map_span_nativeOrbit (z : C) :
    Submodule.map cl (Submodule.span ℚ (Set.range (nativeOrbit cl T z))) =
      Submodule.span ℚ (Set.range (hodgeOrbit cl T z)) := by
  have himg : cl '' Set.range (nativeOrbit cl T z) =
      Set.range (hodgeOrbit cl T z) := by
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨w, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (hodgeOrbit_eq cl T z n).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨nativeOrbit cl T z n, ⟨n, rfl⟩, (hodgeOrbit_eq cl T z n).symm⟩
  rw [Submodule.map_span, himg]

end Honest

/-! ## 2. The reduction: a forced-two birth inside one Krylov span is a common word -/

section Reduction

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- **GLM-PROPOSED law (the smallest bridge).**  `hbirth` is the forced-two birth in
span form: every class of the fibre `Fib` is the class of some rational combination
of the whole pulses `P`.  `hP` is the missing link: each whole pulse already lies in
the native Krylov span of ONE seed `z` under ONE honest letter `T`.  Then the Hodge
orbit of `(T, z)` spans `Fib`.  The word `T` and the seed `z` are fixed BEFORE the
target `y`; only the combination coefficients depend on `y`. -/
theorem fibre_le_span_hodgeOrbit_of_forcedTwoBirth
    (cl : C →ₗ[ℚ] F) (T : HonestLetter cl) (z : C) (Fib : Submodule ℚ F)
    {ι : Type*} (P : ι → C)
    (hbirth : ∀ y ∈ Fib, ∃ x ∈ Submodule.span ℚ (Set.range P), cl x = y)
    (hP : ∀ s, P s ∈ Submodule.span ℚ (Set.range (nativeOrbit cl T z))) :
    Fib ≤ Submodule.span ℚ (Set.range (hodgeOrbit cl T z)) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hbirth y hy
  have hle : Submodule.span ℚ (Set.range P) ≤
      Submodule.span ℚ (Set.range (nativeOrbit cl T z)) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hP)
  have hmem : y ∈ Submodule.map cl
      (Submodule.span ℚ (Set.range (nativeOrbit cl T z))) := by
    rw [← hxy]
    exact Submodule.mem_map_of_mem (hle hx)
  rwa [map_span_nativeOrbit cl T z] at hmem

/-- The finite-combination spelling of `hbirth` (the form in which
`GSTNativeForcedTwoPulseReturn.forced_two_actual_span_of_mod3` states its
surjectivity: `L (∑ t, w t • Z t) = y`). -/
theorem exists_combination_of_mem_span {ι : Type*} [Fintype ι] (P : ι → C)
    {x : C} (hx : x ∈ Submodule.span ℚ (Set.range P)) :
    ∃ w : ι → ℚ, ∑ s, w s • P s = x := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      refine ⟨fun t => if t = s then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
      · simp
      · intro t _ ht
        simp [ht]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨w, hw⟩ := ihx
      obtain ⟨v, hv⟩ := ihy
      refine ⟨w + v, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hw, hv]
  | smul a x _ ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨fun t => a * w t, ?_⟩
      simp only
      calc ∑ s, (a * w s) • P s = ∑ s, a • (w s • P s) :=
              Finset.sum_congr rfl fun s _ => smul_smul _ _ _
        _ = a • ∑ s, w s • P s := (Finset.smul_sum _ _ _).symm
        _ = a • x := by rw [hw]

end Reduction

/-! ## 3. The conic-exchange read slot is unconstrained -/

section Conic

/-- **GLM-PROPOSED law.**  The conclusion `∃ b, q b ≠ 0` of
`GSTNativeContactExchangePotential.monotone_exchange_hit` is a tautology unless the
read `q` is constrained independently of the divergence: a constant read `q ≡ 1`
always satisfies the factoring hypothesis `divg = D * m * q`.  At the eight
patterns `divg = (3/4) * (∑ b, contact a b * parity b)` with `∑ b, contact a b *
parity b = -8 * parity a` (`conic_divergence`, `conic_signed_row`), and `parity`
never vanishes, so the Lean identity supplies no separation of classes. -/
theorem monotone_exchange_hit_vacuous_at_constant_read
    {B : Type*} (divg D m : B → ℚ) (h : ∀ b, divg b = D b * m b) :
    ∃ q : B → ℚ, (∀ b, divg b = D b * m b * q b) ∧ ∀ b, q b ≠ 0 := by
  refine ⟨fun _ => 1, fun b => by rw [h b, mul_one], fun b => one_ne_zero⟩

/-- Parity on `Bool × Bool × Bool` is `±1`, hence never zero. -/
theorem parity_ne_zero (a : Bool × Bool × Bool) :
    (if a.1 then (-1 : ℚ) else 1) * (if a.2.1 then (-1 : ℚ) else 1) *
      (if a.2.2 then (-1 : ℚ) else 1) ≠ 0 := by
  rcases a with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> norm_num

end Conic

#print axioms hodgeOrbit_eq
#print axioms map_span_nativeOrbit
#print axioms fibre_le_span_hodgeOrbit_of_forcedTwoBirth
#print axioms exists_combination_of_mem_span
#print axioms monotone_exchange_hit_vacuous_at_constant_read
#print axioms parity_ne_zero

end GLMPairB

/-! ## 4. The repo-typed instantiation (NOT compiled; stated for the record only)

Against the repository's actual definitions the main lemma reads, at a chart
`(V, p)` with `H := GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp V`:

    theorem glmpairB_forcedTwo_common_word (inp : ClassicalG0Inputs)
        (V : SmoothProjectiveComplexScheme) (p : ℕ)
        (W : RealizedCorrespondenceWord V H p)
        (Z : codimensionCycles V.X p)
        (hZh : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
        {ι : Type} (P : ι → codimensionCycles V.X p)
        (hbirth : ∀ y ∈ (rationalHodgeSubspace (H.hodgeBigrading p)),
            ∃ x ∈ Submodule.span ℚ (Set.range P), H.cycleClass p x = y)
        (hP : ∀ s, P s ∈ Submodule.span ℚ (Set.range (fun n : ℕ =>
            (realizedWordPair W).cycleOperator^[n] Z))) :
        ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic

with `C := { word := W, word_hodge := …, seedCycle := Z, seed_hodge := hZh }`; the
letter `T` is `(realizedWordPair W).cycleOperator` / `.cohomologyOperator` paired by
`CycleClassOperatorPair.cycleClass_natural`, which is `HonestLetter.natural` for
`cl := H.cycleClass p`.  The forced-two modules supply `hbirth` ONLY from a supplied
pulse family `P`, supplied digits `c`, the read hypothesis `hP` (their name) and the
mod-3 span `hspan`; they supply no `W`.  So the first missing link is `W` with `hP`.
-/
