/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W23)
GLMS37W23.lean — the commutator law behind a detected native output escaping the prior span
(Boss's task C.23, abstract form).

Self-contained: `import Mathlib` only (Mathlib v4.33.0-rc2), no repository import.
Written in a sandbox WITHOUT a Lean toolchain: this file has never been compiled.
Label: ABSTRACT-LEAN-UNCHECKED. No placeholders, no decision procedures, no new axiom.

Abstract content. `F` is a ℚ-vector space (one chart's rational Hodge fiber), `K : Submodule ℚ F`
the prior span (the repository's `Submodule.span ℚ (Set.range C.hodgeOrbit)`), `A B W T` operators
`F →ₗ[ℚ] F` (cohomology operators of challenger folds and of the old word), `Lic` an abstract
licence (the repository's `RealizedCorrespondenceWord`; it plays no role in the proofs, which is
the point of (f)). Theorems are tagged (a)–(f) as in the task. `invariant_of_commute_of_hit` is
the bridge to the repository's hypotheses `f`, `g`. The last theorems connect the detected output
to the rank-one licensed transfers `transferPair` of `GSTSWordFusion.lean:557-564`.
-/
import Mathlib

namespace GLMS37W23

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- `W` preserves the prior span `K`. -/
def Invariant (K : Submodule ℚ F) (W : F →ₗ[ℚ] F) : Prop := ∀ x ∈ K, W x ∈ K

/-- The commutator, unfolded at one point. -/
theorem commutator_apply (A B : F →ₗ[ℚ] F) (x : F) :
    (A * B - B * A) x = A (B x) - B (A x) := by
  simp only [Module.End.mul_apply, LinearMap.sub_apply]

/-- (a) COMMUTATOR LAW. If both operators preserve the prior span, their commutator lands in the
prior span at every point of the prior span. -/
theorem commutator_mem_of_invariant (K : Submodule ℚ F) (A B : F →ₗ[ℚ] F)
    (hA : Invariant K A) (hB : Invariant K B) : ∀ x ∈ K, (A * B - B * A) x ∈ K := by
  intro x hx
  have hBx : B x ∈ K := hB x hx
  have hAx : A x ∈ K := hA x hx
  have h1 : A (B x) ∈ K := hA (B x) hBx
  have h2 : B (A x) ∈ K := hB (A x) hAx
  rw [commutator_apply]
  exact K.sub_mem h1 h2

/-- (b) Contrapositive of (a) at a point `x` of the prior span: a commutator output outside the
prior span forbids both operators from preserving it. (The hypothesis `x ∈ K` is needed: for
`K = ⊥` every operator preserves `K`, yet two operators may have a nonzero commutator at `x`.) -/
theorem escape_of_nonzero_commutator (K : Submodule ℚ F) (A B : F →ₗ[ℚ] F) {x : F}
    (hx : x ∈ K) (h : (A * B - B * A) x ∉ K) : ¬ (Invariant K A ∧ Invariant K B) := by
  rintro ⟨hA, hB⟩
  exact h (commutator_mem_of_invariant K A B hA hB x hx)

/-- DETECTION IS ESCAPE. A native output at a point of the prior span that is read by a
functional blind on the prior span lies outside the prior span. -/
theorem escape_of_detected (K : Submodule ℚ F) (q : F →ₗ[ℚ] ℚ) (W : F →ₗ[ℚ] F) {x : F}
    (hx : x ∈ K) (hblind : ∀ y ∈ K, q y = 0) (hsee : q (W x) ≠ 0) : W x ∉ K := by
  intro hmem
  exact hsee (hblind (W x) hmem)

/-- A point outside the prior span is read by a rational functional blind on the prior span
(`Submodule.exists_dual_map_eq_bot_of_notMem` in the owner's call shape of
`GSTRelativeGramTrace.lean:102-109`, then the map-image step). -/
theorem detector_of_point (K : Submodule ℚ F) {x : F} (h : x ∉ K) :
    ∃ q : F →ₗ[ℚ] ℚ, q x ≠ 0 ∧ ∀ y ∈ K, q y = 0 := by
  obtain ⟨f, hfx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨f, hfx, fun y hy => ?_⟩
  have hmem : f y ∈ K.map f := ⟨y, hy, rfl⟩
  rw [hmap] at hmem
  exact (Submodule.mem_bot ℚ).mp hmem

/-- (c) DETECTOR. An escaping commutator output is read by a functional vanishing on the prior
span. -/
theorem detector_form (K : Submodule ℚ F) (A B : F →ₗ[ℚ] F) (x : F)
    (h : (A * B - B * A) x ∉ K) :
    ∃ q : F →ₗ[ℚ] ℚ, q ((A * B - B * A) x) ≠ 0 ∧ ∀ y ∈ K, q y = 0 :=
  detector_of_point K h

/-- (d) ESCAPE OF A LICENSED WORD. A licensed word whose native output at a point of the prior
span leaves the prior span is not invariant on it, and the span of its own orbit (the Krylov span
of that point under the word) is not contained in the prior span: it leaves already at `n = 1`. -/
theorem escape_of_hit (Lic : (F →ₗ[ℚ] F) → Prop) (K : Submodule ℚ F) (W : F →ₗ[ℚ] F)
    (hlic : Lic W) {x : F} (hx : x ∈ K) (hout : W x ∉ K) :
    ¬ Invariant K W ∧ ¬ (Submodule.span ℚ (Set.range (fun n => (W ^ n) x)) ≤ K) := by
  have hnot : ¬ Invariant K W := by
    intro hinv
    have hinv' : ∀ y ∈ K, W y ∈ K := hinv
    exact hout (hinv' x hx)
  refine ⟨hnot, fun hs => ?_⟩
  have h1 : (W ^ 1) x ∈ Set.range (fun n => (W ^ n) x) := by
    refine ⟨1, ?_⟩
    simp only [pow_one]
  have h2 : (W ^ 1) x ∈ K := Submodule.span_le.mp hs _ h1
  rw [pow_one] at h2
  exact hout h2

/-- (e) ONE OF TWO ESCAPES. A commutator output outside the prior span forces one of the two
orders to leave the prior span: if both stayed, their difference would stay. (No membership of
`x` is needed.) -/
theorem one_of_two_escapes (K : Submodule ℚ F) (A B : F →ₗ[ℚ] F) {x : F}
    (h : (A * B - B * A) x ∉ K) : A (B x) ∉ K ∨ B (A x) ∉ K := by
  refine Classical.byContradiction fun hboth => h ?_
  have h1 : A (B x) ∈ K := Classical.byContradiction fun h1 => hboth (Or.inl h1)
  have h2 : B (A x) ∈ K := Classical.byContradiction fun h2 => hboth (Or.inr h2)
  rw [commutator_apply]
  exact K.sub_mem h1 h2

/-- The escaping commutator is in particular live: it implies the `≠` form of the repository's
`live` hypothesis, since `0 ∈ K`. The converse fails (`live` allows a nonzero commutator in `K`). -/
theorem live_of_escape (K : Submodule ℚ F) (A B : F →ₗ[ℚ] F) {x : F}
    (h : (A * B - B * A) x ∉ K) : A (B x) ≠ B (A x) := by
  intro heq
  apply h
  rw [commutator_apply, heq, sub_self]
  exact K.zero_mem

/-- (f) A licensed fold whose native output escapes the prior span at one of its points is exactly
a fold that is not invariant on the prior span. -/
theorem fold_is_unlicensed_on_prior_span (Lic : (F →ₗ[ℚ] F) → Prop) (K : Submodule ℚ F)
    {W : F →ₗ[ℚ] F} (hlic : Lic W) : (∃ x ∈ K, W x ∉ K) ↔ ¬ Invariant K W := by
  constructor
  · rintro ⟨x, hx, hout⟩ hinv
    have hinv' : ∀ y ∈ K, W y ∈ K := hinv
    exact hout (hinv' x hx)
  · intro hnot
    by_contra hnone
    apply hnot
    intro x hx
    by_contra hout
    exact hnone ⟨x, hx, hout⟩

/-- Bridge to the repository's hypotheses (`Across T U := ∀ a, U (T a) = T (U a)`). An operator
commuting with `T` on all of `F` and mapping the seed into the `T`-orbit span preserves that whole
span. So, once the escape is negated, `f` and `g` of `native_escape` yield the invariance
hypotheses of (a); the repository's `central_read` proves the stronger equality. -/
theorem invariant_of_commute_of_hit (T A : F →ₗ[ℚ] F) (x : ℕ → F)
    (step : ∀ n, x (n + 1) = T (x n)) (hA : ∀ a, A (T a) = T (A a))
    (h0 : A (x 0) ∈ Submodule.span ℚ (Set.range x)) :
    Invariant (Submodule.span ℚ (Set.range x)) A := by
  have hT : ∀ z ∈ Submodule.span ℚ (Set.range x), T z ∈ Submodule.span ℚ (Set.range x) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨n, rfl⟩ := hy
        exact Submodule.subset_span ⟨n + 1, step n⟩
    | zero => rw [map_zero]; exact (Submodule.span ℚ (Set.range x)).zero_mem
    | add a b _ _ ia ib => rw [map_add]; exact (Submodule.span ℚ (Set.range x)).add_mem ia ib
    | smul c a _ ia => rw [map_smul]; exact (Submodule.span ℚ (Set.range x)).smul_mem _ ia
  have hstep : ∀ n, A (x n) ∈ Submodule.span ℚ (Set.range x) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
        rw [step n, hA (x n)]
        exact hT _ ih
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨n, rfl⟩ := hz
      exact hstep n
  | zero => rw [map_zero]; exact (Submodule.span ℚ (Set.range x)).zero_mem
  | add a b _ _ ia ib => rw [map_add]; exact (Submodule.span ℚ (Set.range x)).add_mem ia ib
  | smul c a _ ia => rw [map_smul]; exact (Submodule.span ℚ (Set.range x)).smul_mem _ ia

/-- Rank-one licensed transfers (`transferPair`): the commutator of two detector multiples is a
cross-reading of the two carriers by the two detectors. -/
theorem commutator_smulRight (g g' : F →ₗ[ℚ] ℚ) (β β' : F) (x : F) :
    ((g.smulRight β) * (g'.smulRight β') - (g'.smulRight β') * (g.smulRight β)) x =
      g' x • (g β' • β) - g x • (g' β • β') := by
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smulRight_apply, map_smul,
    smul_smul]

/-- Two transfers built from detectors that vanish at `x` commute at `x`: two transfers built from
detectors blind on the prior span have a trivial commutator at every point of the prior span, so
they never supply the `live` commutator of `native_escape` there. -/
theorem commutator_smulRight_eq_zero_of_blind (g g' : F →ₗ[ℚ] ℚ) (β β' : F) {x : F}
    (hg : g x = 0) (hg' : g' x = 0) :
    ((g.smulRight β) * (g'.smulRight β') - (g'.smulRight β') * (g.smulRight β)) x = 0 := by
  rw [commutator_smulRight, hg, hg']
  simp

#print axioms commutator_apply
#print axioms commutator_mem_of_invariant
#print axioms escape_of_nonzero_commutator
#print axioms escape_of_detected
#print axioms detector_of_point
#print axioms detector_form
#print axioms escape_of_hit
#print axioms one_of_two_escapes
#print axioms live_of_escape
#print axioms fold_is_unlicensed_on_prior_span
#print axioms invariant_of_commute_of_hit
#print axioms commutator_smulRight
#print axioms commutator_smulRight_eq_zero_of_blind

end GLMS37W23
