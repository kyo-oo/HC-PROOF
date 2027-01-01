import GSTSWordFusion
import GSTClassicalHodgeCoherentNativeDescent

/-!
# GLM-PROPOSED — LEAN-UNCHECKED (session 038, W6)

Realizing the signed word `v ↦ r v • cl c` on genuine atoms (assignment 6).

* `PointIdentityToWord V H p` — THE MISSING INPUT, stated as a definition (never an axiom):
  for every read `r` and every actual cycle `c` with Hodge class, SOME owner word
  `W : RealizedCorrespondenceWord V H p` satisfies the point identity
  `T_W (cl (pt x)) = r (cl (pt x)) • cl c` at every genuine codimension-`p` point `x`.
* `word_of_carrier` — a SINGLE genuine carrier `K` with `K.RealizesAmbientOnPoints (r ⊗ cl c)`
  already gives a word with EXACT cohomology operator `r ⊗ cl c` (no `point_adjust` needed).
  This is the owner's letter constructor `⟨K, T, h⟩` plus `operatorPair_cohomology` (rfl).
* `word_eval_of_letters` / `pointIdentityToWord_of_letters` — finitely many carriers whose
  weighted point actions compose to `r ⊗ cl c` give the point identity (matrix-unit supply).
* `licensed_of_pointIdentityToWord` — owner's `point_adjust` (GSTSWordFusion.lean:572-580):
  point identity + ONE realized letter ⇒ `licensed H p (r ⊗ cl c)` (exact operator, Hodge stable).
* `pointCycles_span` / `points_span_top` — the unit point cycles span the whole Stage-2D
  submodule (owner's `finiteNativeEquiv V p`), outside and inside.
* `point_identity_extends` (reproof of W1), `on_range`, `cohomologyOutput_ne_zero`, and
  `exists_deliverable_of_pointIdentityToWord`: the ASSEMBLY THEOREM
  `PointIdentityToWord V H p → DeliverableHolds V H p` (for every `B c` with `cl B ≠ 0`,
  `cl c ≠ 0`, `cl c` Hodge there are a read and a word), the read produced by separation
  on `cl B ≠ 0`. The target is a plain proposition with explicit quantifiers
  (`PointIdentity`, `DeliverableFor`, `DeliverableHolds`), not a structure (universe issue).
-/

open GSTProjectiveOverC
open AlgebraicGeometry
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeCycleOperatorNaturality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeCoherentNativeDescent
open GSTClassicalHodgeFiniteClosedCorrespondence
open GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTPermanentDivision.S

namespace GLMS38W06

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- **THE MISSING INPUT (named `point_identity_to_word`), as a definition.** For every
read `r` and every actual cycle `c` whose class is Hodge there is an owner word `W` whose
cohomology operator realizes `v ↦ r v • cl c` on every GENUINE codimension-`p` point. -/
def PointIdentityToWord (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∀ (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p),
    H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
    ∃ W : RealizedCorrespondenceWord V H p,
      ∀ x : CodimensionPoint V.X p,
        (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
          r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c

/-- **A single carrier realizes the signed word exactly.** If the genuine finite closed
correspondence `K` realizes `r ⊗ cl c` on points, then `W := [(1, ⟨K, r ⊗ cl c, h⟩)]`
has EXACT cohomology operator `r ⊗ cl c`. This is the term W2 named missing (G7). -/
theorem word_of_carrier (K : FiniteClosedCorrespondence V)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (h : K.RealizesAmbientOnPoints (H := H) (LinearMap.smulRight r (H.cycleClass p c))) :
    ∃ W : RealizedCorrespondenceWord V H p,
      (realizedWordPair W).cohomologyOperator = LinearMap.smulRight r (H.cycleClass p c) := by
  have h0 : (realizedWordPair ([] : RealizedCorrespondenceWord V H p)).cohomologyOperator = 0 := rfl
  refine ⟨[(1, ⟨K, LinearMap.smulRight r (H.cycleClass p c), h⟩)], ?_⟩
  change (1 : ℚ) •
      (⟨K, LinearMap.smulRight r (H.cycleClass p c), h⟩ :
        RealizedFiniteClosedCorrespondence V H p).operatorPair.cohomologyOperator +
      (realizedWordPair []).cohomologyOperator = _
  rw [RealizedFiniteClosedCorrespondence.operatorPair_cohomology, one_smul, h0, add_zero]

/-- **Evaluation of a word built from finitely many genuine carriers** on a genuine point. -/
theorem word_eval_of_letters {ι : Type*} (q : ι → ℚ) (K : ι → FiniteClosedCorrespondence V)
    (T : ι → RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p))
    (hK : ∀ i, (K i).RealizesAmbientOnPoints (H := H) (T i)) :
    ∀ (l : List ι) (x : CodimensionPoint V.X p),
      (realizedWordPair (l.map fun i => (q i, ⟨K i, T i, hK i⟩))).cohomologyOperator
          (H.cycleClass p (codimensionPointCycle V.X p x)) =
        (l.map fun i => q i • H.cycleClass p ((K i).nativePointImage p x)).sum := by
  intro l
  induction l with
  | nil =>
    intro x
    change (0 : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)) _ = _
    simp only [LinearMap.zero_apply, List.map_nil, List.sum_nil]
  | cons a l ih =>
    intro x
    -- `RealizesAmbientOnPoints` is stated as `cl (image) = T (cl (point))`; `.symm` orients it
    -- the way the point identity reads it.
    have ha : ((⟨K a, T a, hK a⟩ : RealizedFiniteClosedCorrespondence V H p).cohomologyOperator)
        (H.cycleClass p (codimensionPointCycle V.X p x)) =
        H.cycleClass p ((K a).nativePointImage p x) := (hK a x).symm
    simp only [List.map_cons]
    -- State the cons goal with the scalar applied AFTER the operator (`(a • f) v` is
    -- `a • f v` by `rfl`); `change` checks this definitionally, so no `smul_apply` rewrite.
    change (q a • ((⟨K a, T a, hK a⟩ : RealizedFiniteClosedCorrespondence V H p).operatorPair.cohomologyOperator)
              (H.cycleClass p (codimensionPointCycle V.X p x))) +
        (realizedWordPair (List.map (fun i => (q i, ⟨K i, T i, hK i⟩)) l)).cohomologyOperator
          (H.cycleClass p (codimensionPointCycle V.X p x)) = _
    rw [RealizedFiniteClosedCorrespondence.operatorPair_cohomology, ha, ih x, List.sum_cons]

/-- **Finitely many carriers composing to the signed word on points give the point identity**
(the matrix-unit supply of W3, in the owner's carrier language). -/
theorem pointIdentityToWord_of_letters
    (supply : ∀ (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
      (c : codimensionCycles V.X p), H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ (ι : Type) (l : List ι) (q : ι → ℚ) (K : ι → FiniteClosedCorrespondence V)
        (T : ι → RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
          RationalSingularCohomology H.analytification (2 * p)),
        (∀ i, (K i).RealizesAmbientOnPoints (H := H) (T i)) ∧
        ∀ x : CodimensionPoint V.X p,
          (l.map fun i => q i • H.cycleClass p ((K i).nativePointImage p x)).sum =
            r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c) :
    PointIdentityToWord V H p := by
  intro r c hc
  obtain ⟨ι, l, q, K, T, hK, hsum⟩ := supply r c hc
  exact ⟨l.map fun i => (q i, ⟨K i, T i, hK i⟩),
    fun x => word_eval_of_letters q K T hK l x |>.trans (hsum x)⟩

/-- **One carrier per read is enough** (special case of the letter supply). -/
theorem pointIdentityToWord_of_carrier
    (supply : ∀ (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
      (c : codimensionCycles V.X p), H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ K : FiniteClosedCorrespondence V,
        K.RealizesAmbientOnPoints (H := H) (LinearMap.smulRight r (H.cycleClass p c))) :
    PointIdentityToWord V H p := by
  intro r c hc
  obtain ⟨K, hK⟩ := supply r c hc
  obtain ⟨W, hW⟩ := word_of_carrier K r c hK
  refine ⟨W, fun x => ?_⟩
  rw [hW, LinearMap.smulRight_apply]

/-- **Point identity + one genuine letter ⇒ exact license.** This is the owner's
`point_adjust` (GSTSWordFusion.lean:572-580): the added letter carries `D - A`, which
vanishes on every genuine point class, so the off-range part is FREE DATA, the point
action is NOT changed. Hodge stability follows since `cl c` is Hodge. -/
theorem licensed_of_pointIdentityToWord (hP : PointIdentityToWord V H p)
    (hR : Nonempty (RealizedFiniteClosedCorrespondence V H p))
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hcHodge : H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    licensed H p (LinearMap.smulRight r (H.cycleClass p c)) := by
  obtain ⟨W, hW⟩ := hP r c hcHodge
  obtain ⟨R⟩ := hR
  obtain ⟨W', -, hW'⟩ :=
    GSTSConstructionField.QuantaFlux.Fusion.point_adjust H p
      (LinearMap.smulRight r (H.cycleClass p c)) W R hW
  refine ⟨⟨W', hW'⟩, ?_⟩
  intro y _
  rw [LinearMap.smulRight_apply]
  exact (rationalHodgeSubspace (H.hodgeBigrading p)).smul_mem (r y) hcHodge

/-- **The point identity** of one read `r` and one realized word `W` with the output
cycle `c` (identical to W1's `PointIdentity`). -/
def PointIdentity (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p) (W : RealizedCorrespondenceWord V H p) : Prop :=
  ∀ x : CodimensionPoint V.X p,
    (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
      r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c

/-- **The deliverable for FIXED actual cycles** `B`, `c`: one read that sees `B`, one word
with the point identity (identical to W1's `DeliverableFor`). -/
def DeliverableFor (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) (B c : codimensionCycles V.X p)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (W : RealizedCorrespondenceWord V H p) : Prop :=
  r (H.cycleClass p B) ≠ 0 ∧ PointIdentity V H p r c W

/-- **The typed target** as a proposition (identical to W1's `DeliverableHolds`): for
EVERY actual `B`, `c` with both classes nonzero and `cl c` Hodge there are such `r`, `W`. -/
def DeliverableHolds (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : ℕ) : Prop :=
  ∀ B c : codimensionCycles V.X p, H.cycleClass p B ≠ 0 → H.cycleClass p c ≠ 0 →
    H.cycleClass p c ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
    ∃ r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
      ∃ W : RealizedCorrespondenceWord V H p, DeliverableFor V H p B c r W

/-- **Separation:** a nonzero class has a read that sees it (W00 shape). -/
theorem exists_read_of_ne_zero
    {E : Type*} [AddCommGroup E] [Module ℚ E] {b : E} (hb : b ≠ 0) :
    ∃ r : E →ₗ[ℚ] ℚ, r b ≠ 0 := by
  have hnot : b ∉ (⊥ : Submodule ℚ E) := fun h => hb ((Submodule.mem_bot ℚ).mp h)
  obtain ⟨r, hr, _⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  exact ⟨r, hr⟩

/-- **THE ASSEMBLY THEOREM.** From the missing input alone the typed target holds: for
every pair of actual cycles `B c` with `cl B ≠ 0`, `cl c ≠ 0`, `cl c` Hodge, the read is
the separator of `cl B` and the word is the one supplied for that read. Nothing is
assumed of `B`. -/
theorem exists_deliverable_of_pointIdentityToWord (hP : PointIdentityToWord V H p) :
    DeliverableHolds V H p := by
  intro B c hB hc hcHodge
  obtain ⟨r, hr⟩ := exists_read_of_ne_zero hB
  obtain ⟨W, hW⟩ := hP r c hcHodge
  exact ⟨r, W, hr, hW⟩

/-- Every actual codimension-`p` cycle is a finite ℚ-combination of genuine unit point
cycles (owner's `finiteNativeEquiv V p`; W1 reproved). -/
theorem pointCycles_span (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    codimensionCycles V.X p ≤
      Submodule.span ℚ
        (Set.range fun x : CodimensionPoint V.X p =>
          (codimensionPointCycle V.X p x : AlgebraicCycle V.X ℚ)) := by
  intro Z hZ
  obtain ⟨φ, hφ⟩ := (finiteNativeEquiv V p).surjective ⟨Z, hZ⟩
  have hco : ((finiteNativeEquiv V p φ : codimensionCycles V.X p) : AlgebraicCycle V.X ℚ) = Z :=
    congrArg (fun z : codimensionCycles V.X p => (z : AlgebraicCycle V.X ℚ)) hφ
  have heq : ((finiteNativeEquiv V p φ : codimensionCycles V.X p) : AlgebraicCycle V.X ℚ) =
      (realizeFiniteCodimensionPresentation V.X p φ : AlgebraicCycle V.X ℚ) := rfl
  rw [← hco, heq]
  simp only [realizeFiniteCodimensionPresentation, Finsupp.sum, Submodule.coe_sum,
    Submodule.coe_smul]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **The unit point cycles span the whole Stage-2D submodule from inside**: owner's
`finiteNativeEquiv V p`, applied to an element of `codimensionCycles V.X p`. -/
theorem points_span_top (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    Submodule.span ℚ (Set.range (codimensionPointCycle V.X p)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨φ, hφ⟩ := (finiteNativeEquiv V p).surjective y
  have heq : finiteNativeEquiv V p φ = realizeFiniteCodimensionPresentation V.X p φ := rfl
  rw [← hφ, heq]
  simp only [realizeFiniteCodimensionPresentation, Finsupp.sum]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **Point identities suffice** (W1's `point_identity_extends`, reproved so that this
file does not depend on W1 compiling). -/
theorem point_identity_extends
    (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p))
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p)
    (hpoint : ∀ x : CodimensionPoint V.X p,
      T (H.cycleClass p (codimensionPointCycle V.X p x)) =
        r (H.cycleClass p (codimensionPointCycle V.X p x)) • H.cycleClass p c)
    (Z : codimensionCycles V.X p) :
    T (H.cycleClass p Z) = r (H.cycleClass p Z) • H.cycleClass p c := by
  have key : ∀ y : codimensionCycles V.X p,
      T (H.cycleClass p y) = r (H.cycleClass p y) • H.cycleClass p c := by
    intro y
    have hy : y ∈ Submodule.span ℚ (Set.range (codimensionPointCycle V.X p)) :=
      Submodule.eq_top_iff'.mp (points_span_top V p) y
    induction hy using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        exact hpoint z
    | zero => simp
    | add x z _ _ hx hz =>
        simp only [map_add]
        rw [add_smul, hx, hz]
    | smul a x _ hx =>
        simp only [map_smul, hx, smul_smul, smul_eq_mul]
  exact key Z

/-- The delivered word agrees with `r (·) • cl c` on EVERY actual cycle. -/
theorem on_range (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (c : codimensionCycles V.X p) (W : RealizedCorrespondenceWord V H p)
    (hpoint : PointIdentity V H p r c W) (Z : codimensionCycles V.X p) :
    (realizedWordPair W).cohomologyOperator (H.cycleClass p Z) =
      r (H.cycleClass p Z) • H.cycleClass p c :=
  point_identity_extends (realizedWordPair W).cohomologyOperator r c hpoint Z

/-- Corollary: the delivered word reads `B` with nonzero Hodge output. The hypothesis
`hc` (`cl c ≠ 0`) is the former structure field `Deliverable.hc`. -/
theorem cohomologyOutput_ne_zero (B c : codimensionCycles V.X p)
    (r : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (W : RealizedCorrespondenceWord V H p) (hc : H.cycleClass p c ≠ 0)
    (h : DeliverableFor V H p B c r W) :
    (realizedWordPair W).cohomologyOperator (H.cycleClass p B) ≠ 0 := by
  rw [on_range r c W h.2 B]
  intro h0
  apply hc
  have hscale : (r (H.cycleClass p B))⁻¹ •
      (r (H.cycleClass p B) • H.cycleClass p c) = H.cycleClass p c := by
    rw [smul_smul, inv_mul_cancel₀ h.1, one_smul]
  rw [← hscale, h0, smul_zero]

end GLMS38W06

#print axioms GLMS38W06.word_of_carrier
#print axioms GLMS38W06.word_eval_of_letters
#print axioms GLMS38W06.pointIdentityToWord_of_letters
#print axioms GLMS38W06.pointIdentityToWord_of_carrier
#print axioms GLMS38W06.licensed_of_pointIdentityToWord
#print axioms GLMS38W06.exists_read_of_ne_zero
#print axioms GLMS38W06.exists_deliverable_of_pointIdentityToWord
#print axioms GLMS38W06.pointCycles_span
#print axioms GLMS38W06.points_span_top
#print axioms GLMS38W06.point_identity_extends
#print axioms GLMS38W06.on_range
#print axioms GLMS38W06.cohomologyOutput_ne_zero
