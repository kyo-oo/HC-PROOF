/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTHodgeWeilForwardOrbit
import GSTUniversalGenuineClosure

/-!
# THEOREM SK — THE K3 SQUARE CONDITIONAL MODULE (Wave 6, task W6-3)

The Lean-grade conditional assembly of **Theorem SK** — the K3 square kill —
per the council blueprint `mission-ops/council/W5-a.md` (THE K3 SQUARE KILL
ASSEMBLY): the chart arithmetic of §0 chart (A), the fiber/letter/seed
analysis of §1/§3/§4, the theorem and proof chain of §5, and the module plan
of §6 (which this module implements).

* **THE CHART.** `X := S×S` for a K3 surface `S` with complex multiplication
  by the octic CM field `E` of transitive quartic image (the Round-41 octic
  census world, anchored in-repo by
  `research/records/2026-11-07-gst-round41-octic-census-r3-r4.md`):
  `[E:ℚ] = 8`, `T(S)` a free rank-1 `E`-module, `dim_ℚ T(S) = 8 = h_res`,
  the residual Casimir sector `W = Ψ(E) = E·κ` with `κ := Ψ(id)` the
  diagonal's transcendental Casimir, and the middle chart `(X, 2)` chief
  among the charts (`n = 4`, `p = n/2 = 2`).
* **THE TWO NAMED INPUTS (W5-a §5).** **I-LETTER** — every `f ∈ E` realized
  on `T(S)` by a genuine algebraic cycle `Z_f ∈ CH²(S×S)` (the
  Floccari–Fu-type leaf; the corpus's own interface form is
  `GSTHodgeWeilForwardOrbit.forwardGraph_weight_of_algebraic_weil_pair`
  (line 141), whose algebraic-source premises `hZb`/`hZe` carry exactly this
  demand as hypotheses). **I-SEED-instance** — the diagonal `Δ`, an ACTUAL
  codimension-2 cycle whose `T⊗T`-Künneth component is `κ = Ψ(id) ≠ 0` (a
  unit, hence a cyclic vector of the rank-1 field module: `E·κ = W`; FREE
  at the chart in the W5-a accounting).
* **THE DERIVATION (W5-a §5(b) — the monogenic branch, NOT the capacity
  lane).** The ONE-LETTER Krylov certificate with word `[γ_θ]` and seed `Δ`
  is Krylov-cyclic (`IsKrylovCyclic`): its orbit is the `E`-power basis
  `{L_θⁿκ}` of the residual sector, hence `NativeGSTSingleFoldOrbitLaw` at
  the middle chart, and — with the other charts closed by the monogenic face
  — at EVERY chart of `S×S`, landing `EveryHodgeClassIsRationalAlgebraic`
  (W5-a §5 step 6). No capacity count, no recurrent-label population, no
  `D3/Ω` inequality, and no window is used (W5-a §5(c)).

## Grounding (the octic CM world is not directly typed)

The Round-41 octic CM world is anchored in-repo only by the research census:
`GSTLawStackRound41.lean` is DRAFT-NOT-COMPILED (unregistered, `sorry`-
carrying shape records, imported by nothing, absent from the lakefile), and
the corpus carries NO Casimir language (grep-verified: no `Casimir` token in
any compiled module). Every gate below is therefore formulated ABSTRACTLY
over `(V : SmoothProjectiveComplexScheme)`, `(H : HodgeBigradedBettiData V)`
and the chart weight `p`, with the rational Hodge fiber
`ClassicalHodgeFiber V H p` carrying the residual sector — exactly the
pattern of `GSTUniversalGenuineClosure`. Nothing about K3 surfaces,
products, CM fields or Casimirs is asserted; the octic-chart instantiation
is the named classical debt of the gates.

## Hypothesis form (the repo's honest-hypothesis discipline)

W5-a §6 names two NEW Lean lemmas for the field-letter action —
`krylov_cyclic_of_field_module` and `power_basis_krylov_span` (the
power-basis span: for a field-module rank-1 fiber, the orbit of the unit
under the field spans). BOTH ARE ABSENT FROM THE CORPUS (grep-verified this
round: no compiled module matches either name). Per option (b) of the task
— preferred for compile safety — the span statement is converted into the
NAMED GATE `SKSpan` below (its certificate-ready single-letter form, with
the primitive-element/power-basis reduction `W = ℚ[θ]·κ` of W3-g Theorem
RM(b) as the absorbed classical content), and the one-sided certificate
assembly that W5-a §6 assigned to `krylov_cyclic_of_field_module` is
delivered here as `SK_chart_closure`: a one-application composition over
the GREEN singleton bridge (`singletonCertificate` +
`singleton_cyclic_iff`, `GSTHodgeOneSidedOrbitBridge.lean:34/63` — the
exact closing pattern of `forwardGraph_weight_discharge`,
`GSTHodgeWeilForwardOrbit.lean:77`).

ZERO placeholder gaps: every classical or HC-grade missing input is an
explicit named `Prop`-valued gate, consumed as an explicit named parameter.
No `sorry` occurs anywhere; no identifier below is unverified; the expected
axiom set for every receipt is `[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale
open GSTClassicalHodgeExactClayStatement
open GSTHodgeSingleHypothesisConditional
open GSTHodgeProofSpine
open GSTUniversalGenuineClosure

namespace GSTCampaignTheoremSK

variable {V : SmoothProjectiveComplexScheme}
variable {H : HodgeBigradedBettiData V}
variable {p : Nat}

/-! ## §1 The named gates (the Theorem SK input record)

Every definition in this section is a named missing input, packaged as an
explicit `Prop`-valued gate over the abstract chart.  The complete
classical/HC-grade debt of the K3 square kill is the four gates below; every
assembly theorem of §2 is conditional on its listed gates. -/

/-- **THE I-LETTER GATE** (grade: HC-grade-at-the-chart, classical leaf —
W5-a §3, the sole genuine named input of the assembly).

MISSING INPUT (HYPOTHESIS `SKLetter`): the endomorphism field `E` of the
chart acts on its residual Hodge fiber through the operator image
`F ⊆ End_ℚ(fiber)` (nonempty — it contains the identity letter `L₁`,
realized by the diagonal correspondence), and EVERY field operator `T ∈ F`
is the fiber operator of a GENUINE Hodge-compatible realized closed
correspondence `R`: an actual closed correspondence on `V` carrying its
cohomological operator, proved realized on point cycles, preserving the
chart's rational Hodge fiber. This is the I-LETTER content — "every `f` in
the endomorphism field realized by an algebraic correspondence" — stated
over the corpus's correspondence types (`RealizedFiniteClosedCorrespondence`,
whose `HodgeCompatible`/`hodgeOperator` pair is the consumed interface).
The octic instantiation (`F` = the image of `E` under the regular action
`f ↦ L_f`, and `R`'s geometry realizing the algebraic cycle `Z_f` of W5-a
§3) is the named classical leaf — never asserted here. The
primitive-letter reduction of W5-a §3 (one letter `γ_θ` with `ℚ[L_θ] = E`
for a primitive `θ`) is carried by the span gate `SKSpan`. -/
def SKLetter (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) : Prop :=
  ∃ (F : Set (Module.End ℚ (ClassicalHodgeFiber V H p))),
    F.Nonempty ∧
    ∀ T ∈ F, ∃ (R : RealizedFiniteClosedCorrespondence V H p)
        (hR : R.HodgeCompatible),
      ∀ x : ClassicalHodgeFiber V H p, R.hodgeOperator hR x = T x

/-- **THE I-SEED GATE** (grade: classical-unimplemented — W5-a §4; FREE at
the chart in the W5-a accounting, since the diagonal is an ACTUAL cycle).

MISSING INPUT (HYPOTHESIS `SKSeed`): the diagonal instance — one genuine
native codimension-`p` cycle `Z` (at the octic chart: the diagonal
`Δ ⊂ S×S`) whose cycle class is a rational Hodge class of the chart (the
unit-Casimir membership: the class is `κ = Ψ(id)`, a member of the residual
sector `W = Ψ(E)`) and is NONZERO (the unit: `Ψ` is injective, so `κ ≠ 0`;
under the rank-1 identification `W ≅ E` the class corresponds to `1`, and
every nonzero element of the field module is a cyclic vector). The corpus
carries no Casimir language (grep-verified), so the gate states the
abstract membership-and-unit content; the identification
`cl(Δ)|_{T⊗T} = Ψ(id)` is the classical leaf (W2-g Lemma 2, GREEN-cited in
W5-a §4). -/
def SKSeed (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) : Prop :=
  ∃ Z : codimensionCycles V.X p,
    H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p) ∧
      H.cycleClass p Z ≠ 0

/-- **THE LETTER-SEED PAIR** — the one-sided Krylov certificate assembled
from the I-LETTER's realized primitive letter and the I-SEED's diagonal
seed: the genuine closed correspondence `R` (with its cohomological
operator and its point-cycle realization), preserving the chart's rational
Hodge fiber, acting on the native seed cycle `Z` whose class is Hodge. This
is the corpus's own `forwardGraphCertificate` assembly pattern
(`GSTHodgeWeilForwardOrbit.lean:26-37`) with the graph letter replaced by
the field letter — the ONE-LETTER certificate of W5-a §5(b): word `[γ_θ]`,
seed `Δ`. -/
noncomputable def SKLetterSeedPair
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible)
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)) :
    OneSidedKrylovCertificate V H p where
  correspondence := R.geometry
  cohomologyOperator := R.cohomologyOperator
  realizesOnPoints := R.realizes_on_points
  preservesHodge := hR
  seedCycle := Z
  seedHodge := hZ

/-- **THE POWER-BASIS KRYLOV SPAN GATE** (grade: HC-grade-at-the-chart,
classical-derived — W5-a §1/§4, W3-g Theorem RM(b); the option-(b)
honest-hypothesis conversion of the skeleton's unimplemented
`power_basis_krylov_span`, which does not exist in the corpus).

MISSING INPUT (HYPOTHESIS `SKSpan`): the certificate-ready derived form of
the field-module rank-one content — there is ONE genuine Hodge-compatible
realized closed correspondence `R` (the primitive field letter `γ_θ`: the
I-LETTER face) and ONE genuine seed cycle `Z` with Hodge class and nonzero
class (the diagonal: the I-SEED face), such that the single-letter Krylov
orbit of the seed class — `{(L_θ)ⁿκ}`, the range of the one-sided
certificate's `hodgeOrbit` — SPANS the chart's rational Hodge fiber:
`span ℚ (orbit) = ⊤`, the `E`-power basis of the residual sector. The
absorbed classical content is the power-basis reduction (the primitive
element theorem: `E = ℚ(θ)`, so the field orbit `E·κ = ℚ[θ]·κ` is the
single-letter iterate orbit — the Cayley–Hamilton + power-basis argument of
W3-g Theorem RM(b)); at the octic chart the span is 8-dimensional
(`h_res = [E:ℚ] = 8`), and the gate is the linear-algebra face of "the
fiber is rank-1 over `E` and every nonzero element is cyclic". -/
def SKSpan (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) : Prop :=
  ∃ (R : RealizedFiniteClosedCorrespondence V H p) (hR : R.HodgeCompatible)
     (Z : codimensionCycles V.X p)
     (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)),
    H.cycleClass p Z ≠ 0 ∧
    Submodule.span ℚ
      (Set.range ((SKLetterSeedPair R hR Z hZ).hodgeOrbit)) = ⊤

/-- **THE MONOGENIC-FACE GATE** (grade: classical-unimplemented — W5-a §5
step 6, the non-middle charts of `S×S`).

MISSING INPUT (HYPOTHESIS `SKMonogenic`): the monogenic face of the chart —
every rational Hodge class of the chart is a rational multiple of the class
of ONE genuine native codimension-`p` cycle (the exact hypothesis shape of
the corpus's monogenic engine
`exists_cyclic_certificate_of_monogenic_chart`). At the K3 square this is
the classical supply at the non-middle charts: the extremal weights
`p = 0, 4` (rank-1 spanning native seeds — the point-section classes), and
the divisor/point-product charts `p = 1, 3` (the degree-1 letter supply, the
campaign's open S1 bundle, R170 item 2). The middle chart `(X, 2)` is NOT
of this shape (its residual sector is 8-dimensional) — it is closed by the
span gate instead. -/
def SKMonogenic (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : Nat) : Prop :=
  ∃ Z : codimensionCycles V.X p,
    H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p) ∧
    ∀ x : RationalSingularCohomology H.analytification (2 * p),
      x ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ r : ℚ, x = r • H.cycleClass p Z

/-! ## §2 The conditional assembly (one-application compositions)

The face theorems show that the span gate packages instances of the two
named inputs; the discharge theorems then fire the two certificate lanes:
the middle chart through the singleton bridge (the RM one-letter
certificate), the monogenic face through the corpus's monogenic engine. -/

/-- **THE SPAN GATE CARRIES THE I-LETTER FACE.** The primitive letter of
the span gate is an instance of the I-LETTER gate: its singleton field
image `{L_θ}` is nonempty and realized letter-wise by the genuine
Hodge-compatible realized correspondence itself. -/
theorem SKLetter_of_SKSpan (hspan : SKSpan V H p) : SKLetter V H p := by
  obtain ⟨R, hR, _Z, _hZ, _hne, _⟩ := hspan
  refine ⟨{R.hodgeOperator hR}, ⟨R.hodgeOperator hR, rfl⟩, ?_⟩
  intro T hT
  refine ⟨R, hR, fun _x => ?_⟩
  have hT' : T = R.hodgeOperator hR := Set.mem_singleton_iff.mp hT
  rw [hT']

/-- **THE SPAN GATE CARRIES THE I-SEED FACE.** The seed cycle of the span
gate is an instance of the I-SEED gate: a genuine native cycle whose class
is Hodge and nonzero (the unit `κ ≠ 0`). -/
theorem SKSeed_of_SKSpan (hspan : SKSpan V H p) : SKSeed V H p := by
  obtain ⟨_R, _hR, Z, hZ, hne, _⟩ := hspan
  exact ⟨Z, hZ, hne⟩

/-- **THEOREM SK, CHART CLOSURE — the monogenic-lane discharge of the
chart** (W5-a §5(b)).

CONDITIONAL on the span gate alone (which packages the I-LETTER's realized
primitive letter and the I-SEED's diagonal seed — see `SKLetter_of_SKSpan`
and `SKSeed_of_SKSpan`): the chart's ONE-LETTER Krylov certificate — word
`[γ_θ]`, seed `Δ` — EXISTS and is Krylov-cyclic. This is the RM/monogenic
lane of the K3 square kill; the composite/capacity lane is not touched (no
capacity count, no recurrent-label population, no `D3/Ω` inequality, no
window — W5-a §5(c)). The proof is the corpus's own closing pattern
(`forwardGraph_weight_discharge`, `GSTHodgeWeilForwardOrbit.lean:77`): the
one-sided letter-seed certificate embedded by the GREEN singleton bridge. -/
theorem SK_chart_closure (hspan : SKSpan V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨R, hR, Z, hZ, _hne, hspan'⟩ := hspan
  have hcyc : (SKLetterSeedPair R hR Z hZ).IsKrylovCyclic := hspan'
  exact ⟨singletonCertificate (SKLetterSeedPair R hR Z hZ),
    (singleton_cyclic_iff (SKLetterSeedPair R hR Z hZ)).mpr hcyc⟩

/-- **THE MONOGENIC-ENGINE COMPANION** — the chart closure through the
corpus's monogenic engine, in the exact `SKMonogenic` hypothesis shape: ONE
application of `exists_cyclic_certificate_of_monogenic_chart`
(`GSTUniversalGenuineClosure.lean:159-171` — the empty-word seed
certificate machinery of `GSTUniversalClosure` /
`GSTUniversalGenuineClosure` §1). At the K3 square this fires at every
non-middle chart (the extremal rank-one faces and the divisor charts); at
the middle chart the hypothesis is false (the residual sector is
8-dimensional) and the span gate's certificate route is used instead. -/
theorem SK_chart_closure_of_monogenic (hmono : SKMonogenic V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic := by
  obtain ⟨Z, hZ, hgen⟩ := hmono
  exact exists_cyclic_certificate_of_monogenic_chart Z hZ hgen

/-- **THEOREM SK, WORLD LAW — the monogenic discharge of EVERY chart of the
octic-CM world `S×S`** (the `gst_of_weil_middle_and_extremal_seeds` pattern,
`GSTHodgeWeilForwardOrbit.lean:166-179`): the middle chart `(X, 2)` (the
residual heart: `n = 4`, `p = n/2 = 2`) by the span gate's one-letter
certificate, every other chart by the monogenic face. Together: the full
`NativeGSTSingleFoldOrbitLaw V H` — the single-fold orbit law at every
weight of the fourfold, i.e. the monogenic branch of the chart-status
discharge at every chart of `S×S`. -/
theorem SK_worldLaw
    (hspan : SKSpan V H 2)
    (hmono : ∀ q : Nat, q ≠ 2 → SKMonogenic V H q) :
    NativeGSTSingleFoldOrbitLaw V H := by
  intro q
  by_cases hq : q = 2
  · subst q
    exact SK_chart_closure hspan
  · exact SK_chart_closure_of_monogenic (hmono q hq)

/-- **THE HODGE LANDING** — the mandated final form of the K3 square kill
(W5-a §5 step 6 / SK(a)): the world law delivers every rational Hodge class
of the fourfold an actual native cycle representative — one application of
the GREEN `exactHodge_of_one_GST_fold_orbit`
(`GSTHodgeSingleHypothesisOrbitCore.lean:40-45`). -/
theorem SK_hodgeConclusion (h : NativeGSTSingleFoldOrbitLaw V H) :
    EveryHodgeClassIsRationalAlgebraic H :=
  exactHodge_of_one_GST_fold_orbit h

/-! ## Receipts (conditional form: every classical/HC-grade input is a named
gate; no placeholder gap occurs anywhere in this module) -/

#check SKLetter
#check SKSeed
#check SKLetterSeedPair
#check SKSpan
#check SKMonogenic
#check SKLetter_of_SKSpan
#check SKSeed_of_SKSpan
#check SK_chart_closure
#check SK_chart_closure_of_monogenic
#check SK_worldLaw
#check SK_hodgeConclusion
#print axioms SKLetter_of_SKSpan
#print axioms SKSeed_of_SKSpan
#print axioms SK_chart_closure
#print axioms SK_chart_closure_of_monogenic
#print axioms SK_worldLaw
#print axioms SK_hodgeConclusion

end GSTCampaignTheoremSK

end -- noncomputable section

/-!
MODULE STATUS (Wave 6, task W6-3 — Theorem SK, the K3 square conditional
module).  HYPOTHESIS FORM: the four named gates `SKLetter` (the I-LETTER),
`SKSeed` (the I-SEED instance), `SKSpan` (the option-(b) power-basis Krylov
span, converting W5-a §6's unimplemented — corpus-absent, grep-verified —
`power_basis_krylov_span`) and `SKMonogenic` (the monogenic face at the
non-middle charts) are the COMPLETE classical/HC-grade debt of the K3
square kill, consumed as explicit named parameters; every other proof step
is a one-application composition of kernel-checked green pieces (the
singleton bridge `singletonCertificate` + `singleton_cyclic_iff`, the
monogenic engine `exists_cyclic_certificate_of_monogenic_chart`, the orbit
law's landing `exactHodge_of_one_GST_fold_orbit`).  ZERO placeholder tokens,
ZERO kernel-bridging tactics, ZERO new axioms; expected axiom set for every
`#print axioms` receipt above: `[propext, Classical.choice, Quot.sound]`.

The gate ledger (green vs input):

| Gate | Missing input | Grade | Consumed by |
|---|---|---|---|
| `SKLetter` | the I-LETTER: every endomorphism-field operator realized by a genuine Hodge-compatible algebraic correspondence (W5-a §3; the Floccari–Fu-type leaf) | HC-grade-at-the-chart | produced from `SKSpan` by `SKLetter_of_SKSpan` (the span gate's letter face) |
| `SKSeed` | the I-SEED instance: the diagonal's algebraicity + the unit-Casimir membership (genuine cycle, Hodge class, `κ ≠ 0`; W5-a §4) | classical-unimplemented | produced from `SKSpan` by `SKSeed_of_SKSpan` (the span gate's seed face) |
| `SKSpan` | the power-basis Krylov span: the single-letter orbit `{(L_θ)ⁿκ}` spans the chart fiber (W3-g Theorem RM(b); the option-(b) conversion of the absent `power_basis_krylov_span`) | HC-grade-at-the-chart, classical-derived | `SK_chart_closure` (the middle-chart certificate), `SK_worldLaw` |
| `SKMonogenic` | the monogenic face at the non-middle charts (extremal rank-one faces `p = 0, 4`; the divisor/point-product charts `p = 1, 3` — the S1 letter supply, R170 item 2) | classical-unimplemented | `SK_chart_closure_of_monogenic`, `SK_worldLaw` |
| the octic chart instantiation (a quartic-image octic-CM K3, ρ = 14; `F` = the image of `E`; `cl(Δ)|_{T⊗T} = Ψ(id)`) | the Round-41 census leaf | CLASSICAL-KNOWN, NEEDS-INPUT | the grounding of all four gates (the gates are abstract over `(V, H, p)`) |

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT
of `GSTHodgeProofSpineLib` (append `"GSTCampaignTheoremSK"` to the roots
list at lakefile.toml:2137-2165) — never a lane entry — and regenerate the
module inventory.  The import cone is the union of two established cones:
`GSTHodgeWeilForwardOrbit` (GSTHodgeWeilForwardOrbitLib, registered) and
`GSTUniversalGenuineClosure` (GSTHodgeProofSpineLib root, itself imported
by five registered modules, e.g. `GSTAmbientLineChartLaw`,
`GSTLiveChartCollapse`); the latter's documented reach into the diagnostic
capacity cone carries over unchanged and adds no new module.  This module
does NOT import `GSTUniversalClosure` or `GSTDegenerateFamilyRefutation`
(the quarantined refutation stays root-only) and does NOT import
`GSTLawStackRound41` (DRAFT-NOT-COMPILED shape records).
-/
