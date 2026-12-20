import Mathlib
import GSTG0GateDischargeGAGA
import GSTProjectiveHodgeBigrading
import GSTCanonicalGenuineFamily
import GSTStratificationGate

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# W3-A — G0-B AT ARBITRARY V: THE FIELD, THE TYPE-DISCHARGE VERDICT, AND THE FILTRATION GATE

M1's ground row (AUDIT-W2I §6): the canonical genuine family does not exist as a
term until G0-B/C/D are built at arbitrary `SmoothProjectiveComplexScheme`.  This
module strikes the G0-B row — `inp.hodgeBigrading`, the true Hodge decomposition
on `H^{2p}(V(ℂ), ℚ)` — at ARBITRARY smooth projective complex schemes.

## The three findings

1. **THE FIELD'S TYPE IS CHEAP; THE DEBT IS THE SPECIFICATION.**  The pure-`(p,p)`
   engine `purePPBigrading` (`GSTProjectiveHodgeBigrading.lean:130-134`) is legal
   at EVERY rational carrier, so the A-indexed field TYPE
   (`ClassicalG0InputsAfterGAGA.hodgeBigrading`,
   `GSTG0GateDischargeGAGA.lean:366-369`) is discharged by a one-line term
   (`pureAfterGAGABField`).  That term is the DEGENERATE reading at every world
   carrying a non-algebraic even class: the inflation certificate
   `chartHodgeStatement_of_fiberTop_iff` proves that under a fiber-`⊤` bigrading
   the chart Hodge statement `ChartHodgeStatement V H p`
   (`GSTStratificationGate.lean:115-118`) turns into FULL SURJECTIVITY of the
   cycle-class map onto `H^{2p}` — classically false (an abelian surface has
   `b₂ = 6` against algebraic rank `≤ 4`), and a single non-algebraic class
   kills it (`chartHodgeStatement_pure_kill`).  The type-discharge is therefore
   not a discharge of G0-B's content; the debt lives in the SPECIFICATION of
   the decomposition — exactly the discipline the ℙⁿ row already records
   (`GSTProjectiveHodgeBigrading.lean:44-57`).

2. **THE GATE FORM — the G0-A template executed on G0-B.**  G0-A fell to a named
   minimal gate plus a green construction (`ProjectivePointsGateData` →
   `g0A_analytification_of_projectivePointsGate`,
   `GSTProjectivePointsGate.lean:1916-1943`).  G0-B now has the same shape:
   * the conjugation interface `HodgeConjugation VQ` — a ℚ-linear map with the
     conjugate-scalar law and the rational-fixed law — rigidly pinned by
     `HodgeConjugation_map_unique`: any two such maps COINCIDE, so the field
     cannot be instantiated by a rogue conjugation;
   * the filtration gate `HodgeFiltrationGate VQ n`: an antitone `ℂ`-filtration
     `F` with `F 0 = ⊤`, `F (n+1) = ⊥`, and the conjugate split/disjointness
     laws at every level;
   * the GREEN ENGINE `hodgeBigradingOfGate`: filtration + conjugate-split ⇒
     `HodgeBigrading VQ n`, with components exactly `F^a ⊓ κ̄(F^{n-a})`.  This
     is the full linear-algebra content of "Hodge filtration ⇒ Hodge
     decomposition", kernel-checked: spanning by filtration descent, independence
     by the two-sided bound through the split laws.

3. **THE INSTALLATION.**  `g0B_field_of_filtration` lands the engine's output in
   the EXACT field type of `ClassicalG0InputsAfterGAGA.hodgeBigrading`.  The
   record `ClassicalG0InputsAfterG0B` — G0-B discharged at the gate, G0-C and
   G0-D still fields — feeds `classicalG0InputsAfterGAGA_of_G0B`, and the GAGA
   adapter `classicalG0InputsOfDischarge` then produces the full canonical
   record; the receipt `classicalG0Inputs_of_G0B_hodgeBigrading` states: the
   canonical family's B-field at every world IS the gate-derived decomposition
   at the GAGA analytification.

## The named-open ledger (the strike's residue, each with its route)

| Gate | Consumed as | Grade | Construction route |
|---|---|---|---|
| HB-CONJ — the canonical conjugation `HodgeConjugation VQ` at every rational carrier | the `κ` field of `HodgeFiltrationGate` | green-minus-pin | `map := TensorProduct.map (conjQ : ℂ →ₗ[ℚ] ℂ) LinearMap.id` (the certified `TensorProduct.map (LinearMap.id : ℂ →ₗ[ℚ] ℂ) πW` idiom, `GSTPositiveDimensionalLiveCoreKit.lean:441-457`), with `conjQ` the ℚ-linear `Complex.conj`; `push_smul` and `rational_fixed` by the tensor induction.  Unverified tokens: `Complex.conj_add`, `Complex.conj_mul` (the pin cache carries no `Mathlib/Data/Complex/*` copy).  Rigidity is PROVED here: any two conjugation fields have equal maps. |
| HB-FIL — the Hodge filtration at every `(V, A, p)` | the `F` and law fields of `HodgeFiltrationGate` | classical-unimplemented | GAGA (the analytification is CLOSED — `g0A_analytification_unconditional`, `GSTProjectivePointsGate.lean:1940`) + the de Rham comparison (hypercohomology of the holomorphic de Rham complex against rational singular cohomology; Mathlib at the pin owes complex-analytic spaces and sheaf hypercohomology) + the `E₁`-degeneration (Fröhlicher) delivering the antitone filtration with the conjugate split laws.  ℙⁿ base: under `AmbientProjectiveCohomologyData` (`GSTG0DebtPn.lean:141-149`) the filtration is pure (`F^a = ⊤` for `a ≤ p`, `⊥` above) and the engine rederives the wave-9 pure decomposition. |

## The free rows (proved here, zero classical input, every world)

* weight `0`: any two `HodgeBigrading` of the same carrier at weight `0` are
  EQUAL (`bigrading_weightZero_unique`) — the weight-`0` face of the G0-B field
  is never a debt, at any world, for any record
  (`afterGAGA_weightZero_agree`);
* dead weights: on a vanishing carrier any two bigradings coincide
  (`bigrading_eq_of_subsingleton`, `g0B_deadWeight_free`).

## Mathlib pin survey (research/pin/mathlib-51e6992)

49 reference files, ALL algebraic geometry / commutative algebra / projective
spectrum (`AlgebraicCycle`, `Proj`, `Scheme`, `MvPolynomial`, `Ideal`, ...).
ZERO Hodge-theory content: `grep -il "hodge" *.lean` over the pin returns
nothing, and the sole "spectral" hit is `isSpectralMap`
(`AlgebraicCycle_Basic.lean:71`, a locally-finsupp predicate — not spectral
sequences).  The corpus's own grade receipts stand
(`GSTG0DebtPn.lean:80-82`, `GSTProjectiveHodgeBigrading.lean:51-54`): the Hodge
decomposition of a smooth projective carrier is NOT in Mathlib at the pinned
vintage.  The corpus's Hodge-adjacent modules are combinatorial or
operator-level: `HodgeDeRhamBridge.lean` (the finite six-adic dictionary — not
the analytic theorem), `GSTSquarePureHodgeDuality.lean`,
`GSTCanonicalPolarizedHodgeGhost.lean`,
`GSTClassicalHodgeConcreteArsenalConjugation.lean` (GST-world and operator
conjugates).  The only bigrading engines at a general carrier are the
synthesized `purePPBigrading` / `stashBigrading` / `spanBigrading` — supplied-seed
decompositions, not the decomposition.

## Scope fences

No surjectivity or algebraicity statement occurs anywhere.  No claim that any
named gate is discharged.  The gate `HodgeFiltrationGate` pins the SHAPE of a
conjugation-split weight-`n` filtration; the TRUE filtration is the named
classical instantiation HB-FIL, and at that instantiation `ppComponent` IS the
true `H^{p,p}` (receipt `hodgeBigradingOfGate_ppComponent`) and
`rationalHodgeSubspace` IS the true rational `(p,p)` fiber (receipt
`rationalHodgeSubspace_ofGate`).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTProjectiveHodgeBigrading
open GSTG0GateDischargeGAGA
open GSTCanonicalGenuineFamily
open GSTStratificationGate
open GSTNativeCodimensionCyclePresentation
open GSTClassicalHodgeGeometricCycleClassSpine

namespace GSTG0BArbitraryWorld

/-! ## §1 The A-indexed field type at arbitrary V — and the pure type-discharge verdict -/

/-- **THE PURE TYPE-DISCHARGE OF THE G0-B FIELD.**  A term of the EXACT type of
`ClassicalG0InputsAfterGAGA.hodgeBigrading` (`GSTG0GateDischargeGAGA.lean:366-369`),
built by the wave-9 pure-`(p,p)` engine at every world, every analytification,
every weight.  This proves the field's TYPE carries no debt.  The content
verdict is below: this term is the degenerate reading at every world with a
non-algebraic even class. -/
noncomputable def pureAfterGAGABField :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ),
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  fun V A p => purePPBigrading _ p

/-- The pure field's weight-`p` value, spelled at one chart. -/
noncomputable def pureG0BField (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  purePPBigrading _ p

/-- **THE PURE FIBER IS EVERYTHING** — the wave-9 fiber law
(`rationalHodgeSubspace_purePP_eq_top`, `GSTProjectiveHodgeBigrading.lean:162-166`)
at the one-chart spelling. -/
theorem pureG0BField_fiber_top (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ) :
    rationalHodgeSubspace (pureG0BField V A p) = ⊤ :=
  rationalHodgeSubspace_purePP_eq_top (RationalSingularCohomology A (2 * p)) p

/-- **THE INFLATION CERTIFICATE.**  Under a fiber-`⊤` bigrading, the chart-level
Hodge statement — the `p`-slice of the rational Hodge statement
(`GSTStratificationGate.lean:115-118`) — is EQUIVALENT to full surjectivity of
the chart's cycle-class map onto ALL of `H^{2p}`.  The Hodge statement speaks
about `(p,p)` classes; a degenerate bigrading that declares every class of type
`(p,p)` inflates the statement to a falsehood at every world carrying a
non-algebraic even class.  This is the certificate that the pure type-discharge
is not a discharge of G0-B's content. -/
theorem chartHodgeStatement_of_fiberTop_iff
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (htop : rationalHodgeSubspace (H.hodgeBigrading p) = ⊤) :
    ChartHodgeStatement V H p ↔
      ∀ x : RationalSingularCohomology H.analytification (2 * p),
        ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = x := by
  constructor
  · intro h x
    change rationalHodgeSubspace (H.hodgeBigrading p) ≤
      LinearMap.range (H.cycleClass p) at h
    have hxf : x ∈ rationalHodgeSubspace (H.hodgeBigrading p) := by
      rw [htop]
      exact Submodule.mem_top
    exact LinearMap.mem_range.mp (h hxf)
  · intro h
    change rationalHodgeSubspace (H.hodgeBigrading p) ≤
      LinearMap.range (H.cycleClass p)
    intro x _hx
    exact LinearMap.mem_range.mpr (h x)

/-- **ONE NON-ALGEBRAIC CLASS KILLS THE PURE READING.**  At any chart carrying
a fiber-`⊤` bigrading and a rational class outside the cycle-class range, the
chart Hodge statement is FALSE.  Classically such charts exist: on an abelian
surface `H²(ℚ)` is six-dimensional while the algebraic classes have rank at
most four. -/
theorem chartHodgeStatement_pure_kill
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
    (htop : rationalHodgeSubspace (H.hodgeBigrading p) = ⊤)
    (x : RationalSingularCohomology H.analytification (2 * p))
    (hx : ∀ Z : codimensionCycles V.X p, H.cycleClass p Z ≠ x) :
    ¬ ChartHodgeStatement V H p := by
  intro hch
  obtain ⟨Z, hZ⟩ := (chartHodgeStatement_of_fiberTop_iff htop).mp hch x
  exact hx Z hZ

/-- **THE PURE DATUM** — the pure field assembled with a weight-parametric
cycle-class map into a full `HodgeBigradedBettiData`. -/
noncomputable def pureG0BDatum (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V)
    (cl : ∀ q : ℕ, codimensionCycles V.X q →ₗ[ℚ]
      RationalSingularCohomology A (2 * q)) : HodgeBigradedBettiData V where
  analytification := A
  hodgeBigrading := fun q => pureG0BField V A q
  cycleClass := cl

/-- **THE PURE DATUM'S CHART STATEMENT, EXACTLY.**  At the pure datum, the
chart Hodge statement at every chart is full surjectivity of the cycle-class
map — the sharpest form of the §1 verdict. -/
theorem pureG0BDatum_chartHodgeStatement_iff
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ)
    (cl : ∀ q : ℕ, codimensionCycles V.X q →ₗ[ℚ]
      RationalSingularCohomology A (2 * q)) :
    ChartHodgeStatement V (pureG0BDatum V A cl) p ↔
      ∀ x : RationalSingularCohomology A (2 * p),
        ∃ Z : codimensionCycles V.X p, cl p Z = x :=
  chartHodgeStatement_of_fiberTop_iff (pureG0BField_fiber_top V A p)

/-! ## §2 The free faces of G0-B at arbitrary V (zero classical input) -/

/-- **THE COMPONENTWISE CONGRUENCE.**  Two bigradings of one carrier with equal
component functions are equal (the fields melt by proof irrelevance). -/
theorem bigrading_eq_of_component {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {n : ℕ} (b₁ b₂ : HodgeBigrading VQ n)
    (h : ∀ j : Fin (n + 1), b₁.component j = b₂.component j) : b₁ = b₂ := by
  obtain ⟨c₁, hi₁, hs₁⟩ := b₁
  obtain ⟨c₂, hi₂, hs₂⟩ := b₂
  have hcc : c₁ = c₂ := funext h
  subst hcc
  rfl

/-- **THE WEIGHT-ZERO RIGIDITY.**  ANY two weight-`0` bigradings of one carrier
are EQUAL, with no hypothesis: the index type `Fin (0 + 1)` is a singleton and
the `spans` law forces the single component to be `⊤`. -/
theorem bigrading_weightZero_unique {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (b₁ b₂ : HodgeBigrading VQ 0) : b₁ = b₂ := by
  haveI hsub : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.2; have := b.2; omega)⟩
  have htop : ∀ b : HodgeBigrading VQ 0, b.component 0 = ⊤ := by
    intro b
    apply le_antisymm
    · exact le_top
    · rw [← b.spans]
      apply iSup_le
      intro a
      rw [Subsingleton.elim a 0]
  apply bigrading_eq_of_component
  intro j
  rw [Subsingleton.elim j 0, htop b₁, htop b₂]

/-- **THE DEAD-CARRIER RIGIDITY.**  On a vanishing rational carrier, ANY two
bigradings coincide: the complexification is a subsingleton too (the tensor
induction kills every pure tensor in its rational factor), so every complex
submodule is `⊤` and `⊥` at once. -/
theorem bigrading_eq_of_subsingleton {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    [Subsingleton VQ] {n : ℕ} (b₁ b₂ : HodgeBigrading VQ n) : b₁ = b₂ := by
  have hsubC : Subsingleton (Complexification VQ) := by
    refine ⟨?_⟩
    intro x y
    have hx0 : ∀ z : Complexification VQ, z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul r v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add z₁ z₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    rw [hx0 x, hx0 y]
  have htop : ∀ S : Submodule ℂ (Complexification VQ), S = ⊤ := by
    intro S
    apply Submodule.ext
    intro x
    constructor
    · intro _
      exact Submodule.mem_top
    · intro _
      rw [hsubC.allEq x 0]
      exact Submodule.zero_mem _
  apply bigrading_eq_of_component
  intro j
  rw [htop (b₁.component j), htop (b₂.component j)]

/-- **THE WEIGHT-ZERO FACE OF THE G0-B FIELD IS FREE AT EVERY WORLD.**  Any two
after-GAGA records agree at weight `0`, at every world, under every
analytification — the weight-`0` row of the identification seam is a theorem
with zero classical input. -/
theorem afterGAGA_weightZero_agree (D₁ D₂ : ClassicalG0InputsAfterGAGA)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) :
    D₁.hodgeBigrading V A 0 = D₂.hodgeBigrading V A 0 :=
  bigrading_weightZero_unique _ _

/-- **THE DEAD-WEIGHT FACE OF THE G0-B FIELD IS FREE AT EVERY WORLD.**  At any
chart where the actual rational cohomology vanishes, the field's face is
determined by vanishing alone. -/
theorem g0B_deadWeight_free (V : SmoothProjectiveComplexScheme)
    (A : AnalytificationData V) (p : ℕ)
    [Subsingleton (RationalSingularCohomology A (2 * p))]
    (b₁ b₂ : HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p)) :
    b₁ = b₂ :=
  bigrading_eq_of_subsingleton b₁ b₂

/-! ## §3 The conjugation interface (rigid: no rogue conjugation) -/

/-- **THE HODGE CONJUGATION INTERFACE.**  A ℚ-linear endomap of the
complexification with the two laws that pin it to the canonical conjugation
`c ⊗ v ↦ c̄ ⊗ v`:
* `push_smul` — the conjugate-scalar law;
* `rational_fixed` — every rational point is fixed.

`HodgeConjugation_map_unique` proves any two such maps are EQUAL, so a gate
consuming this structure cannot be instantiated by a rogue conjugation. -/
structure HodgeConjugation (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ] where
  /-- The underlying ℚ-linear map. -/
  map : Complexification VQ →ₗ[ℚ] Complexification VQ
  /-- The conjugate-scalar law: scalar multiplication pushes through as
  conjugated scalar multiplication. -/
  push_smul : ∀ (c : ℂ) (x : Complexification VQ),
    map (c • x) = (Complex.mk c.re (-c.im)) • map x
  /-- Every rational point is fixed. -/
  rational_fixed : ∀ v : VQ,
    map (complexificationMapQ VQ v) = complexificationMapQ VQ v

/-- **RIGIDITY OF THE CONJUGATION FIELD.**  Any two `HodgeConjugation` maps of
one carrier are EQUAL: both are determined on pure tensors —
`map (c ⊗ₜ v) = (Complex.conj c) • (1 ⊗ₜ v)` by the two laws — and the pure
tensors span.  The gate's conjugation field therefore carries exactly one map:
the canonical conjugation. -/
theorem HodgeConjugation_map_unique {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ₁ κ₂ : HodgeConjugation VQ) : κ₁.map = κ₂.map := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c v =>
      have hc : (c ⊗ₜ[ℚ] v) = c • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, κ₁.push_smul, κ₂.push_smul, ← complexificationMapQ_apply,
        κ₁.rational_fixed, κ₂.rational_fixed]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- **THE CONJUGATE OF A COMPLEX SUBMODULE** — the `ℂ`-span of the conjugation
image.  The span is a complex submodule BY CONSTRUCTION; at the canonical
instantiation the image of a complex submodule is already complex-stable, so
the span IS the set-theoretic conjugate. -/
def conjugateSpan {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) (S : Submodule ℂ (Complexification VQ)) :
    Submodule ℂ (Complexification VQ) :=
  Submodule.span ℂ (Set.range (fun x : S => κ.map (x : Complexification VQ)))

/-- **THE CONJUGATE IS MONOTONE.** -/
theorem conjugateSpan_mono {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    (κ : HodgeConjugation VQ) {S T : Submodule ℂ (Complexification VQ)}
    (h : S ≤ T) : conjugateSpan κ S ≤ conjugateSpan κ T := by
  apply Submodule.span_le.2
  rintro y ⟨x, rfl⟩
  exact Submodule.subset_span ⟨⟨x.1, h x.2⟩, rfl⟩

/-! ## §4 The filtration gate and the green engine -/

/-- **THE HODGE FILTRATION GATE (G0-B at arbitrary carriers).**  A
conjugation-split weight-`n` filtration on the complexification of a rational
carrier:
* an antitone `ℂ`-filtration `F`, with `F 0 = ⊤` and `F (n+1) = ⊥`;
* at every level `a`, the `a`-th step and the conjugate of the `(n+1-a)`-th
  step are disjoint (`disj`) and jointly surjective (`split`).

At the canonical instantiation — `F` the Hodge filtration of a smooth
projective carrier, `κ` the canonical conjugation — these laws are the Hodge
decomposition theorem's filtration form; `hodgeBigradingOfGate` then derives
the `HodgeBigrading` whose `a`-th component is `F^a ⊓ κ̄(F^{n-a})`, i.e. the
true `H^{a, n-a}`.  Grade of the instantiation: HB-FIL + HB-CONJ (module
ledger). -/
structure HodgeFiltrationGate (VQ : Type) [AddCommGroup VQ] [Module ℚ VQ]
    (n : ℕ) where
  /-- The conjugation interface. -/
  κ : HodgeConjugation VQ
  /-- The filtration steps. -/
  F : ℕ → Submodule ℂ (Complexification VQ)
  /-- Antitone: later steps are smaller. -/
  anti : ∀ a b : ℕ, a ≤ b → F b ≤ F a
  /-- The filtration starts at everything. -/
  F_zero : F 0 = ⊤
  /-- The filtration dies one step past the weight. -/
  F_top : F (n + 1) = ⊥
  /-- Each step is disjoint from the conjugate of the opposite step. -/
  disj : ∀ a : ℕ, (F a) ⊓ (conjugateSpan κ (F (n + 1 - a))) = ⊥
  /-- Each step and the conjugate of the opposite step jointly span. -/
  split : ∀ (a : ℕ) (x : Complexification VQ),
    ∃ u v, u ∈ F a ∧ v ∈ conjugateSpan κ (F (n + 1 - a)) ∧ u + v = x

/-- **THE GATE'S COMPONENT FAMILY** — `H^{a, n-a} := F^a ⊓ κ̄(F^{n-a})`. -/
def gateComponents {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {n : ℕ} (G : HodgeFiltrationGate VQ n) :
    Fin (n + 1) → Submodule ℂ (Complexification VQ) :=
  fun a => (G.F a.val) ⊓ conjugateSpan G.κ (G.F (n - a.val))

/-- **THE FILTRATION DESCENT.**  Every element of `F^k` is a sum of components:
peel with the split law at level `k+1`; the conjugate piece lies in
`F^k ⊓ κ̄(F^{n-k})` — the `k`-th component; recurse on the filtration piece
until the filtration dies at `n+1`. -/
private theorem gateDescent {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {n : ℕ} (G : HodgeFiltrationGate VQ n) :
    ∀ (m k : ℕ), k + m = n + 1 → ∀ x : Complexification VQ,
      x ∈ G.F k → x ∈ (⨆ a, gateComponents G a) := by
  intro m
  induction m with
  | zero =>
      intro k hk x hx
      have hkN : k = n + 1 := by omega
      rw [hkN, G.F_top] at hx
      have hx0 : x = 0 := (Submodule.mem_bot ℂ).mp hx
      rw [hx0]
      exact Submodule.zero_mem _
  | succ m ih =>
      intro k hk x hx
      obtain ⟨u, v, hu, hv, huv⟩ := G.split (k + 1) x
      have hidx : n + 1 - (k + 1) = n - k := by omega
      rw [hidx] at hv
      have huF : u ∈ G.F k := G.anti k (k + 1) (by omega) hu
      have hvu : v = x - u := by rw [← huv]; abel
      have hvF : v ∈ G.F k := by
        rw [hvu]
        exact Submodule.sub_mem _ hx huF
      have hvcomp : v ∈ gateComponents G ⟨k, by omega⟩ :=
        Submodule.mem_inf.mpr ⟨hvF, hv⟩
      have huSup : u ∈ (⨆ a, gateComponents G a) := ih (k + 1) (by omega) u hu
      have hvSup : v ∈ (⨆ a, gateComponents G a) :=
        le_iSup (gateComponents G) ⟨k, by omega⟩ hvcomp
      rw [← huv]
      exact Submodule.add_mem _ huSup hvSup

/-- **THE COMPONENTS SPAN.** -/
theorem gateComponents_spans {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {n : ℕ} (G : HodgeFiltrationGate VQ n) :
    (⨆ a, gateComponents G a) = ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro x _
    have hx : x ∈ G.F 0 := by
      rw [G.F_zero]
      exact Submodule.mem_top
    exact gateDescent G (n + 1) 0 (by omega) x hx

/-- **THE COMPONENTS ARE INDEPENDENT.**  The two-sided bound: every component
`j ≠ i` sits inside `F^{i+1} ⊔ κ̄(F^{n+1-i})` (indices below `i` through the
conjugate side, indices above through the filtration side); and that bound is
disjoint from the `i`-th component — a member `z` of both decomposes through
the split law at level `i+1`, its filtration piece dies in
`F^{i+1} ⊓ κ̄(F^{n-i}) = ⊥` (the `disj` law at level `i+1`), and then `z` itself
dies in `F^i ⊓ κ̄(F^{n+1-i}) = ⊥` (the `disj` law at level `i`). -/
theorem gateComponents_indep {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {n : ℕ} (G : HodgeFiltrationGate VQ n) :
    iSupIndep (gateComponents G) := by
  rw [iSupIndep_def]
  intro i
  rw [disjoint_iff]
  have hbound : (⨆ (j) (_ : j ≠ i), gateComponents G j) ≤
      (G.F (i.val + 1)) ⊔ (conjugateSpan G.κ (G.F (n + 1 - i.val))) := by
    refine iSup₂_le fun j hj => ?_
    by_cases hji : j.val < i.val
    · have h1 : gateComponents G j ≤ conjugateSpan G.κ (G.F (n - j.val)) :=
        inf_le_right
      have h2 : G.F (n - j.val) ≤ G.F (n + 1 - i.val) :=
        G.anti (n + 1 - i.val) (n - j.val) (by omega)
      exact h1.trans ((conjugateSpan_mono G.κ h2).trans le_sup_right)
    · have hjv : i.val < j.val := by
        have hne : i.val ≠ j.val := fun h => hj (Fin.ext h).symm
        omega
      have h1 : gateComponents G j ≤ G.F j.val := inf_le_left
      have h2 : G.F j.val ≤ G.F (i.val + 1) :=
        G.anti (i.val + 1) j.val (by omega)
      exact h1.trans (h2.trans le_sup_left)
  have hB : ((G.F (i.val + 1)) ⊔ (conjugateSpan G.κ (G.F (n + 1 - i.val)))) ⊓
      gateComponents G i = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro z hz
    obtain ⟨hzB, hzC⟩ := Submodule.mem_inf.mp hz
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hzB
    obtain ⟨hzF, hzG⟩ := Submodule.mem_inf.mp hzC
    have hvmono : v ∈ conjugateSpan G.κ (G.F (n - i.val)) :=
      conjugateSpan_mono G.κ (G.anti (n - i.val) (n + 1 - i.val) (by omega)) hv
    have hvu : u = z - v := by rw [← huv]; abel
    have huG : u ∈ conjugateSpan G.κ (G.F (n - i.val)) := by
      rw [hvu]
      exact Submodule.sub_mem _ hzG hvmono
    have hdisj1 : (G.F (i.val + 1)) ⊓ (conjugateSpan G.κ (G.F (n - i.val))) = ⊥ := by
      have h := G.disj (i.val + 1)
      have hidx : n + 1 - (i.val + 1) = n - i.val := by omega
      rw [hidx] at h
      exact h
    have huBot : u ∈ (⊥ : Submodule ℂ (Complexification VQ)) := by
      rw [← hdisj1]
      exact Submodule.mem_inf.mpr ⟨hu, huG⟩
    have hu0 : u = 0 := (Submodule.mem_bot ℂ).mp huBot
    have hzv : z = v := by rw [← huv, hu0, zero_add]
    have hvinf : v ∈ (G.F i.val) ⊓ (conjugateSpan G.κ (G.F (n + 1 - i.val))) := by
      apply Submodule.mem_inf.mpr
      refine ⟨?_, hv⟩
      rw [← hzv]
      exact hzF
    have hzBot : z ∈ (⊥ : Submodule ℂ (Complexification VQ)) := by
      rw [← G.disj i.val]
      rw [hzv]
      exact hvinf
    exact (Submodule.mem_bot ℂ).mp hzBot
  have hle : gateComponents G i ⊓ (⨆ (j) (_ : j ≠ i), gateComponents G j) ≤
      ((G.F (i.val + 1)) ⊔ (conjugateSpan G.κ (G.F (n + 1 - i.val)))) ⊓
        gateComponents G i := by
    intro z hz
    obtain ⟨hzL, hzR⟩ := Submodule.mem_inf.mp hz
    exact Submodule.mem_inf.mpr ⟨hbound hzR, hzL⟩
  rw [hB] at hle
  exact le_bot_iff.mp hle

/-- **THE G0-B CONSTRUCTION ENGINE.**  From the filtration gate: the
`HodgeBigrading` of the carrier at weight `n`, components `F^a ⊓ κ̄(F^{n-a})`.
Pure linear algebra — the entire derivation of a Hodge decomposition from a
conjugation-split filtration, with zero further input. -/
def hodgeBigradingOfGate {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {n : ℕ} (G : HodgeFiltrationGate VQ n) : HodgeBigrading VQ n where
  component := gateComponents G
  independent := gateComponents_indep G
  spans := gateComponents_spans G

/-- **COMPONENT RECEIPT** — the derived decomposition's components are exactly
the filtration/conjugate intersections. -/
theorem hodgeBigradingOfGate_component {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {n : ℕ} (G : HodgeFiltrationGate VQ n) (a : Fin (n + 1)) :
    (hodgeBigradingOfGate G).component a =
      G.F a.val ⊓ conjugateSpan G.κ (G.F (n - a.val)) := rfl

/-- **THE `(p,p)`-RECEIPT.**  At weight `2p`, the derived bigrading's diagonal
component — the component `rationalHodgeSubspace` is computed from — is
exactly `F^p ⊓ κ̄(F^p)`: at the canonical instantiation, the true `H^{p,p}`. -/
theorem hodgeBigradingOfGate_ppComponent {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {p : ℕ} (G : HodgeFiltrationGate VQ (2 * p)) :
    (hodgeBigradingOfGate G).ppComponent =
      G.F p ⊓ conjugateSpan G.κ (G.F p) := by
  change G.F p ⊓ conjugateSpan G.κ (G.F (2 * p - p)) =
    G.F p ⊓ conjugateSpan G.κ (G.F p)
  rw [show 2 * p - p = p from by omega]

/-- **THE FIBER RECEIPT.**  At weight `2p`, the rational Hodge fiber of the
derived bigrading is the rational pullback of `F^p ⊓ κ̄(F^p)` — at the canonical
instantiation, the true rational `(p,p)` classes of the carrier. -/
theorem rationalHodgeSubspace_ofGate {VQ : Type} [AddCommGroup VQ] [Module ℚ VQ]
    {p : ℕ} (G : HodgeFiltrationGate VQ (2 * p)) :
    rationalHodgeSubspace (hodgeBigradingOfGate G) =
      (((G.F p) ⊓ conjugateSpan G.κ (G.F p)).restrictScalars ℚ).comap
        (complexificationMapQ VQ) := by
  unfold rationalHodgeSubspace
  rw [hodgeBigradingOfGate_ppComponent G]

/-! ## §5 The installation into the A-indexed record -/

/-- **THE ARBITRARY-WORLD FILTRATION DATA** — the G0-B gate family at every
world, every analytification, every weight.  This is the named classical
residue HB-FIL + HB-CONJ, packaged exactly as the ℙⁿ gate packages its residue
(`AmbientProjectiveCohomologyData`, `GSTG0DebtPn.lean:141-149`). -/
structure ArbitraryHodgeFiltrationData where
  /-- The per-chart filtration gates. -/
  gate : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (p : ℕ), HodgeFiltrationGate (RationalSingularCohomology A (2 * p)) (2 * p)

/-- **THE G0-B FIELD, CONSTRUCTED FROM THE GATE.**  A term of the EXACT type of
`ClassicalG0InputsAfterGAGA.hodgeBigrading`
(`GSTG0GateDischargeGAGA.lean:366-369`) — the G0-A template
(`g0A_analytification_of_projectivePointsGate`,
`GSTG0GateDischargeGAGA.lean:341-344`) executed on G0-B: the named gate in, the
field value out, by the green engine of §4. -/
noncomputable def g0B_field_of_filtration (D : ArbitraryHodgeFiltrationData) :
    ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ),
      HodgeBigrading (RationalSingularCohomology A (2 * p)) (2 * p) :=
  fun V A p => hodgeBigradingOfGate (D.gate V A p)

/-- **THE AFTER-G0B RECORD.**  The after-GAGA input record with G0-B
DISCHARGED AT THE GATE: the ambient points gate (G0-A's residue, itself
constructed at `GSTProjectivePointsGate.lean:1916`), the filtration family
(G0-B's residue), and the two surviving fields G0-C and G0-D — the latter at
the datum assembled from the gate-derived bigrading. -/
structure ClassicalG0InputsAfterG0B where
  /-- The ambient projective points gate (G0-A's named residual). -/
  gate : ProjectivePointsGateData
  /-- The arbitrary-world filtration data (G0-B's named residual). -/
  filtration : ArbitraryHodgeFiltrationData
  /-- **G0-C** — the genuine fundamental-class map at every analytification. -/
  cycleClass : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V)
    (p : ℕ), codimensionCycles V.X p →ₗ[ℚ]
      RationalSingularCohomology A (2 * p)
  /-- **G0-D** — the geometric cycle-class spine at the gate-derived datum. -/
  spine : ∀ (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V),
    GeometricCycleClassSpine V
      (⟨A, fun p => hodgeBigradingOfGate (filtration.gate V A p),
        fun p => cycleClass V A p⟩)

/-- **THE RECORD ADAPTER** — an after-GAGA record from the after-G0B record:
the B-field is the engine's output at the filtration gates; the C and D fields
pass verbatim.  The spine bridge is the definitional identity of the assembled
datum (the `classicalG0InputsOfDischarge` pattern,
`GSTG0GateDischargeGAGA.lean:388-402`). -/
noncomputable def classicalG0InputsAfterGAGA_of_G0B
    (D : ClassicalG0InputsAfterG0B) : ClassicalG0InputsAfterGAGA where
  gate := D.gate
  hodgeBigrading := fun V A p => hodgeBigradingOfGate (D.filtration.gate V A p)
  cycleClass := D.cycleClass
  spine := D.spine

/-- Field receipt: the adapted record's B-field is the engine's output. -/
theorem classicalG0InputsAfterGAGA_of_G0B_hodgeBigrading
    (D : ClassicalG0InputsAfterG0B)
    (V : SmoothProjectiveComplexScheme) (A : AnalytificationData V) (p : ℕ) :
    (classicalG0InputsAfterGAGA_of_G0B D).hodgeBigrading V A p =
      hodgeBigradingOfGate (D.filtration.gate V A p) :=
  rfl

/-- **THE FULL CANONICAL RECORD VIA THE GATE.**  Composition with the GAGA
discharge adapter (`classicalG0InputsOfDischarge`): a complete
`ClassicalG0Inputs` — the canonical genuine family's input record — from the
after-G0B record. -/
noncomputable def classicalG0Inputs_of_G0B
    (D : ClassicalG0InputsAfterG0B) : ClassicalG0Inputs :=
  classicalG0InputsOfDischarge (classicalG0InputsAfterGAGA_of_G0B D)

/-- **THE INSTALLATION RECEIPT.**  The canonical family's B-field at every
world IS the gate-derived Hodge decomposition at the GAGA analytification —
the exact route from the named gates to the A-indexed field. -/
theorem classicalG0Inputs_of_G0B_hodgeBigrading
    (D : ClassicalG0InputsAfterG0B)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    (classicalG0Inputs_of_G0B D).hodgeBigrading V p =
      hodgeBigradingOfGate
        (D.filtration.gate V (analytificationOfGate D.gate V) p) :=
  rfl

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check pureAfterGAGABField
#check pureG0BField_fiber_top
#check chartHodgeStatement_of_fiberTop_iff
#check chartHodgeStatement_pure_kill
#check pureG0BDatum
#check pureG0BDatum_chartHodgeStatement_iff
#check bigrading_eq_of_component
#check bigrading_weightZero_unique
#check bigrading_eq_of_subsingleton
#check afterGAGA_weightZero_agree
#check g0B_deadWeight_free
#check HodgeConjugation_map_unique
#check conjugateSpan_mono
#check gateComponents_spans
#check gateComponents_indep
#check hodgeBigradingOfGate
#check hodgeBigradingOfGate_component
#check hodgeBigradingOfGate_ppComponent
#check rationalHodgeSubspace_ofGate
#check g0B_field_of_filtration
#check classicalG0InputsAfterGAGA_of_G0B
#check classicalG0Inputs_of_G0B
#check classicalG0Inputs_of_G0B_hodgeBigrading

#print axioms pureAfterGAGABField
#print axioms pureG0BField_fiber_top
#print axioms chartHodgeStatement_of_fiberTop_iff
#print axioms chartHodgeStatement_pure_kill
#print axioms pureG0BDatum
#print axioms pureG0BDatum_chartHodgeStatement_iff
#print axioms bigrading_weightZero_unique
#print axioms bigrading_eq_of_subsingleton
#print axioms afterGAGA_weightZero_agree
#print axioms g0B_deadWeight_free
#print axioms HodgeConjugation_map_unique
#print axioms conjugateSpan_mono
#print axioms gateComponents_spans
#print axioms gateComponents_indep
#print axioms hodgeBigradingOfGate
#print axioms hodgeBigradingOfGate_ppComponent
#print axioms rationalHodgeSubspace_ofGate
#print axioms g0B_field_of_filtration
#print axioms classicalG0InputsAfterGAGA_of_G0B
#print axioms classicalG0Inputs_of_G0B
#print axioms classicalG0Inputs_of_G0B_hodgeBigrading

end GSTG0BArbitraryWorld

end -- noncomputable section
