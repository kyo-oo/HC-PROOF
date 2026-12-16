# A2 REPORT — Contract, Spine Exact Definitions, Owner-Native Route, Source Census, Verdict

Task ID A2 (Wave A recon, GST Hodge campaign). RESEARCH ONLY. All file reads done at repo
`/home/z/hc-repo`, branch `integration/gst-hodge-proof-spine`, HEAD
`0135c834e7bba8a1d3010c574c02ac39d6113ab6` (verified with `git log --oneline -1`; not modified).

Sources read in full:
- `research/proof-assembly/target-contract.md` (943 lines, complete)
- `research/proof-assembly/gst-owner-native-execution.md` (195 lines, complete)
- `GSTHodgeProofSpine.lean` (40 lines, complete), `GSTHypothesisBBHSAssembler.lean` (149, complete),
  `GSTNativeWorldtraceSourceReturn.lean` (286, complete), `GSTHodgeNativeWorldtraceOrbit.lean` (242, complete)
- Supporting spine files for verbatim definitions: `GSTHodgeSingleHypothesisOrbitCore.lean`,
  `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean`,
  `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean`,
  `GSTClassicalHodgeFiniteClosedCorrespondence.lean`,
  `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean`,
  `GSTGeometricRealizationStage2G.lean`, `GSTClassicalHodgeExactClayStatement.lean`,
  `GSTClassicalHodgeFiberedCosmology.lean`, `GSTHodgeTriangularDischarge.lean`,
  `GSTHodgeOrbitFrontier.lean` (§ around `weight_of_full_realized_span`),
  `GSTNativeCurvaturePath.lean`, `GSTUniversalClosure.lean`, plus census reads (below).

---

## 1. CONTRACT OPERATIVE RULES (target-contract.md, every operative rule extracted)

Header law: Base integration commit `acebccbff47f3ec639e2a35e9d8a821614728439`.
"Only existing GST mathematics and deductions from it are admitted. No twelve-cell seed,
no surrogate carrier, no new geometric axioms." Current execution is the owner-native
source return (`gst-owner-native-execution.md`); the classical-first sections below it in
the contract are "preserved as historical research, not authorization to substitute a
different proof route."

### 1.1 The gate table (exact, never interchangeable)

| Gate | Exact declaration / required witness | Scope |
|---|---|---|
| G0 | Independently justified canonical `HodgeBigradedBettiData V` family | "The Stage-2G structure alone permits arbitrary cycle-class maps." (i.e. G0 must be genuine: actual rational singular cohomology + actual cycle-class map; arbitrary data are excluded) |
| G1 | `GSTHodgeSingleHypothesisConditional.NativeGSTSingleFoldOrbitLaw V H` | Every codimension p, one realized word and native seed whose orbit is cyclic |
| G2 | `GSTHodgeProofSpine.GSTHypothesis data` | G1 for **every** smooth projective complex scheme V, same canonical family |
| Landing | `GSTHodgeProofSpine.stage2G_of_GST data` | Proven implication G2 → Stage-2G |
| Exact wording | `GSTHodgeProofSpine.closeFamily data` | Same G2 implies both elementwise rational algebraicity and finite rational combinations |

### 1.2 Modus ponens and non-substitution rules
- "Modus ponens is mandatory: once G2 is actually proved for G0, apply the existing landing
  immediately."
- "A theorem proving G2 for one model, or a theorem with G2 as a premise, is not a proof of G2."
- "No new definition of `GSTHypothesis` is permitted in the active proof."

### 1.3 Route tree (as stated)
- Zero Hodge fiber: `GSTTriangularAt.native` supplies the zero-word case.
- Nonzero fiber: obtain a genuine same-X native seed and realized word.
  - Triangular route: nonzero successive pivots and coverage.
  - Readout route: same target, intertwining, surjectivity, source spanning.
  - Forward graph route: actual geometric graph, canonical degree comparison, actual
    native seed; spectral arithmetic then gives conditional cyclicity.
- Source birth: effective Chow return / controlled excess / integrable bundle.
  "These are independent construction attempts, not assumptions that may be silently fed
  to the landing."

### 1.4 The exact discriminator (route rule)
For a realized word C, let O be the span of its actual orbit. O is invariant, contains the
seed; conversely every invariant channel containing the seed contains O. Hence
**O = top iff no proper invariant seed channel exists**. Use
`GSTHodgeOrbitFrontier.lean` to reject candidate words independent of finite rank.
Three-channel [2+i] discriminator: fold matrix in branch ordered basis (ambient b,
exceptional e, T e) is `{{25,0,0},{0,0,-625},{0,1,-14}}`; exact orbit determinant
`1600 a (b² − 14bc + 625c²) = 1600 a ((b−7c)² + 576c²)`; nonzero over Q ⟺ a ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0).
Checked in Lean: `exceptional_pair_spans`, `mixed_channel_cover`,
`span_of_arbitrary_mixed_weil_seed` (arithmetic companion `GSTWeilSeedDiscriminator.lean`;
the forward-graph adapter `forwardGraph_weight_discharge_mixed_seed` is in CI).
"This narrows the required geometric construction to finding any nonzero exceptional
component in an actual source on this fourfold. It does not supply the source or extend the
three-channel block to all X." The graph has two disconnected invariant blocks; iterating
the same block-diagonal fold cannot create an exceptional component from an ambient seed —
"Attack the source birth directly rather than repeating rank computations."

### 1.5 Verification law
- "One active import cone; diagnostic library checked separately."
- "Green CI for the conditional spine or diagnostics is not an unconditional theorem
  certificate."
- Completion requirement: "a closed Lean term of exactly `GSTHypothesis data` for the
  justified canonical family, plus the landing and its axiom receipt" (standard axioms
  only: propext, Classical.choice, Quot.sound; no sorryAx, no new source axiom).

### 1.6 Finite period-error return (route rule)
`GSTHodgeOrbitFrontier.lean` contains the finite error-budget route: actual source classes
spanning U with coordinate errors ε, n·ε < 1 ⇒ U = top (via the GST separator). U = orbit
span gives exactly IsKrylovCyclic; U = full native image gives native Hodge representatives
without the single-word conclusion. Quotient upgrade: only the missing residual dimension r
matters, r·ε < 1. "The actual-X source/orbit family must still be constructed; arithmetic
approximation on a synthetic carrier is not accepted."

### 1.7 Owner correction (2026-12-08) — scope of classical mathematics
"Historical phase: classical mathematics was authorized alongside GST. As of the owner
correction on 2026-12-08, the active route returns to owner GST definitions and deductions
first; classical mathematics is allowed only in direct support of a native geometric step."
The corrected aggregate category is NOT substituted for the original strict target; scoped
classical algebraicity is NOT universal source birth.

### 1.8 Standing target-invariance rule (repeated at the end of every historical section)
All classical trials (determinantal folds, Weil graph closure, CM Hilbert basis, plane-blowup
pencil fold, Siu concentration, homogeneous multiplicity realization, universal strict
converse via projective collision recycling, primitive-middle reduction, small-Chow support,
K3 determinant, nodal completion, ample cover barrier, quadric discriminant, affine thimble,
nodal localization, quadratic spectral anchor, stable base locus, smooth degeneracy, signed
local words, ordinary multiple points, birational moving fibers, atlas Gram/base-excess,
Fermat distribution/conformal cone/symmetric cover/prime-degree closure, adjoint/evaluation
matroid/multi-source adjoint, K0 deformation/nodal source-energy, split-binary
join/infinitesimal/relative-component, quadric incidence/Vandermonde/conic involution,
connected ample primitive, relative Hilbert trace, linear-system base trace, mixed residue /
intrinsic CI criterion / eventual ideal / all even-support transfer, connected balanced
native sources, universal Cayley incidence / linkage / multiplication quiver) are recorded
with their scopes, and every one carries the operative caveat: they do **not** assert
universal source birth on arbitrary X; the exact `GSTHypothesis` and the proved implication
are unchanged. Representative operative wording (§2026-12-07 closing): "The original
arbitrary-X source gate remains the same Θ_D(α)≠0 / actual native residual source target."

### 1.9 Quarantine rule (verified in repo)
`GSTDegenerateFamilyRefutation.lean` proves `not_forall_GSTHypothesis : ¬ ∀ data : HodgeDataFamily, GSTHypothesis data`
via `degenerateFamily` (discrete analytification + `stashBigrading` + zero cycle-class map)
failing at `twelvePointWorld`, weight 0, through the nonzero augmentation class
(`not_GSTHypothesis_degenerateFamily`, `not_GSTHypothesis_of_zeroCycleClass_at_live_world`).
Per BOSS this is the WRONG target for the campaign: the artificial ∀-data formulation is
excluded by G0. The contract itself encodes this: "The provable universal target must
quantify over an independently justified canonical family (G0 of the target contract),
never over arbitrary data."

---

## 2. SPINE DEFINITIONS (verbatim)

### 2.1 The public spine — `GSTHodgeProofSpine.lean` (complete file body, lines 11–40)

```lean
namespace GSTHodgeProofSpine

abbrev HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V

def GSTHypothesis (data : HodgeDataFamily) : Prop :=
  ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)

def HodgeConclusion (data : HodgeDataFamily) : Prop :=
  ∀ V, EveryHodgeClassIsRationalAlgebraic (data V) ∧
    EveryHodgeClassIsFiniteRationalCombination (data V)

theorem closeAt
    {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V}
    (h : NativeGSTSingleFoldOrbitLaw V H) :
    EveryHodgeClassIsRationalAlgebraic H ∧ EveryHodgeClassIsFiniteRationalCombination H :=
  ⟨exactHodge_of_one_GST_fold_orbit h, finiteRationalCombination_of_one_GST_fold_orbit h⟩

theorem closeFamily (data : HodgeDataFamily) (h : GSTHypothesis data) :
    HodgeConclusion data :=
  fun V => closeAt (h V)

theorem stage2G_of_GST (data : HodgeDataFamily) (h : GSTHypothesis data) :
    ∀ V, BigradedBettiHodgeStatement V (data V) :=
  fun V => (everyHodgeClassIsRationalAlgebraic_iff_stage2G (data V)).mp
    (closeFamily data h V).1

#print axioms closeFamily
#print axioms stage2G_of_GST

end GSTHodgeProofSpine
```
Signatures requested by the mission:
- `closeFamily (data : HodgeDataFamily) (h : GSTHypothesis data) : HodgeConclusion data`
- `stage2G_of_GST (data : HodgeDataFamily) (h : GSTHypothesis data) : ∀ V, BigradedBettiHodgeStatement V (data V)`

### 2.2 G1 — `GSTHodgeSingleHypothesisOrbitCore.lean:29–34`

```lean
def NativeGSTSingleFoldOrbitLaw
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat,
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.IsKrylovCyclic
```
Header comment: "The realized correspondence certificate contains an actual native cycle
operator and an exact cycle-class commuting square, not a free linear operator or a
preselected Hodge-to-Chow inverse."

### 2.3 Stage-2G semantic data — `GSTGeometricRealizationStage2G.lean:126–137, 150–157`

```lean
structure HodgeBigradedBettiData
    (V : SmoothProjectiveComplexScheme) where
  analytification : AnalytificationData V
  hodgeBigrading :
    ∀ p : Nat,
      HodgeBigrading
        (RationalSingularCohomology analytification (2 * p))
        (2 * p)
  cycleClass :
    ∀ p : Nat,
      codimensionCycles V.X p →ₗ[ℚ]
        RationalSingularCohomology analytification (2 * p)

def BigradedBettiHodgeStatement
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) : Prop :=
  ∀ p : Nat,
    rationalHodgeSubspace (H.hodgeBigrading p) ≤
      LinearMap.range (H.cycleClass p)
```
`rationalHodgeSubspace` (same file, 103–109) is `((D.ppComponent).restrictScalars ℚ).comap
(complexificationMapQ VQ)` — rational Hodge classes are NOT independent input; they are the
pullback of the complex H^(p,p) summand. `ClassicalHodgeFiber V H p` (in
`GSTClassicalHodgeFiberedCosmology.lean:44–48`) is literally
`rationalHodgeSubspace (H.hodgeBigrading p)` — the genuine rational (p,p) fiber.

### 2.4 Exact Hodge wordings — `GSTClassicalHodgeExactClayStatement.lean:49–65`

```lean
def EveryHodgeClassIsRationalAlgebraic : Prop :=
  ∀ p : Nat,
  ∀ alpha : RationalSingularCohomology H.analytification (2 * p),
    alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ Z : codimensionCycles V.X p,
        H.cycleClass p Z = alpha

def EveryHodgeClassIsFiniteRationalCombination : Prop :=
  ∀ p : Nat,
  ∀ alpha : RationalSingularCohomology H.analytification (2 * p),
    alpha ∈ rationalHodgeSubspace (H.hodgeBigrading p) →
      ∃ phi : FiniteCodimensionPresentation V.X p,
        phi.sum (fun x q =>
          q • H.cycleClass p (codimensionPointCycle V.X p x)) = alpha
```
plus `everyHodgeClassIsRationalAlgebraic_iff_stage2G` (Stage-2G target = ordinary elementwise
rational Hodge conjecture) and `rationalAlgebraic_iff_finiteRationalCombination`.

### 2.5 The letter structure (genuine geometry) —
`GSTClassicalHodgeFiniteClosedCorrespondence.lean:72–78`,
`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:113–120, 231–237`

```lean
structure FiniteClosedCorrespondence
    (V : SmoothProjectiveComplexScheme) where
  carrier : Scheme
  intoProduct : carrier ⟶ selfProduct V
  closedImmersion : IsClosedImmersion intoProduct
  leftFiber_finite : ∀ x : V.X,
    ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite

noncomputable def nativeOperator
    (K : FiniteClosedCorrespondence) (p : Nat) :
    codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p := …

def RealizesAmbientOnPoints
    (K : FiniteClosedCorrespondence V)
    (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)) : Prop :=
  ∀ x : CodimensionPoint V.X p,
    H.cycleClass p (K.nativePointImage p x) =
      T (H.cycleClass p (codimensionPointCycle V.X p x))
```

### 2.6 Realized letters and words — `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67–76, 120–132, 197–208, 256–262`

```lean
structure RealizedFiniteClosedCorrespondence
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (p : Nat) where
  geometry : FiniteClosedCorrespondence V
  cohomologyOperator :
    RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)
  realizes_on_points :
    geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator

def HodgeCompatible
    (R : RealizedFiniteClosedCorrespondence V H p) : Prop :=
  ∀ alpha : ClassicalHodgeFiber V H p,
    R.cohomologyOperator alpha.1 ∈
      rationalHodgeSubspace (H.hodgeBigrading p)

noncomputable def hodgeOperator
    (R : RealizedFiniteClosedCorrespondence V H p)
    (hR : R.HodgeCompatible) :
    Module.End ℚ (ClassicalHodgeFiber V H p) := …

abbrev WeightedRealizedCorrespondence
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (p : Nat) :=
  ℚ × RealizedFiniteClosedCorrespondence V H p

abbrev RealizedCorrespondenceWord
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (p : Nat) :=
  List (WeightedRealizedCorrespondence V H p)

noncomputable def realizedWordPair :
    RealizedCorrespondenceWord V H p → CycleClassOperatorPair V H p
  | [] => CycleClassOperatorPair.zero
  | (q,R) :: W =>
      CycleClassOperatorPair.add
        (CycleClassOperatorPair.smul q R.operatorPair)
        (realizedWordPair W)
```
(A word is a finite list of rationally weighted realized correspondences; its pair is
sum-scaled recursively. `graphRealized` proves every actual scheme endomorphism graph is an
inhabitant, with the genuine geometric pushforward as native operator.)

### 2.7 The Krylov certificate, orbit and cyclicity —
`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51–62, 68–96, 123–125`

```lean
structure RealizedCorrespondenceKrylovCertificate
    (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V)
    (p : Nat) where
  word : RealizedCorrespondenceWord V H p
  word_hodge : ∀ alpha : ClassicalHodgeFiber V H p,
    (realizedWordPair word).cohomologyOperator alpha.1 ∈
      rationalHodgeSubspace (H.hodgeBigrading p)
  seedCycle : codimensionCycles V.X p
  seed_hodge :
    H.cycleClass p seedCycle ∈
      rationalHodgeSubspace (H.hodgeBigrading p)

noncomputable def hodgeOperator (C …) : Module.End ℚ (ClassicalHodgeFiber V H p) := …
noncomputable def seed (C …) : ClassicalHodgeFiber V H p :=
  ⟨H.cycleClass p C.seedCycle, C.seed_hodge⟩

noncomputable def nativeOrbit (C …) : Nat → codimensionCycles V.X p
  | 0 => C.seedCycle
  | n + 1 => (realizedWordPair C.word).cycleOperator (C.nativeOrbit n)

noncomputable def hodgeOrbit (C …) : Nat → ClassicalHodgeFiber V H p
  | 0 => C.seed
  | n + 1 => C.hodgeOperator (C.hodgeOrbit n)

def IsKrylovCyclic
    (C : RealizedCorrespondenceKrylovCertificate V H p) : Prop :=
  Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
```
Exact commuting square along the whole orbit: `nativeOrbit_cycleClass :
H.cycleClass p (C.nativeOrbit n) = (C.hodgeOrbit n).1`. Every orbit vector is algebraic
(`hodgeOrbit_algebraic`), hence `IsKrylovCyclic ⇒ AlgebraicHodgeSubspace = ⊤ ⇒ exists_cycle`
(∀ rational Hodge α, ∃ genuine codim-p cycle Z with `H.cycleClass p Z = α`).

### 2.8 Dead-chart discharge — `GSTHodgeTriangularDischarge.lean:56–91`

```lean
noncomputable def zeroWordCertificate (V …) (H …) (p : ℕ) :
    RealizedCorrespondenceKrylovCertificate V H p where
  word := [] … seedCycle := 0 …

def GSTTriangularAt (V …) (H …) (p : ℕ) : Prop :=
  Subsingleton (ClassicalHodgeFiber V H p) ∨
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, Nonempty (GSTTriangularFrame C)

theorem GSTTriangularAt.native
    (h : GSTTriangularAt V H p) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```
(plus `gst_of_triangular`, `stage2G_of_triangular`). The triangular route structure
`GSTTriangularFrame` (size, channel, seed_eq, pivot — ∀ n, n+1 < size, ∃ a ≠ 0 with
`C.hodgeOperator (channel n) − a • channel (n+1) ∈ prefix (n+1)`, covers — prefix size = ⊤)
gives `GSTTriangularFrame.cyclic` and `channel_has_native_cycle`.

### 2.9 The span-compilers — `GSTHodgeOrbitFrontier.lean:412–488`

```lean
theorem weight_of_realized_span_cyclic_fold
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (T : Module.End ℚ (ClassicalHodgeFiber V H p))
    (hT : T ∈ Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))))
    (v : ℕ → ClassicalHodgeFiber V H p)
    (hzero : v 0 = ⟨H.cycleClass p Z, hZ⟩)
    (hstep : ∀ n, v (n + 1) = T (v n))
    (hspan : Submodule.span ℚ (Set.range v) = ⊤) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic

theorem weight_of_full_realized_span
    {ι : Type*} (R : ι → RealizedFiniteClosedCorrespondence V H p)
    (hR : ∀ i, (R i).HodgeCompatible)
    (hfull : Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤)
    (Z : codimensionCycles V.X p)
    (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (d : ℕ) (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : b 0 = ⟨H.cycleClass p Z, hZ⟩) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic
```
(`weight_of_full_realized_span` compiles the shift operator T = b.constr(…) from the full
realized operator span and runs the Krylov orbit of the native seed b 0.)

### 2.10 The two-state curvature carry — `GSTNativeCurvaturePath.lean:22–27`

```lean
def carry (N : Module.End ℚ A) (g : ℕ → ℚ) (seed : A) : ℕ → A × A
  | 0 => (0, seed)
  | k + 1 =>
    ((carry N g seed k).2,
      (g (k + 1))⁻¹ •
        (N (carry N g seed k).2 + g k • (carry N g seed k).1))
```
with `carry_classes`: given the exact square `cl (N z) = T (cl z)` and curvature equations
`T (v (k+1)) = g (k+1) • v (k+2) − g k • v k`, every channel class v k is exactly
`cl (carry … k).1` — one native fold and its two states recover each channel, no per-channel
preimage.

---

## 3. OWNER-NATIVE ROUTE (gst-owner-native-execution.md — exact)

### 3.1 The single proof line (as stated)
1. Original GST: Worldtrace finite windows, complete cosmos, N-hole readout and curvature path.
2. Actual source on the original X: return a native codimension-p cycle in each missing
   primitive direction. No replacement carrier.
3. Strict native fold and one seed: use the existing exact cycle-class square, native pivot
   fusion and curvature recurrence.
4. GSTHypothesis, then `stage2G_of_GST` and `closeFamily` without modifying either statement.

### 3.2 The residue-window source-return theorem (exact statement, as in the md)
Setting: B a rational basis of the actual cohomology space on X; `dec(a) = ∑ᵢ aᵢ Bᵢ` for an
integral address; U = image of the actual native cycle-class map (a rational subspace).

> **Theorem.** Suppose for every k there is a native class in U with address
> `a + 3^k d_k`, for some integer vector d_k (d_k arbitrary, different at every depth).
> Then `dec(a) ∈ U`.

Proof (as recorded): if not, the branch's atomic separator provides ℓ killing U but not
`dec(a)`; clear the finitely many values `ℓ(Bᵢ)` with one positive integer D, put
`cᵢ = D ℓ(Bᵢ) ∈ ℤ`; the fixed charge `t = ∑ᵢ cᵢ aᵢ` is a nonzero integer; each actual source
witness gives `0 = t + 3^k ∑ᵢ cᵢ d_{k,i}`, so 3^k | t at all depths; but `3^|t| > |t|` —
contradiction. "The calculation never bounds d_k or the degrees of the cycles." For a
rational Hodge target α, clear once: find M > 0 and a with `M α = dec(a)`; with native
witnesses as above, `dec(a) = cl(Z)` for a genuine Z and `α = cl(Z/M)`.
"Distinct from the previous absolute-error or bounded-denominator return laws … the vectors
can go to infinity in the ordinary topology … proved by native integral readout, not by
classical deformation, Hodge loci, family descent or analytic calibration."
Lean kernel target: `actual_source_of_native_worldtrace_windows`. The law "does not assert
such witnesses exist for arbitrary X. Therefore the universal GST hypothesis is not
discharged by this module alone."

### 3.3 The unit-digit construction (exact, from the md)
One ternary digit suffices: if the native cycle-class map returns integral address a mod 3,
write the actual class as `dec(a + 3r)`; choose a native return for r mod 3^k, say
`cl(Y) = dec(r + 3^k e)`; then the ACTUAL cycle Z − 3Y has class
`dec(a + 3r) − 3 dec(r + 3^k e) = dec(a − 3^{k+1} e)`. Starting from the zero cycle at depth
zero this constructs arbitrarily deep returns by induction; a base-three request only needs
digits 0,1,2. "In fact, only the n unit digit sources are required in a rank-n residual":
given actual cycles Z_j with residual readings `B_j + 3 dec(d_j)`, the integer combination
`∑ a_j Z_j` has residual address `a + 3 ∑ a_j d_j`; the same works modulo the old genuine
algebraic subspace W, with a cycle from W correcting the final error. No exact
representative of any basis target assumed; unbounded absolute errors allowed.

### 3.4 F = I + 3E (the exact finite cycle formula)
Place the integer residual coordinate columns d_j in E; the actual witness classes have
matrix **F = I + 3E**. det(F) ≡ 1 (mod 3) by the permutation expansion, hence det(F) is a
nonzero rational integer. For any rational coordinate vector v the explicit native packet is

    Z(v) = ∑_j (adj(F) v)_j / det(F) · Z_j,

whose residual class is exactly v by the adjugate identity. If this is a quotient, the
remaining difference lies in the old native sector W and is removed by an actual old cycle.
"If the witnesses were finite linear combinations of the orbit, the entire construction
remains in the SAME orbit, and no further strict correspondence is required."
Wolfram exact check (`gst-native-worldtrace-check.wl`): E = {{2,−3,5},{4,0,−7},{1,5,2}},
v = {11,−19,25}, det(F) = 6232, det(F) mod 3 = 1, exact coefficients
{605/1558, 3241/3116, 3665/3116}; all seven residue depths returned zero errors modulo
their powers of 3 while ordinary errors grew. "A numeric check of the arithmetic, not a new
original-X geometric witness."

### 3.5 Curvature + radix carry (exact)
Consecutive owner spectral addresses have original gap 10 ≡ 1 (mod 3). Use the defined
two-state native carry with unit gap: (prev, current) → (current, T·current + prev). "If the
same realized fold preserves integral address carries and its seed and local curvature
equations agree with the target channels modulo three, induction gives a ternary unit source
in its SAME orbit for every channel. Arbitrarily large carry errors are allowed at every
step. There is no need for exact pivot values, a different correspondence at every channel,
or an auxiliary variety." Stress script `gst-native-worldtrace-curvature-check.wl` at ranks
1, 2, 3, 4, 8, 14, 24, 32: every determinant ≡ 1 mod 3, every frame ≡ I mod 3, largest carry
error 65 decimal digits at rank 32 — arithmetic confirmation only.

### 3.6 Fold-pair scale normalization (exact)
A unit residue need not arrive with coefficient one: `cl(Z_j) = s_j B_j + 3^k dec(d_j)`,
`s_j = 3^v u`, u not divisible by 3, v < k. The actual rational native cycle `3^(−v) Z_j`
has residual class `u B_j + 3^(k−v) dec(d_j)`; choose t ∈ {1,2} with `t·u ≡ 1 (mod 3)`,
`t·u = 1 + 3c`; multiplying by t gives class `B_j + 3(c B_j + t·3^(k−v−1) dec(d_j))` — an
integral decoded address. "The same exact source-return law accepts differently scaled
owner-native fold-pair witnesses, provided the first live ternary digit is not contaminated
by its higher carry. This calculation does not assert the universal geometric birth."

### 3.7 Direct landing adapter (exact, as stated)
"The adapter GSTHodgeNativeWorldtraceOrbit uses the exact strict, realized correspondence
certificate C. Its orbit span U is a rational subspace containing only actual cycle classes.
The owner radix result can be applied directly to U, or to the quotient by known orbit
channels W. If the unit witnesses are obtained from this SAME orbit, the unchanged
IsKrylovCyclic holds; `GST_of_native_worldtrace_iterates` then produces the exact
GSTHypothesis for the unchanged family."

### 3.8 THE EXACT REMAINING GEOMETRIC INPUT (as stated, md lines 99–103)
> "These are algebraic source-construction operations on already genuine native witnesses.
> **The remaining geometric input is the existence of the n unit-digit witnesses on every
> actual original-X primitive residual.** As an equivalent criterion, it is not itself a new
> proof of their unrestricted existence."

### 3.9 Verification receipt (as stated)
At commit `7ea497f27237ba9f4ba7c9136ae49f5a786fe267`, GST Proof Spine run 48053158674
completed (8930 jobs); `GSTHodgeNativeWorldtraceOrbit` and its actual original GST landing
kernel-checked; only standard foundational axioms (propext, Classical.choice, Quot.sound);
no sorryAx, no new source axiom.

---

## 4. SOURCE/SUPPLY CENSUS TABLE

Census of repo theorems that PRODUCE native/algebraic sources, letter supplies, or G2
certificates. "Genuine-geometry status" answers: does it apply to actual smooth projective V
with actual cycle-class map (G0-type), or only to synthetic/model data? (All Lean files
below are at repo root unless noted.)

### 4.1 The worldtrace arithmetic core — `GSTNativeWorldtraceSourceReturn.lean` (abstract module layer)

| Theorem | File | Exact hypotheses | Produces | Genuine-geometry status |
|---|---|---|---|---|
| `decoded_integral_readout` | GSTNativeWorldtraceSourceReturn.lean:33 | basis b of ℚ-module M, ℓ linear, D:ℕ, c:ℤ with `D * ℓ(b i) = c i` | integral charge readout identity | abstract (A/M arbitrary) |
| `ternary_window_detects` | :48 | t:ℤ, t ≠ 0 | ¬ (3^|t| ∣ t) | arithmetic |
| `mem_of_native_worldtrace_windows` | :61 | basis b, submodule U, address a; `hwindow : ∀ k, ∃ d, decode b (a + 3^k·d) ∈ U` | `decode b a ∈ U` | abstract; witnesses must already be native (in U) |
| **`actual_source_of_native_worldtrace_windows`** | :102 | `cl : A →ₗ[ℚ] M`, basis b, α, D>0, a with `D•α = decode b a`; `hwindow : ∀ k, ∃ (Z : A) d, cl Z = decode b (a + 3^k·d)` | `∃ Z, cl Z = α` — an actual A-element preimage | **Genuine-capable**: applies to A = codimensionCycles V.X p, M = actual cohomology, cl = actual cycle-class map, IF the window witnesses Z are genuine native cycles; does not assert their existence |
| `actual_windows_of_one_digit_source` | :123 | one-digit witnesses `∀ a, ∃ Z d, cl Z = decode b (a + 3·d)` | all-depth windows by induction (Z − 3Y) | abstract, consumes witnesses |
| `all_addresses_of_ternary_digit_sources` | :155 | digit witnesses on addresses in {0,1,2} | one-digit witnesses for ALL integral addresses (a = r + 3·(a/3) split) | abstract |
| **`actual_source_of_ternary_digit_sources`** | :179 | `hdigit : ∀ a (0 ≤ aᵢ < 3), ∃ Z d, cl Z = decode b (a + 3·d)` | `Function.Surjective cl` | **Genuine-capable**; the digit-witness hypothesis is the frontier |
| `decode_weighted_packets`, `decode_ternary_carry` | :202, :211 | — | packet additivity / carry decode identities | arithmetic |
| **`actual_source_of_unit_digit_sources`** | :221 | `hunit : ∀ j, ∃ Z d, cl Z = b j + 3 • decode b d` (one witness per basis unit digit) | `Function.Surjective cl` — all digit packets from n witnesses | **Genuine-capable**; exactly the n unit-digit witnesses the owner route still needs |
| **`actual_source_of_residual_unit_digit_sources`** | :251 | W ≤ range cl, basis of M ⧸ W, unit witnesses in the quotient: `∀ j, ∃ Z d, W.mkQ (cl Z) = b j + 3 • decode b d` | `Function.Surjective cl` (old-channel W correction) | **Genuine-capable**; quotient/residual form of the same frontier |

### 4.2 The worldtrace orbit landing — `GSTHodgeNativeWorldtraceOrbit.lean` (namespace GSTHodgeProofSpine)

| Theorem | File | Exact hypotheses | Produces | Genuine-geometry status |
|---|---|---|---|---|
| `cyclic_of_native_worldtrace_unit_orbit` | :123 | certificate C, basis b of ClassicalHodgeFiber; `hunit : ∀ j, ∃ y ∈ span(range C.hodgeOrbit), ∃ d, y = b j + 3 • decode b d` | `C.IsKrylovCyclic` | genuine V,H; witnesses must live in the SAME certificate orbit (unit digit mod 3) |
| `cyclic_of_native_worldtrace_residual_orbit` | :144 | C, W ≤ orbit-span, basis of fiber ⧸ W, unit witnesses in quotient inside orbit span | `C.IsKrylovCyclic` | genuine; residual form |
| `cyclic_of_native_worldtrace_iterates` | :170 | C, basis b, `hunit : ∀ j, ∃ k d, C.hodgeOrbit k = b j + 3 • decode b d` | `C.IsKrylovCyclic` | genuine; single-orbit-iterate form (no exact basis equality required) |
| `cyclic_of_native_worldtrace_curvature` | :185 | C, r, basis (Fin (r+1)), address path v with v(j+1) = b j, v 0 = 0; `PreservesCarry b C.hodgeOperator`; `SameDigit b C.seed (v 1)`; edges `SameDigit b (T(v(k+1)) + v k) (v(k+2))` | `C.IsKrylovCyclic` | genuine; the ternary-carry curvature criterion (arbitrary carry errors) |
| **`GST_of_native_worldtrace_iterates`** | :225 | family data; per (V,p): ∃ C, n, basis (Fin n) of the fiber, with ∀ j, ∃ k d, `C.hodgeOrbit k = b j + 3 • decode b d` | **`GSTHypothesis data`** (full G2) | genuine; the exact G2 assembler of the owner-native route — hypothesis is the per-chart orbit unit-digit supply, NOT discharged |

Also: `GSTNativeWorldtraceCurvature.SameDigit / PreservesCarry / worldtrace_curvature_carry /
unit_carry_mem` (:29–108) — abstract carry algebra feeding the above.

### 4.3 The BBHS assembler — `GSTHypothesisBBHSAssembler.lean` (+ mirror in `GSTUniversalClosure.lean`)

RealizedLetterSupply, VERBATIM (named form, `GSTUniversalClosure.lean:170–178`; the
assembler carries the identical hypothesis inline as `hsupply`, `GSTHypothesisBBHSAssembler.lean:119–126`):

```lean
def RealizedLetterSupply (data : HodgeDataFamily) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
    Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
    ∃ (d : ℕ)
      (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V (data V) p))
      (ι : Type)
      (R : ι → RealizedFiniteClosedCorrespondence V (data V) p)
      (hR : ∀ i, (R i).HodgeCompatible),
    Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤
```

Assembler theorem VERBATIM (`GSTHypothesisBBHSAssembler.lean:116–127`):

```lean
theorem GSTHypothesis_of_bigradedBetti_and_letter_supply
    (data : GSTHodgeProofSpine.HodgeDataFamily)
    (hbbh : ∀ V, BigradedBettiHodgeStatement V (data V))
    (hsupply : ∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
      Subsingleton (ClassicalHodgeFiber V (data V) p) ∨
      ∃ (d : ℕ)
        (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V (data V) p))
        (ι : Type)
        (R : ι → RealizedFiniteClosedCorrespondence V (data V) p)
        (hR : ∀ i, (R i).HodgeCompatible),
      Submodule.span ℚ (Set.range (fun i => (R i).hodgeOperator (hR i))) = ⊤) :
    GSTHodgeProofSpine.GSTHypothesis data
```
i.e. **supply (dead-or-live with full realized operator span) + BBHS (= the Stage-2G Hodge
statement, which also hands the first basis vector as a native seed) ⇒ G2**, exactly.
Consumed pieces: `weight_of_full_realized_span`, `zeroWordCertificate`/subsingleton branch
(`exists_cyclic_certificate_of_subsingleton_fiber`, :89), `bigradedBettiHodgeStatement_iff_explicit_witness`.
Module doc honestly records: the two premises are ONE frontier (orbit trap) — the supply
secretly contains the Hodge statement. Genuine-geometry status: the assembler itself is pure
glue over green pieces on genuine V,H; **it creates no sources**. Mirror restatements:
`GSTUniversalClosure.GSTHypothesis_of_bigradedBetti_and_letter_supply` (:191),
`universal_GSTHypothesis_iff` (:207), `universal_GSTHypothesis_iff_hodge_conjecture` (:217),
`exists_cycle_of_letter_supply_and_seed` (:246, supply + one seed ⇒ elementwise cycle
representatives — the orbit-trap firewall).

### 4.4 Genuine-geometry source/supply producers (conditional)

| Theorem | File | Exact hypotheses | Produces | Genuine-geometry status |
|---|---|---|---|---|
| `originalX_sources_of_cardinal_capacity` | GSTCardinalTernaryGeometryReturn.lean:31 | genuine V,H,p; NegligibleWorlds J; basis (Fin (n+1)) of the Hodge fiber; world-subspaces U; `returnLaw : ∀ x, ¬negligible {s | x ∈ U s} → x ∈ AlgebraicHodgeSubspace V H p`; capacity `3^n < Nat.card (recurrentLabels …)` | `∀ x : ClassicalHodgeFiber V H p, ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = x.1` | **Genuine V, actual cycle-class map**; but `returnLaw` + capacity are themselves source-population hypotheses (negligible-worlds marking), not discharged |
| `originalX_sigma_of_cardinal_capacity`, `originalX_cyclic_of_cardinal_capacity`, `strictPermanent_cyclic_of_cardinal_capacity` | :58, :74, :102 | as above (+ successor fold in realized operator span) | permanent Sigma packets / cyclic certificate | same frontier |
| `originalX_sources_of_prime_capacity`, `originalX_sources_of_mixed_capacity`, `originalX_sources_of_finite_hilbert_tolerance` | :248, :265, :490 | radix-q analogues (prime/mixed radix, Hilbert tolerance 1/(n+1)) | sources / surjectivity | same frontier |
| `GSTHypothesis_iff_finite_prime_capacity` | :362 | family + per-chart finite basis availability | iff between G2 and per-chart cardinal readout | genuine reformulation, no new content |
| **`GSTHypothesis_of_prime_recurrent_capacity`** | :393 | family, prime q, NegligibleWorlds J, per-chart: dead-or-{basis, U, returnLaw, q^n < card(radixRecurrentLabels), successorFold in realized span} | **`GSTHypothesis data`** (G2) | genuine; all supply hypotheses conditional — no discharge |
| `GSTHypothesis_of_cardinal_digit_folds` | GSTHilbertFamilyReturn.lean:423 | family, J, `∀ V p, CardinalDigitFoldAt V (data V) p J` (dead or digit-decentralized unit witnesses + successor fold in span) | **`GSTHypothesis data`** | genuine; per-chart digit supply conditional |
| `actual_target_cycle_of_geometric_multi_source_birth`, `actual_hodge_range_of_geometric_multi_source_birth` | GSTUniversalChowRetractToTarget.lean:192, 228 | `GeometricMultiSourceChowBirth X H p ι` (genuine Chow/Betti source maps + hodgeSpan) + BBHS at each source | ∃ genuine codim-p cycle on X with class α; `rationalHodgeSubspace ≤ range cycleClass` | genuine; the birth packet (source schemes + maps + Hodge-spanning) is the input — not constructed for arbitrary X |
| `hodge_at_fixed_weight_of_geometric_birth`, `hodge_cycles_on_geometric_blowup`, `geometric_blowup_from_strictly_lower_center_weights`, `geometric_blowup_codimension_two_from_center_divisors` | same file :556, :503, :594, :615 | Gysin/blowup packets + source-weight algebraicity (codim-2 version needs only (0,0),(1,1)) | HodgeAtWeight at target | genuine transfer theorems; reduce target to lower weights/known units, do not birth universal sources |
| `every_target_Hodge_from_scalar_K3_Chow_retract`, `all_target_Hodge_classes_covered_from_K3_source` | GSTK3GeometricSourceToArbitraryX.lean:58, 88 | genuine K3 product packet G + divisor words + transcendental readout (Kunneth-kernel + scalar endomorphisms) + `NativeHodgeRetract Y X D H 2 p` | ∃ cycle on arbitrary X for every target Hodge class | genuine; the retract is "very restrictive geometry, not a hidden universal axiom" — no retract proved for arbitrary X |
| `prescribed_alpha_monomial_source_class`, `prescribed_original_GST_wave_square` | GSTOriginalXDivisorMonomialRankBirth.lean:114, 129 | `OriginalMonomialPairing` (actual divisor-monomial cycles + detectors + naturality) + invertible minor `inv * intersectionMinor = 1` | native cycle realizing the Lefschetz projector of α; 12-source physical GST square | genuine; needs an invertible intersection minor of the actual divisor-monomial matrix (rank not assumed); covers the monomial-projection sector, not all Hodge classes |
| `originalX_two_native_source_directions_independent` | GSTImageThreeGeometricTwoSourceBirth.lean:86 | actual native cycles Z₂,Z₃ (PREMISES) + two detectors killing old span + nonzero 2×2 minor | independence of cl(Z₂), cl(Z₃) mod old | genuine; the births Z₂,Z₃ are explicit premises, "NOT assumed to follow from the … 12-state information-space calculation" |
| `closedCurvatureWord_cycle/_betti/_class` + `ClosedCurvatureGeometry` | GSTImageThreeAdvancedGeometricSource.lean:43–128 | five ACTUAL realized correspondences U,J,M,JM,MJ with exact composition witnesses | the 5-atom rational word U+J+aM+b·JM−b·MJ as a genuine RealizedCorrespondenceWord with the owner curvature action | genuine; constructing the five witnesses for arbitrary X,p is the "missing independent GEOMETRIC task" |
| `all_native_sources_reached_from_one_seed` (+ `sourceAction_seed_eq`, `commonReadoutOrbit_in_two_source_span`) | GSTUniversalChowSourceSaturation.lean:60 (49, 84) | ℓ with ℓ(seed)=1 (from ample degree) | surjectivity of the rank-one family `target ↦ sourceAction ℓ target seed` ON NATIVE ALGEBRAIC CYCLES; orbit firewall: any single common-readout fold stays in span{seed,target} | genuine (ℓ_h(h^p)=1 is geometrically realizable via Γ_Z correspondence); explicitly "surjectivity on native algebraic cycles, NOT surjectivity of the cycle-class map onto all Hodge classes" |
| `isKrylovCyclic_of_monogenic`, `native_GST_single_fold_orbit_law_of_dead_or_monogenic_weights`, `every_hodge_class_is_rational_algebraic_of_dead_or_monogenic_weights`, `master_package_of_dead_or_monogenic_weights` | GSTNativeSingleFoldOrbitLawLanding.lean:208, 241, 368, 540 | every weight dead, or monogenic: ∃ Z with cl(Z) Hodge and every Hodge x = r • cl(Z) | G1 / G2-level law + Hodge conclusions | genuine; monogenic-by-one-algebraic-cycle is a hypothesis; "no free lunch" lemmas (:276 `hodgeOrbit_zero_ne_zero_of_isKrylovCyclic`, §5) prove a cyclic certificate at a live weight FORCES a nonzero algebraic Hodge seed — the law is never vacuous |
| `span_of_arbitrary_mixed_weil_seed` + `exceptional_pair_spans`, `mixed_channel_cover` | GSTWeilSeedDiscriminator.lean:156 (+ GSTHodgeOrbitFrontier) | three-channel [2+i] Weil graph; seed (a,b,c) with a≠0, (b,c)≠(0,0) | orbit rank 1/2/3 exact inversion (`d e`, `d Te` formulas) | genuine arithmetic on the fixed fourfold graph; "does not construct an algebraic cycle realizing the mixed seed"; disconnected invariant blocks — no exceptional component from ambient seeds |
| `finiteHilbertTolerance` | GSTCardinalTernaryGeometryReturn.lean:435 | one native rational packet within 1/(n+1) of each basis vector | U = ⊤ | abstract approximation law (input to 4.4 rows), needs actual packets |

### 4.5 Model/synthetic-world producers (NOT G0-genuine)

| Theorem | File | Produces | Status |
|---|---|---|---|
| `the_unconditional_source_package_of_nontrivial_homology` | GSTSphereFenceOmegaDischarge.lean:368 | full 8-conjunct package (source families linearly independent, Hodge classes = explicit combinations, single-fold orbit law) on `finiteLineHodgeDataHonest M …` at `finiteLineAnalytificationUnconditional` | honest but MODEL family (finite-line worlds); contingent on `Nontrivial (H₂(unitSphere))`; not the canonical smooth projective family; not a G0 input |
| `not_GSTHypothesis_degenerateFamily`, `not_forall_data_GSTHypothesis` | GSTDegenerateFamilyRefutation.lean:262, 273 | refutation of ∀-data G2 via degenerate family (discrete analytification + stash bigrading + zero cycle-class) | **QUARANTINED** per BOSS: artificial ∀-data formulation, excluded by G0 (this refutation is exactly why G0 restricts to an independently justified canonical family) |
| `GSTTwelvePointLawLanding` (`twelvePointFoldWord`), `GSTQuadricFinalAssembly`, `GSTClayClosureOfGST`, waves/* (e.g. `interference_source_extraction`), `GSTGraphV2SelfExpandingCosmology` birth lemmas | various | words/certificates/orbits on fixed model worlds (twelvePointWorld, quadricWorld, graph cosmology) | model/synthetic or fixed-world data; cannot supply G2 for the canonical family |

### 4.6 Census summary
No theorem in the repo produces, unconditionally on genuine geometry, either (a) a source
for every Hodge class of an arbitrary actual V, or (b) the letter/unit-digit supply needed
by the G2 assemblers. Every genuine-geometry producer consumes its supply as an explicit
hypothesis (unit-digit witnesses, returnLaw/capacity markings, retract packets, invertible
intersection minors, monogenic generator, five-witness curvature geometry). This matches the
contract's repeated operative caveat and the owner-native doc's §"Actual source requirement".

---

## 5. VERDICT — the exact logical chain from genuine geometry to G2

Chain (canonical genuine family `data : HodgeDataFamily` fixing, per V, an
`HodgeBigradedBettiData` whose analytification is the actual rational singular cohomology,
whose hodgeBigrading is the actual Hodge bigrading, and whose cycleClass is the actual
cycle-class map):

1. **G0: the canonical genuine family itself.** — EXTERNAL INPUT / NOT A LEAN THEOREM IN REPO.
   The spine type only fixes the shape (`HodgeDataFamily := (V : SmoothProjectiveComplexScheme) → HodgeBigradedBettiData V`);
   the contract demands independent justification (genuine V: actual rational singular
   cohomology + actual cycle-class map). The quarantine verdict shows why arbitrary data
   fail. No file constructs or certifies the canonical family. **Status: SUPPLY-SIDE
   OBLIGATION (MISSING as a banked artifact; it is a definition-side input, not a lemma).**

2. **Dead charts are free.** — PROVEN. `Subsingleton (ClassicalHodgeFiber V H p)` ⇒ cyclic
   certificate exists (`zeroWordCertificate` + subsingleton branch; `GSTTriangularAt.native`
   dead disjunct; `exists_cyclic_certificate_of_subsingleton_fiber`). Standard axioms only.

3. **Live charts: arithmetic return machinery.** — PROVEN (kernel-checked, run 48053158674):
   - `actual_source_of_native_worldtrace_windows` (all-depth windows ⇒ exact membership/preimage);
   - one-digit reduction `actual_windows_of_one_digit_source` + `all_addresses_of_ternary_digit_sources`
     ⇒ `actual_source_of_ternary_digit_sources` (Function.Surjective cl);
   - unit-digit reduction `actual_source_of_unit_digit_sources` (n witnesses suffice);
   - residual form `actual_source_of_residual_unit_digit_sources` (mod old channels W);
   - F = I + 3E adjugate packet formula (Wolfram-verified arithmetic: det ≡ 1 mod 3);
   - scaled-witness normalization (s = 3^v u, t ∈ {1,2}) — all recorded in
     gst-owner-native-execution.md; carry algebra `SameDigit/PreservesCarry/worldtrace_curvature_carry`.
   These are unconditional theorems ABOUT the genuine cycle-class map, whose hypotheses are
   the window/digit/unit witnesses. **Status: PROVEN (arithmetic layer).**

4. **Live charts: the geometric witness supply.** — **MISSING. THE single open geometric gate.**
   Exact remaining input, verbatim from the owner route: "the existence of the n unit-digit
   witnesses on every actual original-X primitive residual" (gst-owner-native-execution.md);
   equivalently per-chart `CardinalDigitFoldAt`-style digit populations, or the
   `RealizedLetterSupply`/`weight_of_full_realized_span` live branch, or five-witness
   `ClosedCurvatureGeometry`, or a `GeometricMultiSourceChowBirth`/K3 retract. Every census
   producer in §4.4 consumes this as a hypothesis; none discharges it for arbitrary V.
   The "no free lunch" lemmas (`hodgeOrbit_zero_ne_zero_of_isKrylovCyclic` and the orbit-trap
   `exists_cycle_of_letter_supply_and_seed`) prove the supply is equivalent in strength to
   the Hodge statement itself — it cannot be weaker.

5. **Witnesses ⇒ cyclic certificate.** — PROVEN, three interchangeable sufficiency routes:
   `cyclic_of_native_worldtrace_unit_orbit` / `_residual_orbit` / `_iterates` /
   `_curvature` (GSTHodgeNativeWorldtraceOrbit), `weight_of_full_realized_span` +
   `weight_of_realized_span_cyclic_fold` (GSTHodgeOrbitFrontier), `GSTTriangularFrame.cyclic`
   (triangular route), `isKrylovCyclic_of_monogenic` (monogenic charts).

6. **Per-chart certificates ⇒ G2.** — PROVEN assemblers, each with the supply as hypothesis:
   `GST_of_native_worldtrace_iterates` (owner-native route; orbit unit-digit supply),
   `GSTHypothesis_of_bigradedBetti_and_letter_supply` (BBHS assembler; letter supply),
   `GSTHypothesis_of_prime_recurrent_capacity` / `GSTHypothesis_of_cardinal_digit_folds`
   (cardinal marking supplies). **The unconditional closed Lean term
   `GSTHypothesis data` for the canonical family does not exist anywhere in the repo.**
   Status: **G2 = MISSING (the campaign's target).**

7. **G2 ⇒ Stage-2G / Hodge conclusions.** — PROVEN. `stage2G_of_GST` (G2 ⇒ ∀ V,
   BigradedBettiHodgeStatement = Stage-2G), `closeFamily` (G2 ⇒ ∀ V, elementwise rational
   algebraicity ∧ finite rational combination), `closeAt` per world. Standard axioms only.
   "Modus ponens is mandatory: once G2 is actually proved for G0, apply the existing landing
   immediately."

### Net verdict
The campaign's logical skeleton is fully banked: dead charts free, arithmetic return laws
proven, three sufficiency routes from supplies to cyclicity proven, G2-assemblers proven,
landing proven, axiom receipts standard. The ONE missing link — and it is exactly the one
the owner-native document names — is the geometric supply on genuine geometry:
**for each live chart (V, p) of the canonical family, actual native cycles realizing the
unit ternary digits of the primitive residual (equivalently: any census-form supply of
§4.4) on the unchanged original X.** Until that supply is constructed for every chart of
the G0 family, `GSTHypothesis data` remains a hypothesis; the landing theorems
`stage2G_of_GST`/`closeFamily` are implications, not discharges, and per contract rule 1.2
"a theorem with G2 as a premise is not a proof of G2."
