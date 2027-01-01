# W21 — Realize the finite-left geometry with all point multiplicities (GLM session 037)

## Assignment
Exact extraction and status decision for the owner's "auxiliary-P finite-left strict-word
compiler" (DOT `2027-01-01-0953-ist.md` §1 → `research/proof-assembly/universal-strict-converse.md`
§§1–4); Mathlib-only file for the abstract rank-one law; audit of slice S09.

## Answer in one sentence
The compiler exists only as (a) a paper derivation and (b) a 46-line **fully abstract** Lean
termination lemma (`GSTStrictCollisionRecursion.lean`: `Carrier`/`Atom`/`M`, geometry packed
into a `step` hypothesis); it converts a **supplied** algebraic source and a **supplied**
complementary probe into a rank-one strict letter and produces neither, and no nonreduced
multiplicity is formalised anywhere in it.  Label: **REDUCED** (to an actual source —
**HODGE-STRENGTH**); the abstract rank-one law is **ABSTRACT-LEAN-UNCHECKED**.

## Exact statements relied on (file:line, quoted)

1. The compiler's only Lean file, `GSTStrictCollisionRecursion.lean:13-24` (whole content):
```lean
variable {Carrier Atom M : Type*} [AddCommMonoid M]
def pendingScore (score : Carrier → Atom → M) (todo : List Carrier) (w : Atom) : M :=
  (todo.map fun C => score C w).sum
theorem compile (score : Carrier → Atom → M) (rank : List Carrier → ℕ)
    (zeroScore : ∀ t, rank t = 0 → ∀ w, pendingScore score t w = 0)
    (step : ∀ L t, 0 < rank t → ∃ (L' : Carrier) (t' : List Carrier),
      rank t' < rank t ∧ ∀ w,
        score L' w + pendingScore score t' w = score L w + pendingScore score t w)
    (L : Carrier) (t : List Carrier) :
    ∃ K : Carrier, ∀ w, score K w = score L w + pendingScore score t w
```
   Its docstring (`:3-9`): "The purely algebraic termination and invariant of strict collision
   recycling … The finite projection, transversality and geometric realization are proved
   separately in the research note."  This is the only Lean module cited by the note (`:219`).
2. "Actual source" and "actual complementary probe" — paper only, `universal-strict-converse.md`:
   `:179-180` "every rank-one operator defined using an algebraic complementary probe and an
   algebraic source is in the rational strict word span"; `:168`
   `R_(E,Z)(α) = (∫_X α c_m(E)) cl(Z)`; `:186` "If A_p=W_p and A_(n−p)=W_(n−p) …" (hypothesis);
   `:214-217` "The open mathematical step is now exactly to construct source cycles for arbitrary
   rational Hodge classes … neither this compiler nor a completed Lean formalization of it proves
   their existence"; `:3-5` "It does not prove the rational Hodge conjecture".
3. Multiplicity declarations in that Lean file: **none**.  Grep of `GSTStrictCollisionRecursion.lean`
   for `length|mult|Hilbert|e(|Scheme|cycle|Cycle|V.X|AlgebraicCycle` returns nothing; `score` is an
   arbitrary function `Carrier → Atom → M`.  The multiplicities live on paper: `:23`
   `s_W(L) = Σ_[c∈L_x, pr_P(c)=η_P] [κ(c):κ(P)]`; `:30-31` "Do not identify s_W with the ordinary
   length-weighted cycle action on a nonflat scheme"; `:82-84` `w(c)` = "length of the portion of
   the geometric fiber D_x mapping to c", split into levels `{w≥j}`.
4. The rank-one shape, `GSTQuadricRulingLetterSupply.lean:139-140`:
```lean
noncomputable def quadricFoldOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X :=
  LinearMap.smulRight f β
```
5. The repo's genuine (original-`V.X`) strict-letter machinery, which the paper feeds:
   `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-76` — `structure FiniteClosedCorrespondence
   (V) where carrier : Scheme; intoProduct : carrier ⟶ selfProduct V; closedImmersion …;
   leftFiber_finite : ∀ x : V.X, ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite`
   (set-theoretic finiteness on scheme points); `:134-138` `transition K p x :=
   (K.leftFiberFinset x.1).sum (K.targetAtomPresentation p)`; `:150-158`
   `targetAtomPresentation p z = Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight K.right z)`;
   `GSTClassicalHodgeProjectivePointTransport.lean:54-55`
   `pointResidueWeight (f : X ⟶ Y) (x : X) : ℚ := (Scheme.Hom.residueDegree f x : ℚ)`;
   `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:113-116`
   `nativeOperator (K) (p) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p`;
   `:231-236` `RealizesAmbientOnPoints K T : ∀ x : CodimensionPoint V.X p,
   H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`.
6. `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-75` — `structure
   RealizedFiniteClosedCorrespondence (V) (H) (p) where geometry : FiniteClosedCorrespondence V;
   cohomologyOperator : … →ₗ[ℚ] …; realizes_on_points : geometry.RealizesAmbientOnPoints cohomologyOperator`.
7. DOT pointer `2027-01-01-0953-ist.md:9` "Existing universal-strict-converse §§3–4 finite-left
   compiler realizes rank one with actual source and actual complementary probe; no need redo";
   `:13` "use standard existing actual auxiliary-P finite-left compiler with θ=H^p and full actual V
   to realize same rank-one strict word" and "Strict reduced-fiber licence of literal C not
   automatically paid (branch lengths/image collapse)"; `:15` "Source acquisition is decisive."

## Result

**1. Location.** `grep -il` over `*.lean`: `finiteLeft|finite_left|FiniteLeft` → only
`GSTLiveTailGates.lean:104,118,473-475` and `GSTHodgeOneSidedOrbitBridge.lean:91`
(`no_infinite_left_family`, a chain-finiteness lemma — *not* the compiler); `StrictConverse` →
four docstring mentions, no declaration; `complementaryProbe` → no Lean file;
`auxiliaryP` → one case-insensitive hit (`GSTUniversalCMArithmeticObstruction.lean`, not
inspected).  The compiler's note cites exactly one Lean module, chosen for that reason:
`GSTStrictCollisionRecursion.lean` (docstring: "strict collision recycling … geometric
realization are proved separately in the research note").

**2. Status decision (BRIEF §3 F1/F2).**
* (i) *Actual source — hypothesis.* In Lean, `compile` takes `score`, `rank`, `zeroScore`, `step`
  as hypotheses; nothing is produced except an abstract `K : Carrier` with matching scores.  On
  paper the rank-one letter `R_(E,Z)(α) = (∫ α c_m(E)) cl(Z)` has source `cl(Z)` and probe
  `α ↦ ∫ α c_m(E)` as **inputs**; the cyclic word of §4 is built under the hypothesis
  `A_p = W_p ∧ A_(n−p) = W_(n−p)` (the rational Hodge conjecture in weights p and n−p).  In the
  repo structure, `cohomologyOperator` and `realizes_on_points` are supplied **fields**.
* (ii) *Original `V.X` or abstract?* The Lean compiler file never mentions `V.X`, `Scheme`,
  cycles or `codimensionCycles` — it works over an abstract `AddCommMonoid M`.  It produces
  **no** element of `codimensionCycles V.X p`.  The paper construction (§§1–3) is on the
  original `X` (auxiliary `P` only as a right factor, "deliberately uses an AUXILIARY P, not
  motion in Z or X", `:119`) — not a model, not a chart — but is unformalised.  The consuming
  Lean (`nativeOperator`) does act on `codimensionCycles V.X p` for the original `V.X`, but only
  once a `FiniteClosedCorrespondence V` is **given**.
* (iii) *Multiplicities.* Carried to the native cycle are only **residue degrees**: `transition`
  sums `pointResidueWeight K.right z = residueDegree` over the set-theoretic left fiber —
  exactly the paper's `s_W(L)`.  These reach `codimensionCycles V.X p` via `nativePointImage` /
  `nativeOperator`.  The nonreduced lengths `w(c)` (Hilbert/Samuel-type multiplicities of the
  determinantal `D`) are **not** in Lean; on paper they are converted into residue-degree scores
  of a *reduced* recycled carrier (§§1–2), which is why DOT says the literal cycle `C` has no
  automatic "reduced-fibre licence".  So "all point multiplicities" are carried to the native
  cycle only on paper, and only after reduction.
* **Label: REDUCED (to an actual source) + HODGE-STRENGTH.** Implication: for a probe θ and a
  Hodge class α with θ α ≠ 0, the rank-one word `θ ⊗ v` is realised only if some genuine
  `Z ∈ codimensionCycles V.X p` has `θ (H.cycleClass p Z) ≠ 0` (take `v = cycleClass Z`).  By F1
  this, for arbitrary `V` and every detector, **is** `ChartHodgeStatement V H p`.  Hence a
  compiler that also *produced* the source would prove the chart Hodge statement on arbitrary
  `X`; the existing one does not.  Not `PROVED`; not `OPEN` as a reduction — the debt is
  precisely named.
* Not redone, confirmed: `GLMSingleWord.smulRight_span_le` (CI green, run 52994871661) already
  obstructs rank-one cyclicity beyond rank 2; the paper's §4 handles this by taking **sums** of
  rank-one letters (matrix units), which is legitimate since the strict word is a rational span.

**3. Lean (abstract content).** With `W = LinearMap.smulRight θ v`:
(a) `rank_one_realizes : W u = θ u • v` (`LinearMap.smulRight_apply`); `rank_one_detects :
v ≠ 0 → θ u ≠ 0 → W u ≠ 0`.
(b) `rank_one_needs_nonzero_source : v = 0 → W = 0`; `rank_one_needs_nonzero_probe : θ = 0 → W = 0`.
(c) `rank_one_smul_source : W (c • v) = (c * θ v) • v`; `rank_one_sq_apply : W (W z) = (θ z * θ v) • v`;
`rank_one_pow_apply : W ^ (n+1) z = (θ z * θ v ^ n) • v`; `rank_one_orbit_le : W ^ n z ∈ span ℚ {z, v}`
(no hypothesis on `θ v`; it only matters for exactness); `rank_one_span_le` : Krylov span ≤ `span ℚ {z, v}`.
(d) `realization_debt : v ≠ 0 → θ v ≠ 0 → W v ≠ 0 ∧ θ (W v) ≠ 0` — both inputs are hypotheses.

## Lean file
`GLMProposed/GLMS37W21.lean` (127 lines, `import Mathlib`, no repo imports, no forbidden tokens).
Theorems: `rank_one_realizes`, `rank_one_realizes'`, `rank_one_detects`,
`rank_one_needs_nonzero_source`, `rank_one_needs_nonzero_probe`, `rank_one_smul_source`,
`rank_one_sq_apply`, `rank_one_pow_apply`, `rank_one_orbit_le`, `rank_one_span_le`,
`realization_debt`; `#print axioms` for each (expected `[propext, Classical.choice, Quot.sound]`,
unverified).  Every Mathlib name occurs in a repo `.lean` file: `LinearMap.smulRight_apply`,
`Module.End.mul_apply/one_apply`, `pow_succ'`, `pow_succ`, `pow_one`, `pow_zero`, `Nat.zero_add`,
`mul_one`, `mul_assoc`, `smul_smul`, `smul_zero`, `zero_smul`, `LinearMap.zero_apply`,
`LinearMap.map_smul`, `smul_ne_zero` (two-hypothesis form, as in
`GSTClassicalHodgeProjectiveApexSpokeCircularity.lean:106`), `Submodule.span_le`,
`Submodule.subset_span`, `Submodule.smul_mem`, `Set.range_subset_iff`.  Label: **ABSTRACT-LEAN-UNCHECKED**.
Risk note: `smul_ne_zero` needs the `NoZeroSMulDivisors ℚ F` instance for an abstract
`[AddCommGroup F] [Module ℚ F]` (it resolves in the owner file above for a concrete ℚ-module).

## Places that supply the wanted cycle under another name
* `GSTStrictCollisionRecursion.lean:18-24` — an abstract carrier `K` with prescribed scores; not a cycle.
* `universal-strict-converse.md:99-117,168` — on paper, given an integral `Z ⊂ X` of dimension
  `n−p` and a globally generated `E`, the letter `R_(E,Z)` with source `cl(Z)`.  Supplies a
  rank-one word **from** a subvariety `Z`; it does not say which Hodge classes are combinations
  of such `cl(Z)` (that is `A_p = W_p`, `:186`).
* `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:113-116` — `nativeOperator` on
  `codimensionCycles V.X p`, from a **given** correspondence.
* DOT `0953-ist.md:11,15` — `V = π_* M^p` is an "actual weighted p-cycle" but only "if Q(IJ) ≠ 0";
  "Without this, genuine algebraic pairing radical may exist; no claim complementary probe for
  arbitrary u … Source acquisition is decisive."
* No module supplies a source from free data (BRIEF F5 stands).

## Slice audit (S09, 3890 lines)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTGraphV2SixAdicSynchronizedShadows | 279 | ℤ-arithmetic: six-adic resolution = simultaneous dyadic ∧ triadic resolution (`six_iso_iff_synchronized_shadows` :44) | No — no target identifier; imported only by the next module | none; pure arithmetic |
| GSTInfiniteFourPowerNavigation | 263 | isolates the climb primitive `four_power_happy_climb : Prop` (:141) and derives navigation from it (:222, :258) | No | open input is a named `Prop`; header cites "worldtrace simulation … N = 1500" as evidence, not proof |
| GSTFourPowerDirectExistenceFromHappy | 193 | `climb_closes_direct_creation_navigation` (:164): one climb hypothesis closes three interfaces | No | every conclusion is conditional on `hClimb` |
| GSTGraphV2OmegaWaveLaw | 3155 | Ω-wave law on `Nat × Nat` words (`omegaWaveStep` :88), LTE digit towers (:2827–:3094) | No — content-wise none; in the import cone of `HCProof.lean`, `waves/GSTNCohomology.lean` only | nine named `Prop` shadow-wave hypotheses (:625, :2193, :2209, :2237, :2272, :2314, :2325, :2924, :3065); `gst_four_power_creation_certificate_of_omega_cut` (:3145) is conditional |

Slice verdict: S09 is the ternary/four-power exponent-navigation route.  None of its four modules
mentions `codimensionCycles`, `NativeGSTSingleFoldOrbitLaw`, `GSTHypothesis`, `rationalHodgeSubspace`
or `cycleClass`; it cannot feed the GST target and is audited as orthogonal.

## Repair notes
None assigned.

## What remains
The surviving statement, with every quantifier:
`∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ),
   ∀ θ : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ,
   ∃ Z : codimensionCycles V.X p, θ (H.cycleClass p Z) ≠ 0` — for the canonical data (F1: this
for arbitrary `V` and all `θ` with `θ α ≠ 0` is `ChartHodgeStatement V H p`).
Also unformalised: the paper's §§1–3 construction (collision recycling, finite-flat
determinantal carrier, `R_(E,Z)`) as a Lean `FiniteClosedCorrespondence V` with
`RealizesAmbientOnPoints`; and the transfer of nonreduced fibre lengths `w(c)` to residue-degree
scores, which exists only on paper.
