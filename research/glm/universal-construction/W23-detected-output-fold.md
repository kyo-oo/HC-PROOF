# W23 (C.23) — Detected native output → licensed fold escaping the prior span (GLM worker 23, 2027-01-01)

Pins: HEAD `58c25b32`; Astra pin `d1aaaedf` byte-identical to HEAD for `GSTSWordFusion.lean` (WF), `GSTSOriginalWord.lean` (OW),
`…RealizedClosedCorrespondenceAlgebra.lean` (RCCA); owner lines read in the working tree (no checkout). DOT `c928fd72` 0953 §1 (lines 13, 15).
Read, not repeated: W16-W19 (W21, W22 absent). Check, not a proof: `python3 -I /tmp/w23_check/check_w23.py`, CHECKS 1-8, 0 failures.
No lake/lean; every Lean line is GLM-PROPOSED (unchecked). Labels: OWNER (file:line) / GLM-PROPOSED / GLM-INFERENCE / REPO-PAPER / OPEN.
Notation: `X = V.X`, `n = dim_ℂ X`, `E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace
(H.hodgeBigrading p) = ClassicalHodgeFiber V H p` (FiberedCosmology.lean:44-48), `cl := H.cycleClass p`, `A := range cl`,
`⊗ := LinearMap.smulRight`, `[W_x] := cl (codimensionPointCycle V.X p x)`.

## 0. Verdict

1. **The connection (a) is OWNER-paid up to one existence statement.** With `NativeTrap α q b` the second disjunct of
   `word_or_native_trap` (WF:484-488) and `EscapeLetter u c := ∃ g, g u ≠ 0 ∧ licensed H p (g ⊗ cl c)`: if `q (cl c) ≠ 0` and
   `EscapeLetter (cl b) c` then the trap is FALSE (`trap_false_of_escape`, §7): `q ((g ⊗ cl c) (cl b)) = g (cl b) · q (cl c) ≠ 0`
   contradicts WF:487-488. Hence `certificate_of_detected_output` (§7). The certificate is Astra's (`recover_on_X`, WF:221-249): the
   escape letter is exactly the `hit` that `append_fold` (WF:347-350) needs; it is not itself a certificate
   (`GLMSingleWord.finrank_le_two_of_cyclic_smulRight`, GLMSingleWord.lean:386-392: one rank-one word spans at most 2 dimensions).
2. **Which functionals are free (b).** Owner-native, for every `(V,H,p)`, WITHOUT supplied geometry: only letters that kill every
   native class — the zero letter, joins, the identity letter (`diagonalRealized`), and every `D` with `range cl ≤ ker D` that is
   U-stable (`point_adjust` with the empty word; the owner states this freedom in `GSTClassicalHodgeCorrespondenceSemanticFirewall.lean`).
   NO rank-one letter `g ⊗ y` with `g|_A ≠ 0` is constructed in owner Lean for arbitrary `V`; everything else consumes SUPPLIED
   interfaces (`GeometricCycleClassSpine`, `RationalBettiIntersectionPrimitives`, `StrictlyMaterializedBranch`) or one world.
3. **The "universal-strict-converse finite-left compiler" has NO Lean name** (0 hits for `strictConverse|finiteLeft|universalStrict`
   in owner `.lean`). It is `research/proof-assembly/universal-strict-converse.md` (USC) §§1-3 + `classical-finite-determinantal-fold.md`
   :93-107 (markdown); the only Lean is the termination skeleton `GSTStrictCollisionRecursion.compile` (GSTStrictCollisionRecursion.lean:18-42)
   over abstract `Carrier Atom M` whose geometric step is a HYPOTHESIS (`step`, :20-22). The functional it licenses is `g = ⟨·, θ⟩`,
   `θ ∈ A_{n−p}` an algebraic class of codimension `n − p`, with ANY actual output `Z` (§2, H1-H6).
4. **Gap (c).** For primitive native `u`, `n ≥ 2p`, `θ = u ∪ ω^{n−2p}`: (i) θ algebraic — GLM-INFERENCE (W18 Prop C) on the SUPPLIED
   G0-D law; `∫ u θ ≠ 0` — ASSUMED classical (Hodge–Riemann; no owner cup on `X`, no `ω`, no `∫`). (ii) the carrier is CONSTRUCTED for
   arbitrary `X` on paper and SUPPLIED in Lean. (iii) the reduced-fibre licence is REPO-PAPER (USC §1-2; W18 FI1). So the escape letter
   exists CONDITIONAL on USC; nothing owner-paid blocks it and nothing owner-paid provides it.
5. **A different detected output serves (d).** The output of a licensed letter that sees one native class is itself native
   (`output_mem_range_of_sees`, from OWNER `realizedWord_range_stable`), must be Hodge (`licensed`, OW:21-22) and q-seen; so ANY live
   native `c` with `q (cl c) ≠ 0` is an output, and the compiler serves every one of them with the same `g`. DOT's "for EVERY actual v"
   (0953:15) must read "every LIVE actual v" unless the spine's `algebraic_is_hodge` (GeometricCycleClassSpine.lean:64-66) is supplied.
6. **The item's two-way dichotomy is FALSE as stated; the exact form is a trichotomy (§4):** a cyclic certificate; or a trap whose
   detector kills every live native class (then `α` is a missing class); or a trap with a detected live output `c` such that every licensed
   functional with output `cl c` kills the pivot. "Every licensed functional kills the pivot" follows only under output independence of
   licensable functionals (USC gives it; the owner's `licensed` alone does not — counter-model R, §5). In the third case the detected
   output is a January hit (`∃ Z, q (cl Z) ≠ 0`, GLMJanAcceptance.lean:67-71) while the seed has no cyclic certificate: different objects,
   jointly consistent (`january_hit_without_certificate`, §7).

## 1. (a) Target statement: the trap, the escape letter, the theorem

Trap (OWNER, WF:480-488): for `[FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]`, `a`, `ha : cl a ∈ U`, `hz : cl a ≠ 0`, either
`∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic` (KrylovFinale.lean:51-60, :123-125) or
`∃ α q b, q α.val ≠ 0 ∧ cl b ∈ U ∧ cl b ≠ 0 ∧ q (cl b) = 0 ∧ ∀ g y, licensed H p (g ⊗ y) → q (g ⊗ y (cl b)) = 0`, with
`licensed H p A := (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧ ∀ y ∈ U, A y ∈ U` (OW:19-22).
Escape (GLM-INFERENCE from OWNER lines; Astra's native branch WF:647-677 is the same computation with a FREE `g`): `q ((g ⊗ cl c) (cl b)) =
`q (g (cl b) • cl c) = g (cl b) * q (cl c)` (`LinearMap.smulRight_apply`, `map_smul`), nonzero iff both factors are. So the trap is contradicted
by `g (cl b) ≠ 0`, `q (cl c) ≠ 0`, `licensed H p (g ⊗ cl c)`: the first two are data, the third is THE item.

Where Astra's hypotheses go (WF:489-549, reused as the owner theorem, not copied):

| WF lines | step | used for the escape? |
|---|---|---|
| :490-491 | `z := cl a`; `grow_train z (licensed H p) hz (finrank ℚ U + 1)` | needs `hz`, the `[FiniteDimensional ℚ U]` instance (budget) |
| :492-493 | `recover_on_X H p a ha …` builds the certificate `C`, its word is `fuse v f w n` | needs `a`, `ha` (seed Hodge), `Train.letters` (`licensed`) |
| :494-495 | `C.IsKrylovCyclic` ⟹ first disjunct | the conclusion of `certificate_of_detected_output` |
| :497-507 | `P := span ℚ (range (C.hodgeOrbit ·.val))`; `sub : prior z v (n+1) ≤ P`; `pin : P ≤ U` | pivot `u ∈ P` (orbit span of `cl a`), Hodge |
| :508-525 | `cap`, `bound : n ≤ finrank ℚ U`, pivot `u ∈ prior z v (n+1)`, `u ≠ 0`, `stuck` | `[FiniteDimensional ℚ U]` at :516-518; the pivot |
| :526-530 | `native : P ≤ range cl` (via `C.nativeOrbit_cycleClass`); `b` with `cl b = u` | `u` NATIVE: the reason `g|_A ≠ 0` is needed |
| :531-545 | `missing : ∃ α, α.val ∉ P`; separator `q` (Annihilator.lean:36-42): `q|_P = 0`, `q α ≠ 0` | `blind` (consistency only); `see` gives `q (cl c) ≠ 0` when `cl c = α.val` |
| :546-549 | assembles `⟨α, q, b, see, hb, nz, blind, trap⟩` | **:549 `trap` is the ONLY conjunct the escape contradicts** |

Consequence (escaped vector leaves the prior span): `q|_P = 0` and `q ((g ⊗ cl c) u) ≠ 0` give `(g ⊗ cl c) u ∉ P` (`escaped_not_mem`, §7);
with `hu : u ∈ prior`, this is literally `hit : g ⊗ b u ∉ prior` of `append_fold` (WF:347-350), so `grow_train` (WF:436-438) extends the
train instead of stopping. Astra's `failure_split` (WF:626-678) chooses a FREE `g` with `g (cl b) = 1`, `g (cl c) = 0` and shows NO word
agrees with `transferPair g c` on all points (`point_gap`, :599-619); the escape hypothesis says that for SOME seeing `g'` a word does.

## 2. (b) Owner-native constructors of licensed letters and the functional each realizes

| # | owner name (file:line) | input | `g` realized | for arbitrary `V`? |
|---|---|---|---|---|
| 1 | `licensed_zero` OW:24 | none | `0` (any output) | yes |
| 2 | `licensed_join` OW:25-32 | two licensed ops | sums; rank one iff outputs parallel: `(g₁ + q g₂) ⊗ y` | yes |
| 3 | `fuse_licensed` WF:208-216 | licensed `f i ⊗ v i` | `Σ wᵢ fᵢ ⊗ vᵢ` (rank ≤ n) | yes |
| 4 | `diagonalRealized` DiagonalIdentityCorrespondence.lean:62-67 (`idRealized`, OneLetterFieldGeneration.lean:133) | none | `id`; rank one iff `dim E ≤ 1` | yes |
| 5 | phantom licence: `point_adjust` WF:572-595 with `W = []`, `R = #4` (the owner states the freedom: `every_ambient_operator_realized_on_zero_cycleClass` SemanticFirewall.lean:54-62, `realized_cohomology_operator_not_fixed_by_point_law` :78-93) | `D` with `D [W_x] = 0 ∀x` (i.e. `A ≤ ker D`), U-stable | ANY `g` with `g|_A = 0`, any `y ∈ U`; e.g. `g ⊗ α` for every `α ∈ U` | yes; kills every native pivot (`u ∈ A`) |
| 6 | `graphRealized` RCCA:162-173 | `G : GeometricCycleClassSpine V H` (SUPPLIED field), endomorphism `f` | `(G.pushforward_naturality p f).cohomologyPushforward = f_*`; rank one only if `im f_*` is a line | spine supplied |
| 7 | `realizedFiniteCorrespondenceOfStrictPrimitives` StrictPrimitiveFinale.lean:64-85; `strictBranch_has_realizedExpression` PiStrictOmniverseCompiler.lean:80-97 | `P : RationalBettiIntersectionPrimitives`, bi-finite `K`, kernel `kappa`, `pt`, `I` (all SUPPLIED: `StrictlyMaterializedBranch`, OmniverseStrictEventStability.lean:75-87; cup/Gysin are interfaces with NO instance, BettiCupGysinPrimitives.lean:39-99) | `kernelAction` of `K` (cup with the kernel + Gysin) | supplied |
| 8 | `transferPair` WF:557-564 | `g`, `c` | an operator PAIR only — no geometry, so no letter | — |
| 9 | `GSTStrictCollisionRecursion.compile` GSTStrictCollisionRecursion.lean:18-42 | abstract `rank`, `zeroScore`, `step` (:19-22, hypotheses) | none in owner types: a `Carrier` with additive score | skeleton of USC only |
| 10 | `MatrixUnitReachableByClosedCorrespondences` RCCA:286-291 | HYPOTHESIS `∃ W` acting as `E_ij` | matrix units (rank one) | hypothesis |
| 11 | world letters: TwelvePointFoldWord.lean:873-879, WeightZeroVandermondeDischarge.lean:84 (p = 0), QuadricRulingLetterSupply.lean:137-215, BlockPairLetter.lean:426, FinitePointShiftWord.lean:838 | one fixed world | that world's matrix units | no |

Characterization (GLM-INFERENCE from OWNER `point_adjust` + `smoothProjective_cycleClass_range_eq_atomic_span`, AtomicSpan.lean:129-134):
`licensed H p (g ⊗ y)` ⟺ `[∃ W, ∀ x, cl ((realizedWordPair W).cycleOperator (pt x)) = g [W_x] • y] ∧ (g|_U = 0 ∨ y ∈ U)`. The first bracket is
`point_adjust` and, with `g|_A ≠ 0`, forces `y ∈ A` (`output_mem_range_of_sees`, §7); the second is `(g ⊗ y) y' = g y' • y`. So a seeing letter
has a NATIVE, HODGE output `y ∈ A ∩ U`, and its word must realize the score `x ↦ g [W_x]` on EVERY codim-p point.

**The compiler's exact hypothesis (H1-H6)** for `g = ⟨·, θ⟩` with output `Z` (USC:157-181; determinantal-fold.md:93-107; REPO-PAPER):
H1 `θ ∈ ℚ-span {c_m(E) | E globally generated on X, rank E ≥ m}`, `m = n − p` (claimed `= A_{n−p}`); H2 `Z ⊂ X` integral of dimension `m`
with a finite surjection `Z → P^m` (any projective `Z`); H3 `X` smooth projective (miracle flatness, Eagon–Northcott); H4 `H.cycleClass` is the
canonical Betti map (USC:169-171); H5 USC §1 collision recycling and §2 weight levels `{w ≥ j}` closed (strict-homogeneous-multiplicity-realization.md
§1); H6 `cl Z ∈ U` (owner `licensed`, OW:21-22; automatic under `GeometricCycleClassSpine.algebraic_is_hodge`, GeometricCycleClassSpine.lean:64-66).
Under H1-H5 the FINAL carrier `K = L ×_{P^m} Z` is one `RealizedFiniteClosedCorrespondence` with `cohomologyOperator = ⟨·, θ⟩ ⊗ cl Z` (USC:166-172)
and H6 makes it `licensed`. The carrier family depends on `θ` only; `Z` enters through `K = L ×_P Z` alone: the output independence behind "for EVERY actual v".

## 3. (c) Gap analysis for `θ = u ∪ ω^{n−2p}`, primitive native `u`, `n ≥ 2p`

| compiler hypothesis | status | who pays |
|---|---|---|
| (i) `θ` actual, codim `n − p` | `u = cl b` OWNER (WF:530); `θ = cl (b · H^{n−2p})` needs `n ≥ 2p` and `cl (b·H^j) = cl b ∪ ω^j` — the SUPPLIED field `ArbitraryLefschetzData.lefschetz` (GSTG0DArbitraryWorld.lean:203-217; W19 §2: satisfied by `cup := 0` on the zero datum, so it has no nonvanishing content) | SUPPLIED (G0-D) + GLM-INFERENCE (W18 Prop C) |
| (i') `∫_X u ∪ θ ≠ 0` | Hodge–Riemann on primitive `(p,p)`: sign `(−1)^p`. No owner cup product on `X`, no `ω = c₁(O(1))`, no `∫` on `E`, no `Prm_p` (W17 §3.2 ABSENT). The owner's cup is `RationalProductCupTheory` on `X × X` only (BettiCupGysinPrimitives.lean:39-48), an interface | ASSUMED classical (authenticates only) |
| (i'') `θ ∈ span c_m(E)` | REPO-PAPER determinantal-fold.md:93-107 (GRR + interpolation in twists and summands) | REPO-PAPER |
| (ii) finite-left carrier for arbitrary `V` | CONSTRUCTED on paper for every smooth projective `X` (USC §1-3: auxiliary `P^m`, rank-drop locus `D` of `r−m+1` sections of `pr_X^* E ⊗ pr_P^* O(k)`, reduced carrier `L`, `K = L ×_P Z`). In Lean: NOTHING; `compile` takes the geometric `step` as a hypothesis | SUPPLIED (Lean) |
| (iii) strict / reduced-fibre licence | owner score is set-theoretic: one count per fibre point with the RIGHT residue degree (FCC:31-34, :113-130); USC §1-2 make a reduced carrier whose set-theoretic score equals the length-weighted count for ALL `W` at once; the raw carrier fails (W18 FI1) | REPO-PAPER |
| (iv) canonical data | the point identity `K.RealizesAmbientOnPoints (g ⊗ cl Z)` is about the specific `cycleClass` field; for an abstract record the compiler is a hypothesis at `(V,H)` (W18 `FiniteLeftCompiler`) | SUPPLIED per record |
| (v) output live | `cl c ∈ U` from `α.property` when `cl c = α.val` (WF:652); free under the spine | OWNER |

Verdict: for primitive native `u` with `n ≥ 2p` the letter `⟨·, θ⟩ ⊗ cl c` IS licensed for every live detected output `c` under H1-H6; no
OWNER hypothesis fails, none of H1-H5 is OWNER-paid (`escapeLetter_of_compiler`, §7). Non-primitive `u` (W18 CM2: `u = 2F₁` on `E × E`):
`θ` must be another class with `∫ u θ ≠ 0` (`u ∉ (A_{n−p})^⊥`, W18 Prop D) — `ChartHodgeStatement V H (n−p)` or an actual decomposition (W19
(R1)-(R4)). `n < 2p` (W18 CM3, W19 §4): lower complementary grade, indefinite pairing, `θ = Λ^{2p−n} u` fails; only the ChartHodge route. In both cases the OUTPUT side is unchanged (any live detected `c`); only `sees` is open.

## 4. (d) Abstract lemma, trichotomy, dichotomy, January hit versus certificate

Lemma D1 (`detector_sees_native_iff`, §7): `(∃ c, q (cl c) ≠ 0) ↔ ¬ (A ≤ ker q)` (`LinearMap.range_le_ker_iff`). The trap's `q` kills `P`
only (`blind`) and `P ≤ A` (WF:526-529), so it MAY see a native class outside `P` — the native branch of `failure_split` (WF:647-652), consistent (CHECK 6).
Lemma D2 (`output_mem_range_of_sees`): licensed `g ⊗ y` with `g v ≠ 0` for some `v ∈ A` ⟹ `y ∈ A`. So the output of an escape letter is native,
in `A ∩ U` by `licensed`'s second conjunct, and q-seen. A DIFFERENT detected output `c'` (not `α`) serves whenever `cl c' ∈ U`, `q (cl c') ≠ 0`
and some seeing `g` is licensed with output `cl c'` — the compiler gives the same
`g` for every such output (§2, H1-H6).
Trichotomy (`certificate_or_radical_or_missing`, §7; from `word_or_native_trap` alone): certificate from `a`; or `∃ α ∈ U, α ∉ A`
(the detector kills every live native class while `q α ≠ 0`); or a trap with a live detected output `c` such that every licensed functional
with output `cl c` kills the pivot. The item's dichotomy "sees the pivot ∨ every licensed functional kills the pivot" is refuted by model R (§5):
a seeing licensed functional may exist with only q-blind outputs. Under output independence (`OutputIndependentLicense`, implied by the
compiler) the third case becomes "no licensed rank-one letter sees the pivot" (`licensed_radical_of_seen_trap`), i.e. the pivot lies in
`⋂_{g licensable} ker g`. Identifying this with the geometric G-radical `(A_{n−p})^⊥ ∩ U_p` (item 20) needs USC (algebraic probes are licensed,
so `⋂ ker g ⊆ (A_{n−p})^⊥`) AND the UNCLAIMED converse (licensed functionals are algebraic probes or phantoms): OPEN; `licensed` at grade `p`
never mentions grade `n − p`. January hit versus certificate: `JanuaryHit q := ∃ Z, q (cl Z) ≠ 0` (GLMJanAcceptance.lean:67-71) and a cyclic
certificate are different objects; `january_hit_without_certificate` (§7) exhibits the hit inside the no-certificate branch. A live hit `c`
can be re-seeded (`word_or_native_trap H p c hc hz`) with the same alternatives.

## 5. Counter-models and failed identities (CHECKS 1-8)

* Model R (abstract record; `V = P¹ ⊔ P¹`, `p = 1`, `E = ℚ²`, `U = ⊤`, `cl Z := (deg₁ Z + deg₂ Z) e₁`, so `A = ℚ e₁`; letters are
  `T` with `T e₁ ∈ ℚ e₁`, `T e₂` free — the owner's off-range freedom): pivot `u = e₁`, `α = e₂`, `q = e₂*`. The trap HOLDS for every
  licensed rank-one letter (CHECK 1); `e₁* ⊗ e₁` is licensed and SEES `u` (CHECK 2) but every output paired with a seeing functional is
  q-blind (CHECK 3); no cyclic certificate exists (CHECK 4); `α` is a missing class (CHECK 5). Refutes the two-way dichotomy; the record
  is degenerate (`cycleClass` not honest), as any record model of this branch must be.
* Model H (`V = P¹ ⊔ P¹`, honest `cl`): the swap graph gives `g = e₁*`, `y = e₂` licensed; `g u = 1`, `q y = 1`: the trap fails (CHECK 6)
  and `id + e₁* ⊗ e₂` has a cyclic orbit from `e₁` (CHECK 7) — the escape letter is the extending fold.
* CHECK 8: one rank-one letter spans at most 2 dimensions — "the escape letter is the certificate" is false for `finrank U ≥ 3`.
* FI1: "a licensed seeing letter can have a non-native output" — false (`realizedWord_range_stable`). FI3: "`GSTStrictCollisionRecursion.compile`
  is the finite-left compiler" — it is the termination lemma; its `step` is the geometry.
* FI2: "the compiler licenses `⟨·,θ⟩ ⊗ v` for every ACTUAL v" (DOT 0953:15) — true for the point licence `RealizesAmbientOnPoints`, false
  for `licensed` unless `cl v ∈ U` (OW:21-22); corrected form: every LIVE actual `v`, or every `v` under `algebraic_is_hodge`.

## 6. Paid / assumed / open

* OWNER (paid): WF `word_or_native_trap` :480-551, `recover_on_X` :221-249, `append_fold` :347-406, `grow_train` :410-439, `transferPair` :557-564,
  `point_adjust` :572-595, `point_gap` :599-619, `failure_split` :626-680; OW `licensed`/`_zero`/`_join` :19-32; RCCA `RealizedFiniteClosedCorrespondence`
  :67-76, `operatorPair` :82-85, `graphRealized` :162-173, `realizedWordPair`/`_range_stable` :256-271; FCC :72-78, :113-148; FCCOperator :231-237;
  `diagonalRealized` DiagonalIdentityCorrespondence.lean:62-67; Naturality.lean:50-86; AtomicSpan.lean:129-134; Annihilator.lean:36-42.
* SUPPLIED / ASSUMED: the spine `GeometricCycleClassSpine` (`algebraic_is_hodge`, `pushforward_naturality`); cup/Gysin/incidence interfaces (no
  instance); G0-D `lefschetz`; the Hodge–Riemann sign; USC §1-3 and the Chern span (REPO-PAPER); canonical Betti data.
* OPEN: (O1) a Lean finite-left compiler (W18 O1) — the only gap between W18 Prop C and `EscapeLetter`; (O2) `sees` for non-primitive `u` and
  `n < 2p`; (O3) the converse "licensed ⟹ probe or phantom" needed to equate the licensed radical with the geometric G-radical.

## 7. Candidate Lean for the integrator (GLM-PROPOSED, unchecked; owner types + Mathlib; no file written)

```lean
import GSTSWordFusion
import GSTClassicalHodgeDiagonalIdentityCorrespondence
namespace W23
open GSTClassicalHodgeFiniteClosedCorrespondence GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale GSTClassicalHodgeFiberedCosmology
open GSTNativeCodimensionCyclePresentation GSTSConstructionField.QuantaFlux.Fusion GSTPermanentDivision.S
variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)
local notation "E" => RationalSingularCohomology H.analytification (2*p)
local notation "U" => rationalHodgeSubspace (H.hodgeBigrading p)
local notation "cl" => H.cycleClass p

/-- The second disjunct of `word_or_native_trap` (WF:484-488). -/
def NativeTrap (H : HodgeBigradedBettiData V) (p : ℕ) (α : ClassicalHodgeFiber V H p)
    (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p) : Prop :=
  q α.val ≠ 0 ∧ cl b ∈ U ∧ cl b ≠ 0 ∧ q (cl b) = 0 ∧
    ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → q (g.smulRight y (cl b)) = 0

/-- Detected native output (a January hit for `q`). -/
def Detected (H : HodgeBigradedBettiData V) (p : ℕ) (q : E →ₗ[ℚ] ℚ) (c : codimensionCycles V.X p) : Prop := q (cl c) ≠ 0

/-- Licensed fold with output `c` seeing the pivot `u` (the item's `EscapeLetter`; its `q` is unused, so it is dropped). -/
def EscapeLetter (H : HodgeBigradedBettiData V) (p : ℕ) (u : E) (c : codimensionCycles V.X p) : Prop :=
  ∃ g : E →ₗ[ℚ] ℚ, g u ≠ 0 ∧ licensed H p (g.smulRight (cl c))

/-- A. The escape contradicts the trap (WF:650 `vc` and WF:674-677 with a LICENSED `g`). -/
theorem trap_false_of_escape {α q b} (T : NativeTrap H p α q b) {c} (hc : Detected H p q c)
    (esc : EscapeLetter H p (cl b) c) : False := by
  obtain ⟨g, gu, lic⟩ := esc
  have h := T.2.2.2.2 g _ lic
  rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_eq_zero] at h
  exact h.elim gu hc

/-- A. MAIN. Every trap from the live seed `a` has a detected output carried by a licensed seeing letter ⟹ certificate from `a`. -/
theorem certificate_of_detected_output [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : cl a ∈ U) (hz : cl a ≠ 0)
    (escape : ∀ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
      NativeTrap H p α q b → ∃ c, Detected H p q c ∧ EscapeLetter H p (cl b) c) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic := by
  rcases word_or_native_trap H p a ha hz with cert | ⟨α, q, b, see, hb, nz, blind, trap⟩
  · exact cert
  obtain ⟨c, hc, esc⟩ := escape α q b ⟨see, hb, nz, blind, trap⟩
  exact (trap_false_of_escape H p ⟨see, hb, nz, blind, trap⟩ hc esc).elim

/-- The escaped vector leaves the orbit span `P` (`q` kills `P`, sees the escape): Astra's `hit` for `append_fold`. -/
theorem escaped_not_mem {P : Submodule ℚ E} {q : E →ₗ[ℚ] ℚ} {u y : E} (hu : u ∈ P) (hP : ∀ w ∈ P, q w = 0)
    {g : E →ₗ[ℚ] ℚ} (gu : g u ≠ 0) (qy : q y ≠ 0) : g.smulRight y u ∉ P := by
  intro hmem
  have h := hP _ hmem
  rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_eq_zero] at h; exact h.elim gu qy

/-- D1. The detector sees a native class iff it does not annihilate `range cl`. -/
theorem detector_sees_native_iff (q : E →ₗ[ℚ] ℚ) :
    (∃ c : codimensionCycles V.X p, q (cl c) ≠ 0) ↔ ¬ (LinearMap.range (cl) ≤ LinearMap.ker q) := by
  rw [LinearMap.range_le_ker_iff]
  constructor
  · rintro ⟨c, hc⟩ h
    rw [LinearMap.comp_apply, h, LinearMap.zero_apply] at hc
  · intro h
    by_contra hnone
    push_neg at hnone
    exact h (LinearMap.ext fun c => by simpa using hnone c)

/-- D2. A licensed letter seeing ONE native class has a native output (OWNER `realizedWord_range_stable`). -/
theorem output_mem_range_of_sees {g : E →ₗ[ℚ] ℚ} {y v : E} (hv : v ∈ LinearMap.range (cl)) (hgv : g v ≠ 0)
    (h : licensed H p (g.smulRight y)) : y ∈ LinearMap.range (cl) := by
  obtain ⟨W, hW, _⟩ := h
  have hy : (g.smulRight y) v ∈ LinearMap.range (cl) := by
    rw [← hW]; exact realizedWord_range_stable W v hv
  rw [LinearMap.smulRight_apply] at hy
  have hy' : (g v)⁻¹ • ((g v) • y) ∈ LinearMap.range (cl) := (LinearMap.range _).smul_mem _ _ hy
  rwa [smul_smul, inv_mul_cancel₀ hgv, one_smul] at hy'

/-- Phantom letters are always licensed: the trap's quantifier is non-vacuous and none of them sees a native pivot. -/
theorem licensed_phantom (D : Module.End ℚ E)
    (hD : ∀ x : CodimensionPoint V.X p, D (cl (codimensionPointCycle V.X p x)) = 0) (hU : ∀ y ∈ U, D y ∈ U) :
    licensed H p D :=
  ⟨point_adjust H p D ([] : RealizedCorrespondenceWord V H p) diagonalRealized (fun x => by
      show (0 : E) = D (cl (codimensionPointCycle V.X p x)); exact (hD x).symm), hU⟩

/-- TRICHOTOMY from the owner theorem alone: certificate; or a missing class; or a detected live output whose licensed
functionals with that output all kill the pivot (radical case). -/
theorem certificate_or_radical_or_missing [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : cl a ∈ U) (hz : cl a ≠ 0) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨
    (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (cl)) ∨
    ∃ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b c : codimensionCycles V.X p),
      NativeTrap H p α q b ∧ cl c ∈ U ∧ q (cl c) ≠ 0 ∧
      ∀ g : E →ₗ[ℚ] ℚ, licensed H p (g.smulRight (cl c)) → g (cl b) = 0 := by
  rcases word_or_native_trap H p a ha hz with cert | ⟨α, q, b, see, hb, nz, blind, trap⟩
  · exact Or.inl cert
  by_cases seen : ∃ c : codimensionCycles V.X p, cl c ∈ U ∧ q (cl c) ≠ 0
  · obtain ⟨c, hc, hq⟩ := seen
    refine Or.inr (Or.inr ⟨α, q, b, c, ⟨see, hb, nz, blind, trap⟩, hc, hq, fun g hg => ?_⟩)
    have h := trap g _ hg
    rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_eq_zero] at h
    exact h.resolve_right hq
  · push_neg at seen
    refine Or.inr (Or.inl ⟨α, fun hmem => ?_⟩)
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hmem
    have hcu : cl c ∈ U := by rw [hc]; exact α.property
    exact see (by rw [← hc]; exact seen c hcu)

/-- Output independence of licensable functionals (implied by the USC compiler; NOT by `licensed` alone). -/
def OutputIndependentLicense (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) : Prop :=
  ∀ (g : E →ₗ[ℚ] ℚ) (y y' : E), y ∈ LinearMap.range (cl) → y' ∈ LinearMap.range (cl) → y ∈ U → y' ∈ U →
    licensed H p (g.smulRight y) → licensed H p (g.smulRight y')

/-- Under output independence, a trap whose detector sees a live native class has NO licensed rank-one letter seeing its pivot. -/
theorem licensed_radical_of_seen_trap [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : cl a ∈ U) (hz : cl a ≠ 0)
    (fail : ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic)
    (hseen : ∀ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
      NativeTrap H p α q b → ∃ c, cl c ∈ U ∧ q (cl c) ≠ 0)
    (hout : OutputIndependentLicense V H p) :
    ∃ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p),
      NativeTrap H p α q b ∧ ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → g (cl b) = 0 := by
  rcases word_or_native_trap H p a ha hz with cert | ⟨α, q, b, see, hb, nz, blind, trap⟩
  · exact absurd cert fail
  obtain ⟨c, hc, hq⟩ := hseen α q b ⟨see, hb, nz, blind, trap⟩
  refine ⟨α, q, b, ⟨see, hb, nz, blind, trap⟩, fun g y hg => ?_⟩
  by_contra hgu
  have hin : g (cl b) • y ∈ U := by rw [← LinearMap.smulRight_apply]; exact hg.2 (cl b) hb
  have hyU : y ∈ U := by
    have hy : y = (g (cl b))⁻¹ • (g (cl b) • y) := by rw [smul_smul, inv_mul_cancel₀ hgu, one_smul]
    rw [hy]; exact Submodule.smul_mem _ _ hin
  have hyA : y ∈ LinearMap.range (cl) := output_mem_range_of_sees H p ⟨cl b, rfl⟩ hgu hg
  have h := trap g (cl c) (hout g y (cl c) hyA ⟨c, rfl⟩ hyU hc hg)
  rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_eq_zero] at h
  exact h.resolve_right hq hgu

/-- January hit and cyclic certificate are different objects; the hit lives inside the no-certificate branch. -/
def JanuaryHit (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) (q : E →ₗ[ℚ] ℚ) : Prop :=
  ∃ Z : codimensionCycles V.X p, q (cl Z) ≠ 0

theorem january_hit_without_certificate [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (a : codimensionCycles V.X p) (ha : cl a ∈ U) (hz : cl a ≠ 0)
    (fail : ¬ ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) :
    (∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (cl)) ∨
    ∃ (α : ClassicalHodgeFiber V H p) (q : E →ₗ[ℚ] ℚ) (b c : codimensionCycles V.X p),
      NativeTrap H p α q b ∧ JanuaryHit V H p q ∧ cl c ∈ U ∧
      ∀ g : E →ₗ[ℚ] ℚ, licensed H p (g.smulRight (cl c)) → g (cl b) = 0 := by
  rcases certificate_or_radical_or_missing H p a ha hz with cert | miss | rad
  · exact absurd cert fail
  · exact Or.inl miss
  · obtain ⟨α, q, b, c, T, hc, hq, hrad⟩ := rad
    exact Or.inr ⟨α, q, b, c, T, ⟨c, hq⟩, hc, hrad⟩

/-- (c) "rank one θ ⊗ v for EVERY live actual v" in W18's names: the compiler's probe gives the escape letter with ANY live output. -/
theorem escapeLetter_of_compiler (P : ComplementaryProbe V H p) {g : E →ₗ[ℚ] ℚ} (hg : P.probe g)
    (b c : codimensionCycles V.X p) (hc : cl c ∈ U) (gu : g (cl b) ≠ 0) : EscapeLetter H p (cl b) c :=
  ⟨g, gu, P.license g hg c hc⟩
end W23
```
Integrator notes: `ComplementaryProbe` is W18 §7 (unchecked); `licensed_phantom` uses `(realizedWordPair []).cohomologyOperator = 0` by `rfl` (as `licensed_zero`, OW:24).
