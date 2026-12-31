# W2-B (builder): forced-two cut algebra + conic exchange — do they produce a native seed and a target-independent word?

Repo: `repos/HC-PROOF`, branch `glm53/universal-gst-word`, base `ed3f1f9f`. All `file:line` are at head `4c2e4714` (the branch advanced from `7b1d690a` during this task; only `GLMSingleWord.lean` changed, and its citations below were re-verified). Read-only; nothing under `repos/` was touched. No `lake`/`lean` was run.

## 0. Verdict

**No.** Neither `GSTNativeForcedTwoCutAlgebra.lean` nor `GSTNativeConicExchange.lean`, nor any of the four supporting forced-two modules, defines or produces an object of the repository's cycle / seed / letter / word / orbit types.

* Imports: the cut algebra imports only `Mathlib.*` (`GSTNativeForcedTwoCutAlgebra.lean:1-5`). The conic exchange imports `GSTNativeSymmetricConic` and `GSTNativeContactExchangePotential` (`GSTNativeConicExchange.lean:1-2`), both Mathlib-only. No spine module is reached.
* Reachability: the only importer of either file is the aggregate `GSTQuantaFluxNativeResearch.lean:383,388`, itself imported by nobody. `research/proof-assembly/module-inventory.md:1040,1105` classifies both as `research/archive` ("The lane classification is import reachability, not a theorem-validity claim", `:4`). The lake target is `GSTQuantaFluxNativeResearchLib`, glossed "Additive native research compile target. Not a declaration of geometric closure." (`lakefile.toml:2244-2246`).
* Content: the cut algebra is a CRT splitting of a quotient ring (`quadCRT`, `:229-232`). The conic exchange is a finite identity on an 8-element type (`conic_divergence`, `:26-32`). Neither mentions `codimensionCycles`, `cycleClass`, `RealizedCorrespondenceWord`, `FiniteClosedCorrespondence`, or any seed.
* The word-independence question is therefore moot for these two files: there is no word to be independent. The only "letter" module in scope, `GSTQuadricRulingLetterSupply.lean`, does not import or use forced-two, lives on `quadricWorld m` with the self-assembled `quadricDatum`, and is gated by `QuadricRulingLetterRealized`, which has no constructor (§2.3).

Owner text that fixes this reading (12:53 IST run note, §3 title and §8):
> "When the forced-two mask can become an actual fixed class fold" … "This sharply separates new birth from fixed fold admission."
> "The nonlinear forced-two support selection is new: actual integral carrier operations need not preserve the old PACKET linear span. It is a credible finite route only when a hidden genuine support atom has actual residual class read. It cannot manufacture new support or fake the geometric receipt"
(`research/proof-assembly/gst-auto-runs/2026-12-30-1253-ist.md:19,55`).

## 1. Exact statements and the objects they use

### 1.1 `GSTNativeForcedTwoCutAlgebra.lean` (namespace `GSTNativeForcedTwoCutAlgebra`)

Context `variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] {n : ℕ}` (`:9-10`), then `{R : Type*} [CommRing R] {n : ℕ}` (`:45`, `:148`).

| line | declaration | statement |
|---|---|---|
| 11 | `residuals (a : Fin n → K) (r : Fin n → R) : Fin n → R := fun i => ∑ j, algebraMap K R (a j ^ (i:ℕ)) * r j` | def |
| 14 | `residual_ideal_eq (a) (ha : Function.Injective a) (r) : Ideal.span (Set.range (residuals a r)) = Ideal.span (Set.range r)` | Vandermonde invertibility |
| 46 | `signFactor (x a u : R) (b : Bool) : R := if b then (x+a)*u else 1-(x+a)*u` | def |
| 49/59/66 | `signFactor_idempotent`, `signFactor_orthogonal`, `signFactor_eigen` under `(h : x*x=a*a) (hu : (2*a)*u=1)` | `e_b²=e_b`, `e_b e_c=0 (b≠c)`, `x*e_b = (if b then a else -a) * e_b` |
| 77 | `signPacket (x a u : Fin n → R) (s : Fin n → Bool) : R := ∏ i, signFactor (x i) (a i) (u i) (s i)` | def |
| 80/87/100/106/119 | `packet_idempotent`, `packet_orthogonal`, `packet_sum : (∑ s, signPacket x a u s) = 1`, `packet_eigen`, `packet_eval` | idempotent orthogonal decomposition of unity |
| 150 | `quadIdeal (x a : Fin n → R) : Ideal R := Ideal.span (Set.range fun i => x i*x i - a i*a i)` | def |
| 153 | `signIdeal (x a : Fin n → R) (s : Fin n → Bool) : Ideal R := Ideal.span (Set.range fun i => x i - (if s i then a i else -a i))` | def |
| 156 | `split_quadIdeal (x a u : Fin n → R) (hu : ∀ i, (2*a i)*u i = 1) : quadIdeal x a = ⨅ s : Fin n → Bool, signIdeal x a s` | theorem |
| 211 | `signIdeals_coprime (x a u) (hu) : Pairwise (fun s t : Fin n → Bool => IsCoprime (signIdeal x a s) (signIdeal x a t))` | theorem |
| 229 | `quadCRT (x a u : Fin n → R) (hu : ∀ i, (2*a i)*u i = 1) : (R⧸quadIdeal x a) ≃+* ∀ s : Fin n → Bool, R⧸signIdeal x a s` | noncomputable def |

Top-level result: `quadCRT`. It is a ring isomorphism; its only inputs are three tuples in a commutative ring with `2a_i` invertible.

### 1.2 `GSTNativeConicExchange.lean` and its two imports

`GSTNativeSymmetricConic.lean` (Mathlib only): `Pattern := Bool × Bool × Bool` (`:67`); `parity` (`:69`); `distance` (`:72`); `contact a b := if distance a b = 0 then -2 else if distance a b = 1 then 2 else 0` (`:76`); `conic_signed_row (a : Pattern) : ∑ b, contact a b * parity b = -8 * parity a` (`:85`); `conic_signed_norm : ∑ a, ∑ b, parity a * contact a b * parity b = -64` (`:90`). The header states the calibration's status: "their geometric contact bank is calibrated by transverse points and true cut identity, not assumed to be an ambient algebraic-cycle pairing here" (`:64-66`). `paired_conic_membership` (`:21`) verifies polynomial membership in an ideal only.

`GSTNativeContactExchangePotential.lean` (Mathlib only): `divg (b : B) : ℚ := (∑ e, if dst e = b then w e else 0) - ∑ e, if src e = b then w e else 0` (`:13`); `monotone_exchange_hit (P : B → ℚ) (hw : ∀ e, 0 ≤ w e) (hP : ∀ e, P (src e) ≤ P (dst e)) (e₀ : E) (hw₀ : 0 < w e₀) (hP₀ : P (src e₀) < P (dst e₀)) (D : ℚ) (m q : B → ℚ) (hread : ∀ b, divg src dst w b = D*m b*q b) : ∃ b, q b ≠ 0` (`:33-47`).

`GSTNativeConicExchange.lean`:

| line | declaration | statement |
|---|---|---|
| 7-9 | `abbrev Edge := Pattern×Pattern`; `weight (e : Edge) : ℚ := if parity e.1 = 1 ∧ distance e.1 e.2 = 1 then 2 else 0` | def |
| 13 | `weight_nonnegative (e : Edge) : 0 ≤ weight e` | theorem |
| 17 | `positive_orient (e : Edge) (h : 0 < weight e) : parity e.1 = 1 ∧ parity e.2 = -1` | theorem |
| 21 | `edge_exists : ∃ e : Edge, 0 < weight e` | theorem |
| 26 | `conic_divergence (a : Pattern) : divg (Prod.fst : Edge → Pattern) Prod.snd weight a = (3/4 : ℚ) * (∑ b : Pattern, contact a b * parity b)` | theorem |
| 34 | `reaches (a b : Pattern) := Relation.ReflTransGen (fun a b => 0 < weight (a,b)) a b` | def |
| 37 | `no_return_from_odd (a b : Pattern) (ha : parity a = -1) (h : reaches a b) : b = a` | theorem |
| 45 | `positive_no_return (e : Edge) (h : 0 < weight e) : ¬ reaches e.2 e.1` | theorem |

Independent arithmetic check (`python3 -I /tmp/w2b/conic_check.py`): 8 patterns, 12 positive edges, `divg = -6 * parity` at every pattern, no positive edge leaves an odd-parity vertex. The Lean identities are correct as finite combinatorics.

Observation on `monotone_exchange_hit`: the read `q` is a free slot. With `q ≡ 1` the hypothesis `hread` is just `divg = D * m`, and the conclusion `∃ b, q b ≠ 0` is trivially true (GLM-PROPOSED `monotone_exchange_hit_vacuous_at_constant_read`, §4). In `conic_divergence` the right-hand factor `∑ b, contact a b * parity b = -8 * parity a` never vanishes. So the Lean identity yields no separation. The geometric identification of `q` with a pairing `A·C_η` is paper-level only: "once actual cohomological pairing and admissibility of the sign-oriented edges as the owner's D-fold ledger are independently paid" (`2026-12-31-1123-ist.md:73`).

### 1.3 Supporting forced-two modules (all abstract ℚ-modules; no spine types)

* `GSTNativeForcedTwoTensor.lean`: `pulseKernel (a b : Bool) : R := if a && b then 2 else 1` (`:15`); `inverseKernel` (`:16`); `tensorRead (K) (c : (Fin n → Bool) → R) (s) : R := ∑ t, (∏ i, K (s i) (t i)) * c t` (`:18`); `forced_two_tensor_inverse (n) (c) (b) : tensorRead inverseKernel (tensorRead pulseKernel c) b = c b` (`:57`); `forced_two_detects` (`:86`).
* `GSTNativeForcedTwoPulseReturn.lean`: `lifted_packet_invertible (U : Matrix I I ℤ) (hU : ∀ i j, (U i j : ZMod 3) = if i = j then 1 else 0) : IsUnit (U.map (Int.castRingHom ℚ))` (`:21`); `actual_span_of_mod3 (L : A →ₗ[ℚ] (I → ℚ)) (z : T → A) (c : T → I → ℤ) (hread) (hspan) : ∀ y : I → ℚ, ∃ w : T → ℚ, L (∑ t, w t • z t) = y` (`:42`); `forced_two_recover_actual_read (L) (P : (Fin n → Bool) → A) (c : (Fin n → Bool) → I → ℤ) (hP : ∀ s i, L (P s) i = (tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s : ℤ)) (b) : ∃ Z : A, ∀ i, L Z i = (c b i : ℚ)` (`:81-87`); `forced_two_actual_span_of_mod3 (…) (hP) (hspan : Submodule.span (ZMod 3) (Set.range (fun t i => (c t i : ZMod 3))) = ⊤) : Function.Surjective L` (`:101-107`). `import GSTNativeScreenedPencilEncoder` (`:3`) is unused.
* `GSTNativeForcedTwoWorldtrace.lean`: `BitAddress n := Fin n → Bool` (`:29`); `inverseWeight` (`:31`); `native_branch_of_whole_reads (cl : A →ₗ[ℚ] M) (b : Module.Basis ι ℚ M) (c : BitAddress n → ι → ℤ) (P : BitAddress n → A) (hP : ∀ s, cl (P s) = decode b (fun i => tensorRead (pulseKernel (R := ℤ)) (fun t => c t i) s)) (t) : ∃ Z : A, cl Z = decode b (c t)` (`:36-42`); `actual_source_of_full_digit_mask (cl) (W : Submodule ℚ M) (hW : W ≤ LinearMap.range cl) (b : Module.Basis ι ℚ (M ⧸ W)) (c) (P) (hP) (hdigit) : Function.Surjective cl` (`:56-64`); `actual_source_of_mod3_span (…) (hspan) : Function.Surjective cl` (`:95-102`).
* `GSTNativeForcedTwoOrder.lean` (header `:1`: "Research draft: full imported dependency cone not yet Lean-checked"): `correction (d : A →ₗ[ℚ] ℚ) (s w : A) : A := w - d w • s` (`:10`); `anchor_order`, `anchor_scale_inverse`, `anchor_order_residual`, `anchor_order_natural` (`:21-57`); `annihilator_order_silent (P F G : Module.End ℚ A) (q) (s) (hs : P s = 0) (hF) (hG) (hq) : q (F (G s) - G (F s)) = 0` (`:61-66`). Imports `GSTNativeWeightedCarrier` for `shear` (`GSTNativeWeightedCarrier.lean:42`).

The recovered branch is an explicit integer combination of whole pulses: `∑ s, ((inverseWeight t s : ℤ) : ℚ) • P s` (`GSTNativeForcedTwoWorldtrace.lean:43`). The "birth" is therefore `range cl = M`, realised inside `span ℚ (Set.range P)`.

### 1.4 The only "letter" module in scope: `GSTQuadricRulingLetterSupply.lean`

Section variables (`:531-537`): `(m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m)) (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (α β : RationalSingularCohomology A (2 * m)) (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → _)) (Z : ∀ p : ℕ, codimensionCycles (quadricWorld m).X p) (Z_A Z_B : codimensionCycles (quadricWorld m).X m) (hZne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → Z p ≠ 0) (hZAB : LinearIndependent ℚ (![Z_A, Z_B] : Fin 2 → _)) (hswap : QuadricRulingSeedSwap m Z_A Z_B)`.

| line | declaration | statement |
|---|---|---|
| 139 | `quadricFoldOperatorOf (α β : X) (f g : X →ₗ[ℚ] ℚ) : X →ₗ[ℚ] X := LinearMap.smulRight f β` | def |
| 274 | `quadricFoldOperator (m) (A) (α β) (hαβ) := quadricFoldOperatorOf α β (Classical.choose (exists_pair_functionals hαβ)).1 (…).2` | def |
| 425 | `foldLaw_apply (T) (α β) (hαβ) (hspan : rationalHodgeSubspace (H.hodgeBigrading p) = Submodule.span ℚ (Set.range ![α, β])) (hT : ∀ a b, T (a • α + b • β) = a • β) (x : ClassicalHodgeFiber V H p) : T x.1 = (foldLetter (rulingBasis α β hαβ hspan) x : ClassicalHodgeFiber V H p : _)` | theorem |
| 545 | `QuadricRulingLetterRealized : Prop := ∃ K : FiniteClosedCorrespondence (quadricWorld m), K.RealizesAmbientOnPoints (H := quadricHodgeDataC …) (quadricFoldOperator m A α β hαβ)` | def (gate) |
| 553/561 | `QuadricRulingProjLetterRealized`, `QuadricRulingDiagLetterRealized` | defs (gates) |
| 573 | `quadricRulingLetterC (K) (hK) : RealizedFiniteClosedCorrespondence (quadricWorld m) (quadricHodgeDataC …) m where geometry := K; cohomologyOperator := quadricFoldOperator …; realizes_on_points := hK` | def |
| 589/607 | `quadricRulingLetterC_hodgeCompatible`, `quadricRulingLetterC_hodgeOperator : … = foldLetter (quadricRulingBasis …)` | theorems |
| 729 | `quadric_rulingLetterSupply (hgate : QuadricRulingLetterRealized …) : QuadricRulingLetterSupply m A κ α β hαβ Z Z_A Z_B hZne hZAB hswap` | theorem (gate ⇒ named lemma) |
| 740/753 | `quadric_supply_of_letterRealized`, `quadric_supplySpan_of_singleCompositeLetter (hgate) : successorFold 1 (quadricRulingBasis …) (quadricRulingBasis …).coord ∈ SupplySpan (quadricWorld m) (quadricDatum …) m` | theorems |
| 769/783/799/812/829 | h₁, h₀, off-diagonal, Künneth, composite-iff rows, each under a gate | theorems |

Module header: "every statement is proved unconditionally EXCEPT the gate-consuming supply rows, whose single hypothesis is the named gate itself (a Prop, never assumed)" (`:100-101`). Strike status: "THE RESIDUAL GAP (one, named): `QuadricRulingLetterRealized`" (`:947`).

Shape bound at the current head: `quadricFoldOperatorOf … := LinearMap.smulRight f β` (`:139-140`) is exactly the operator shape covered by `GLMSingleWord.smulRight_span_le (f) (β) (z) : span ℚ (range (fun n => ((LinearMap.smulRight f β : Module.End ℚ F) ^ n) z)) ≤ span ℚ (range (![z, β]))` (`GLMSingleWord.lean:372-374`, §4 "Rank-one words: the shape of the owner's fold operator" `:311`). So this letter's Krylov span has rank at most 2 and can be cyclic only on a fibre of rank at most 2.

### 1.5 Cycle / seed / letter / word / orbit objects actually used

| object | repo definition | used by forced-two / conic? |
|---|---|---|
| cycle group | `codimensionCycles` (`GSTGeometricRealizationStage2D.lean:42`) | no — abstract `A` or `R` |
| seed cycle | `RealizedCorrespondenceKrylovCertificate.seedCycle : codimensionCycles V.X p` (`GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:59`) | no |
| class map | `H.cycleClass p : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)` (`GSTCanonicalGenuineFamily.lean:252`) | no — abstract `cl : A →ₗ[ℚ] M`, `L : A →ₗ[ℚ] (I → ℚ)` |
| letter | `RealizedFiniteClosedCorrespondence` with fields `geometry : FiniteClosedCorrespondence V`, `cohomologyOperator`, `realizes_on_points : geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator` (`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76`) | only `GSTQuadricRulingLetterSupply` (quadric world) |
| word | `RealizedCorrespondenceWord V H p := List (ℚ × RealizedFiniteClosedCorrespondence V H p)` (`:204-208`); operator `realizedWordPair` (`:256`) | no |
| Hodge orbit | `hodgeOrbit : Nat → ClassicalHodgeFiber V H p` (`KrylovFinale.lean:92`); `IsKrylovCyclic := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤` (`:123-125`) | no |

## 2. Hypothesis inventory

### 2.1 Cut algebra and conic exchange
* `hu : ∀ i, (2*a i)*u i = 1` (`CutAlgebra:156,211,229`): **(a)** free data of an arbitrary commutative ring. The run note calls this "exact localized sign-ideal algebra with inverses of 2a_i" (`1123-ist.md:83`). No geometric input is encoded.
* `h : x*x = a*a` per coordinate (`:49,59,66,80,87,106`): **(a)** free.
* Conic exchange: no hypotheses beyond typeclasses. **(a)**.
* `monotone_exchange_hit`: `P` (potential), `q` (read), `D`, `m` are **(b)** supplied with no constructor in `GSTNativeConicExchange.lean` / `GSTNativeContactExchangePotential.lean` (`git grep -n "structure \|class "` on both files returns nothing; both are flat theorem modules).

### 2.2 Forced-two pulse / worldtrace return
All of the following are **(b)** — free parameters with no constructor in `GSTNativeForcedTwoPulseReturn.lean` or `GSTNativeForcedTwoWorldtrace.lean` (neither declares a structure or class):
* `P : BitAddress n → A` ("whole pulses"), `c : BitAddress n → ι → ℤ` (latent digits), `hP` (read form), `hspan` (mod-3 span) — `Worldtrace:59-61,98-101`; `PulseReturn:83-85,103-106`.
* `cl : A →ₗ[ℚ] M`, `W : Submodule ℚ M`, `hW : W ≤ range cl`, `b : Module.Basis ι ℚ (M ⧸ W)` — `Worldtrace:57-58,96-97`.
* `hdigit : ∀ j, ∃ a d, ∀ i, (∑ t, a t * c t i) = (if i = j then 1 else 0) + 3 * d i` — `Worldtrace:62-63`.

Classification as **(c)**: the conclusion is `Function.Surjective cl`. When `M` is the degree-`2p` target and `cl` the class map, surjectivity is "every target class is a cycle class" — the Hodge statement at that weight. So `hP ∧ hspan` is a standard conjecture in disguise unless a pulse family with those properties is constructed on the original `X`. The module header does not claim it: "The residual digit matrix need only span modulo three" (`Worldtrace:8-9`); `GSTNativeWorldtraceSourceReturn.lean:14-16`: "This file proves the arithmetic return, not the universal geometric supply of such witnesses." Owner: "It is a credible finite route only when a hidden genuine support atom has actual residual class read" (`1253-ist.md:55`).

### 2.3 `GSTQuadricRulingLetterSupply` (for completeness; not forced-two)
* `A : AnalytificationData (quadricWorld m)`: **(a)** — `g0A_analytification_unconditional (V)` (`GSTProjectivePointsGate.lean:1940`, ledger `GSTCanonicalGenuineFamily.lean:357`).
* `Z_A Z_B`, `hZAB`: **(a)** at `quadricRulingSeedA m h`, `quadricRulingSeedB m h` — `LinearIndependent ℚ ![quadricRulingSeedA m h, quadricRulingSeedB m h]` (`GSTQuadricSeeds.lean:484`), given `h : QuadricRulingLattice m`.
* `hswap : QuadricRulingSeedSwap m Z_A Z_B`: **(a)** at those seeds — `quadricRulingSeedSwap_of_pointSwap (m) [NeZero m] (hlat : GSTQuadricSeeds.QuadricRulingLattice m) (hpt : QuadricRulingPointSwap m) : QuadricRulingSeedSwap m (quadricRulingSeedA m hlat) (quadricRulingSeedB m hlat)` (`GSTQuadricRulingWordRouteC.lean:248-251`) with `quadricRulingPointSwap (m : ℕ) : QuadricRulingPointSwap m` (`GSTQuadricRulingPointSwap.lean:214`).
* `κ`, `α β` with `hαβ`, `Z` with `hZne`: **(b)** free; no constructor in this module.
* `QuadricRulingLetterRealized`, `QuadricRulingProjLetterRealized`, `QuadricRulingDiagLetterRealized` (`:545,553,561`): **(b)** `def … : Prop` with no constructor anywhere. Every occurrence outside the module is a hypothesis `hgate` (`GSTGL2RankTwo.lean:431,554,577,607,1121`; `GSTRulingProjectorsRealized.lean:769,801`). The alternate gates `QuadricRulingGraphLetterOps` (`GSTQuadricGraphLetters.lean:547`) and `CompositeRealized` (`GSTCorrespondenceComp.lean:275-278`, constructed only for line / double-cover worlds, `GSTLineDoubleCoverGeneralM.lean:305,510,547`) are likewise unconstructed for the quadric.
* The datum is not the canonical family: `quadricDatum : HodgeBigradedBettiData (quadricWorld m) := quadricHodgeDataC …` (`GSTQuadricSupplyDischarge.lean:276`), whose middle cycle-class map is `quadricMiddleCycleClassC … := { toFun := fun Wt => quadricRulingOneFunctional … Wt • α + quadricRulingOneFunctional … (quadricRulingPush m Wt) • β, … }` (`GSTQuadricRulingWordRouteC.lean:301-335`) with `quadricRulingOneFunctional := (exists_pair_functionals hZAB).choose.1` (`GSTQuadricHodgeData.lean:602-606`). The class map is defined to land in `span {α, β}`, which is declared to be the middle Hodge fibre (`quadricHodgeDataC_middleFiber`). This is an image-defined target, not `canonicalGenuineFamilyOf inp (quadricWorld m)`.

## 3. Dependency chain to `GSTHypothesis` and the first missing link

The target (`GSTHodgeProofSpine.lean:15-16`): `def GSTHypothesis (data : HodgeDataFamily) : Prop := ∀ V, NativeGSTSingleFoldOrbitLaw V (data V)`, with `NativeGSTSingleFoldOrbitLaw V H : Prop := ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic` (`GSTHodgeSingleHypothesisOrbitCore.lean:29-34`).

Existing chain from letters to the law (none of it touches forced-two or conic exchange):
1. `LiveCapacityChart V H p` (`GSTUniversalGenuineClosure.lean:194-209`) requires `successorFold n b b.coord ∈ span (range (fun r : {r // r.HodgeCompatible} => r.1.hodgeOperator r.2))`.
2. `originalX_cyclic_of_cardinal_capacity (n) (J) (b) (U) (returnLaw) (hcapacity) (hT) : ∃ C, C.IsKrylovCyclic` (`GSTCardinalTernaryGeometryReturn.lean:74-97`) calls `strictNativeFrame n b b.coord hdual R hR hT Z hZ` with `Z` a cycle for `(b 0).1` obtained from `returnLaw` and `hcapacity`.
3. `strictNativeFrame … : ∃ C, C.seedCycle = Z ∧ span (range (forcedWave C.hodgeOperator C.seed)) = span (range v) ∧ … ∧ (C.IsKrylovCyclic ↔ span (range v) = ⊤)` (`GSTPersistentHilbertReturn.lean:234-249`) obtains `W` from `word_of_mem_realized_span R hR T hT` (`GSTHodgeOrbitFrontier.lean:379-388`), a ℚ-combination of letters realising `successorFold d v ell`.
4. `universal_GSTHypothesis_of_inputs (inp) (hC1) (hC2) : GSTHypothesis (canonicalGenuineFamilyOf inp)` (`GSTUniversalGenuineClosure.lean:387-399`).

Word dependence in this chain: `W` realises `successorFold n b b.coord`, where `b` is the fibre basis at `(V, p)`; the seed `Z` satisfies `cycleClass p Z = (b 0).1`. Both are chosen per chart, after the chart is known. The chain therefore does not produce a word before the targets, and its inputs `returnLaw`, `hcapacity`, `hT` are supplied.

First missing link, forced-two side (exact shape needed; `H := canonicalGenuineFamilyOf inp V`):

```
∀ (V : SmoothProjectiveComplexScheme) (p : ℕ),
  ∃ (W : RealizedCorrespondenceWord V H p) (Z : codimensionCycles V.X p),
    H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p) ∧
    ∃ (n : ℕ) (P : (Fin n → Bool) → codimensionCycles V.X p),
      (∀ s, P s ∈ Submodule.span ℚ (Set.range (fun k : ℕ => (realizedWordPair W).cycleOperator^[k] Z))) ∧
      ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
        ∃ x ∈ Submodule.span ℚ (Set.range P), H.cycleClass p x = y
```

Quantifier order: `∀ V ∀ p ∃ W ∃ Z … ∀ y`. The forced-two modules supply only the last line, and only from a supplied `P` with `hP` and `hspan`; they supply no `W` and no proof of the `Krylov`-membership line.

First missing link, quadric-letter side: a letter at the canonical datum, `∃ R : RealizedFiniteClosedCorrespondence (quadricWorld m) (canonicalGenuineFamilyOf inp (quadricWorld m)) m, ∃ hR : R.HodgeCompatible, R.hodgeOperator hR = foldLetter (… canonical middle basis …)`, and then a transfer from `quadricWorld m` to an arbitrary `V`, which does not exist in the repository.

## 4. GLM-PROPOSED reduction (unchecked; `/home/z/projects/draft-2ed48a66-2742-4262-bbd1-6487cd30f1da/glm/lean/GLMPairB.lean`)

Mathlib-only, header states GLM-PROPOSED and unchecked; no `sorry`/`admit`/`axiom`/`native_decide`.

Smallest bridge (GLM-PROPOSED law):
```
theorem fibre_le_span_hodgeOrbit_of_forcedTwoBirth
    (cl : C →ₗ[ℚ] F) (T : HonestLetter cl) (z : C) (Fib : Submodule ℚ F)
    {ι : Type*} (P : ι → C)
    (hbirth : ∀ y ∈ Fib, ∃ x ∈ Submodule.span ℚ (Set.range P), cl x = y)
    (hP : ∀ s, P s ∈ Submodule.span ℚ (Set.range (nativeOrbit cl T z))) :
    Fib ≤ Submodule.span ℚ (Set.range (hodgeOrbit cl T z))
```
`hbirth` is exactly the span form of `actual_source_of_mod3_span` (every fibre class is a rational combination of the whole pulses). `hP` is the one missing link: the pulses already lie in the native Krylov span of ONE seed under ONE honest letter. `T` and `z` are fixed before `y`; only the combination depends on `y`, so the word is target-independent. Supporting lemmas: `map_span_nativeOrbit` (`Submodule.map cl (span ℚ (range (nativeOrbit cl T z))) = span ℚ (range (hodgeOrbit cl T z))`), `exists_combination_of_mem_span`, `monotone_exchange_hit_vacuous_at_constant_read`, `parity_ne_zero`. Section 4 of the file records the repo-typed instantiation (`W : RealizedCorrespondenceWord`, `Z : codimensionCycles V.X p`, letter `(realizedWordPair W).cycleOperator`/`.cohomologyOperator` paired by `CycleClassOperatorPair.cycleClass_natural`) in a comment, not compiled.

Honest reading: the reduction does not make the forced-two birth yield a word; it names the one hypothesis (`hP`, equivalently the existence of `W`) that the forced-two modules do not provide. `GLMSingleWord.witness_not_cyclic` (`GLMSingleWord.lean:246`) shows this hypothesis cannot be dropped.

## 5. Wanted cycle / class / separation supplied under another name

| file:line | name | what it supplies |
|---|---|---|
| `GSTNativeForcedTwoPulseReturn.lean:83,103` | `P : (Fin n → Bool) → A` | "whole pulse" family on the cycle module |
| `GSTNativeForcedTwoPulseReturn.lean:83,103` | `c : (Fin n → Bool) → I → ℤ` | latent branch digits (class reads) |
| `GSTNativeForcedTwoPulseReturn.lean:84-85,104-105` | `hP : L (P s) i = tensorRead pulseKernel (fun t => c t i) s` | the read form (pulse = masked latent classes) |
| `GSTNativeForcedTwoPulseReturn.lean:106` | `hspan` | mod-3 spanning of latent digits |
| `GSTNativeForcedTwoPulseReturn.lean:43,82` | `L : A →ₗ[ℚ] (I → ℚ)` | the read functional (class read) |
| `GSTNativeForcedTwoPulseReturn.lean:87` | `Z : A` | recovered branch element (conclusion) |
| `GSTNativeForcedTwoPulseReturn.lean:21` | `U : Matrix I I ℤ` | lifted unit-packet matrix |
| `GSTNativeForcedTwoWorldtrace.lean:37,57,96` | `cl : A →ₗ[ℚ] M` | class map |
| `GSTNativeForcedTwoWorldtrace.lean:57,96` | `W : Submodule ℚ M`, `hW : W ≤ range cl` | already-reached ("old") class subspace |
| `GSTNativeForcedTwoWorldtrace.lean:58,97` | `b : Module.Basis ι ℚ (M ⧸ W)` | quotient basis |
| `GSTNativeForcedTwoWorldtrace.lean:62-63` | `hdigit` | unit-digit packets with integer carry |
| `GSTNativeForcedTwoWorldtrace.lean:38,59` | `P`, `c`, `hP` | as above, in the quotient read |
| `GSTNativeForcedTwoWorldtrace.lean:42` | `Z : A` | recovered branch (conclusion) |
| `GSTNativeForcedTwoOrder.lean:10-61` | `d`, `q`, `s`, `w`, `u`, `x` | degree functional, read, anchor, carrier |
| `GSTNativeForcedTwoOrder.lean:61` | `P F G : Module.End ℚ A` | spectral annihilator and challengers |
| `GSTNativeForcedTwoCutAlgebra.lean:11-14` | `r : Fin n → R`, `a : Fin n → K` | residual tuple and nodes |
| `GSTNativeForcedTwoCutAlgebra.lean:46,150,153,156,211,229` | `x a u : Fin n → R` | cut values, amplitudes, inverses of `2a` |
| `GSTNativeForcedTwoCutAlgebra.lean:77` | `signPacket` | sign idempotents (no cycle content) |
| `GSTNativeContactExchangePotential.lean:11,13` | `src dst`, `w : E → ℚ`, `divg` | exchange ledger and its divergence |
| `GSTNativeContactExchangePotential.lean:17,33-35` | `P : B → ℚ`, `D`, `m`, `q` | potential, calibration constant, row, read |
| `GSTNativeConicExchange.lean:8,34` | `weight`, `reaches` | edge weight and reachability |
| `GSTNativeSymmetricConic.lean:69,76` | `parity`, `contact` | sign character and contact matrix |
| `GSTQuadricRulingLetterSupply.lean:532,534-537` | `κ`, `Z`, `Z_A Z_B`, `hZne`, `hZAB`, `hswap` | reference classes, cycle family, seeds |
| `GSTQuadricRulingLetterSupply.lean:730,741,754,770,784,800,813-814,830` | `hgate` | the realized letter(s), supplied |
