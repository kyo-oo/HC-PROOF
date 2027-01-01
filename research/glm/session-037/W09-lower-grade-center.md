# W09 — Lower-grade center for DOT's embedded exceptional route (GLM session 037)

## Assignment
Boss task B.9 (DOT's embedded route): build the lower-grade center of
`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` §2 (lines 17–36); audit owner Lean for blow-up
centres; prove the ample-carrier blindness law; audit slice S17.

## Answer in one sentence
No blow-up `Bl_I X` of an original `V.X` is ever constructed in the owner's Lean (only abstract ring/structure
carriers), and DOT's own text treats the centre, its q-visible prime bank and the coherent same-support ideal as
required inputs, not constructed objects; what IS provable is that an ample (split) carrier is blind to every
detector that kills the ample power, so B.9 is `OPEN`, reduced to a non-ample / singular-contact carrier whose
q-visible bank is `HODGE-STRENGTH`.

## Exact statements relied on (file:line, quoted)
DOT, `2027-01-01-0953-ist.md`:
- :21 "Let actual I regular immersion center C of codim c<p in X. At η_W of a grade-p prime W⊂C_reg, true regular
  local ring dim p, parameters x_1,…,x_c normal to C and y_1,…,y_{p−c} in C. Let r=c−l, 1≤l≤c, conormal corank l"
- :23 "I²⊂J⊂I, SAME reduced support, J=I away W (require actual coherent global preimage and bank, no lower-codim
  unaccounted jump). Blow I; … Residual regular center T=P^{l−1}_{κ(η_W)} in E … Blow T, F exception, E_J=E+F."
- :26–28 "=(-1)^{p−1} w_{p,c,l}, w=Σ_{j=0}^{l−1} binom(p−c+l,j)>0. Thus Q(J)−Q(I)=−w q([W])."
- :30 (singular lci variant) "Need coherent global parameter-supported ideal and rank-r submodule, no claim smooth C."
- :34 "Actual lci C codim c<p, finite real bank W_i⊂C generically C_reg, no q-visible advance choice. High-twist c−1
  conormal sections rank c−1 at all η_i; coherent submodule N'⊂I/I²."
- :36 "Actual global coefficient matrix drops corank along W; if transverse, local normal form above. Important:
  smooth ample C gives all p-primes inside reg blind; genuine q hit needs singular-contact or nonample/nonsplit
  carrier geometry. Polarization-only full expected degeneracy total class ambient, cannot assume its component q.
  This is source extraction from ACTUAL conormal rank-jump bank, not universal acquisition of bank. Use as
  alternative primary next route, perhaps target where lower-grade carrier already has singularities"
- :134 "use it to try to construct a genuine W codim p meeting singular/contact structures of every containing ample
  lower-grade center. Need a real q-visible common/embedded component bank on ARBITRARY ORIGINAL X" …
  "Universal GST/QFSL not proved".  :136 "No universal target closure asserted."

Owner Lean (all quotes verbatim):
- `GSTUniversalResolvedSupportHodge.lean:2638-2646`
  `theorem proper_blowup_mixed_push {A B : Type*} [CommRing A] [CommRing B] (pull : A →+* B) (push : B →+ A)
  (hProjection : ∀ (a : A) (b : B), push (pull a * b) = a * push b) (source center sign : A) (exceptional : B)
  (c : ℕ) (hExceptional : push (exceptional^c) = sign*center) : push (pull source * exceptional^c) = sign * (source*center)`
- `GSTUniversalResolvedSupportHodge.lean:2622-2624` "For rho: Xhat=Bl_S(X)->X, codim(S)=c, exceptional F, the genuine
  Chow identities are projection formula and rho_*(F^c)=(-1)^(c-1)[S]."
- `GSTUniversalResolvedSupportHodge.lean:2632-2633` "The Chow operations of a concrete blowup remain geometric
  inputs; no arbitrary target-cycle preimage is introduced."
- `GSTUniversalResolvedSupportHodge.lean:2682-2684` "The center construction is geometric; no arbitrary target
  preimage is used. It does not assert an algebraic bundle with nonzero prescribed residual period exists on every X."
- `GSTUniversalResolvedSupportHodge.lean:2953-2961` `theorem one_center_exceptional_feedback {A : Type*} [CommRing A]
  [Algebra ℚ A] (ell : A →ₗ[ℚ] ℚ) (h : A) (hPrimitive : ∀ z : A, ell (h*z)=0) (character : ℕ → A) (rank n : ℕ) (k : ℚ)
  (hLower : …) : ell (((-1 : ℚ)^n) • twistedChernClass rank (n+1) (chernFromCharacter character) h k) =
  (Nat.factorial n : ℚ)*ell (character (n+1))`
- `GSTUniversalChowRetractToTarget.lean:419-420` "The cohomological maps and compatibility are external geometric
  inputs; these declarations do NOT construct the blowup in Mathlib."
- `GSTUniversalChowRetractToTarget.lean:447-455` `structure SchemeBlowupGysin (B C T : SmoothProjectiveComplexScheme)
  (HB : HodgeBigradedBettiData B) (HC : HodgeBigradedBettiData C) (HT : HodgeBigradedBettiData T) (c p : ℕ) where
  native : (i : Option (Fin (c-1))) → codimensionCycles (blowupHodgeSource B C c i).X (blowupSourceCodim p c i) →ₗ[ℚ]
  codimensionCycles T.X p` (docstring :444-446 "Gysin maps and Hodge readouts must come from real pullback and
  exceptional divisor operations on the given schemes.")
- `GSTUniversalChowRetractToTarget.lean:897-903` `structure SchemeExceptionalCenterRetract (C T : …) (p : ℕ) where
  exceptionalNative : codimensionCycles C.X p →ₗ[ℚ] codimensionCycles T.X (p+1)` (a field)
- `GSTNativeConormalDerivations.lean:41-45` `theorem native_conormal_derivations (b : Module.Basis J R
  (KaehlerDifferential K R)) (x : I → R) (L : I → J → IsLocalRing.ResidueField R) (hL : …) : ∃ δ : I → Derivation K R R,
  ∀ i k, IsLocalRing.residue R (δ i (x k)) = if i=k then 1 else 0`
- `GSTNativeConormalUnitPulse.lean:13-21` `theorem conormal_unit_full_jacobian (b : Module.Basis J R
  (KaehlerDifferential K R)) (x : I → R) (h : R) … : jacIdeal (∑ j, x j^2+h) … = IsLocalRing.maximalIdeal R`
- `GSTRelativeGramTrace.lean:102-108` `obtain ⟨f, hfx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn
  inferInstance` … `rw [hmap] at hmem; exact (Submodule.mem_bot ℚ).mp hmem` (the call shape reused below).

## Result
**Q1 — blow-up centres in owner Lean.** Grep of `BlowingUp|AdicBlowingUp|blowUp|Blowup.|ReesAlgebra` over every
owner `.lean` file: **0 hits**. The task's other terms hit only `GSTUniversalResolvedSupportHodge.lean`
(15 lines, all inside the two blocks quoted above); `GSTNativeConicExchange.lean` (a ℚ-weighted graph on
conic "patterns") and `GSTNativeForcedTwoCutAlgebra.lean` (Vandermonde residual ideals over an abstract `K → R`)
have **0 hits**. The many `center`/`exceptional` hits elsewhere (`GSTGraphV2SelfExpandingCosmology` 259,
`GSTUniversalChowRetractToTarget` 153, `GSTPrimitiveTransverseCycleExtraction` 57) are combinatorial or field names.
Conclusion: `Bl_I X` of an original `V.X` is **never constructed**; it is asserted abstractly —
`proper_blowup_mixed_push` is a two-line ring identity over abstract `A B`, `pull`, `push`, with the Chow
identity itself as the hypothesis `hExceptional`; `SchemeBlowupGysin` / `SchemeExceptionalCenterRetract` are
structures whose Gysin maps are fields; the owner says so at `GSTUniversalChowRetractToTarget.lean:420`.
"Conormal" in owner Lean is local algebra (derivations dual to Kähler differentials, a Jacobian ideal, and the
ℚ-identity `conormal_rank_drop_coefficient (p d : ℚ) : … = (d - 1)^2`, `GSTSpecialCutDefectBudget.lean:23`), not an
ideal `I/I²` of a centre inside `V.X`.

**Q2 — why the centre must be non-ample / have singular contacts.** On a smooth ample centre every p-prime that the
rank-jump mutation can produce inside `C_reg` is a degeneracy locus of bundles twisted by the ambient polarization,
so its class is carried by the polarization alone and a detector `q` with `q (H^p) = 0` (the primitive detector)
reads zero on all of them — "Polarization-only full expected degeneracy total class ambient, cannot assume its
component q." Hence a genuine hit `q ([W]) ≠ 0` forces `W` onto the singular locus of a singular carrier, or onto
a carrier that is not ample / does not split into polarization multiples: "Important: smooth ample C gives all
p-primes inside reg blind; genuine q hit needs singular-contact or nonample/nonsplit carrier geometry."

**Q3 — is the centre a hypothesis?** Yes, on all three of its parts, in DOT's own words: the ideal "require actual
coherent global preimage and bank, no lower-codim unaccounted jump" (:23), "Need coherent global parameter-supported
ideal and rank-r submodule, no claim smooth C" (:30), the bank "finite real bank W_i⊂C generically C_reg, no q-visible
advance choice" (:34), and the summary "This is source extraction from ACTUAL conormal rank-jump bank, not universal
acquisition of bank" (:36); §8 still lists "Need a real q-visible common/embedded component bank on ARBITRARY
ORIGINAL X" (:134). Nothing in the text constructs, for arbitrary `X`, a centre `C`, a prime `W` with `q ([W]) ≠ 0`,
or the ideal `J`.

**Ample-carrier blindness (abstract law).** ℚ-spaces `C` (cycles on the carrier), `F` (classes),
`cl : C →ₗ[ℚ] F`, `h : F` the ample power, family `Z : ι → C` with `hZ : ∀ i, ∃ a : ℚ, cl (Z i) = a • h`.
- (a) `span_le_singleton : span ℚ (range fun i => cl (Z i)) ≤ span ℚ {h}` — `Submodule.span_le.mpr`, each member is
  `a • h`, `Submodule.smul_mem` + `Submodule.subset_span`.
- (b) `ample_carrier_blind : q h = 0 → q (cl (Z i)) = 0` (`rw [ha, LinearMap.map_smul, hq, smul_zero]`);
  `ample_carrier_span_le_ker : span ℚ (range …) ≤ LinearMap.ker q` (by (a) and `span ℚ {h} ≤ ker q`);
  `ample_carrier_span_blind : y ∈ span → q y = 0`.
- (c) `ample_carrier_cannot_pay : α ∉ span ℚ {h} → ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ q h = 0` — the owner's call shape
  `Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance` gives `⟨q, hqα, hqmap⟩` with
  `hqmap : (span ℚ {h}).map q = ⊥`; `q h ∈ (span ℚ {h}).map q` by `Submodule.mem_map_of_mem`, so `q h = 0`.
  Corollary `ample_carrier_cannot_pay_family`: `∃ q, q α ≠ 0 ∧ ∀ i, q (cl (Z i)) = 0` — no cycle of the ample
  carrier is read by the very detector that reads `α`. Label: `ABSTRACT-LEAN-UNCHECKED`.
- Scope note: `hZ` is the *split* form of DOT's sentence (every class a multiple of `h`); DOT's own statement is
  weaker (total class ambient, component `q` unknown) and "nonsplit" names exactly that gap.

**Status of B.9: `OPEN`.**
- Ample centres exist (complete intersections of hyperplanes) but are blind by (b): `ABSTRACT-LEAN-UNCHECKED`.
- DOT's route is `REDUCED` to the named statement: *for arbitrary smooth projective `X` there exist an lci centre
  `C` of codimension `c < p`, a grade-`p` prime `W` in its bank with `q ([W]) ≠ 0` for the target detector, and a
  coherent ideal `J` with `I² ⊆ J ⊆ I`, same support, `J = I` away from `W`, rank-jump form at `η_W`.*
- That statement is `HODGE-STRENGTH`: `W` is a codimension-`p` cycle on the original `X`, so a bank with
  `q ([W]) ≠ 0` gives `∃ Z ∈ codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0` for every `α` and every `q` with
  `q α ≠ 0` (identifying DOT's functional `q` with the Lean detector) — the acceptance target, which is equivalent to
  `ChartHodgeStatement V H p` by F1. The route therefore presupposes, as a bank, exactly what it would prove.
- The non-ample singular carrier is **not constructed in the repo**. DOT lists as required: a regular-immersion (or
  lci) centre `C` of codim `c < p` (:21, :30); a finite real bank `W_i ⊂ C` generically in `C_reg`, "no q-visible
  advance choice" (:34); the corank-`l` jump at `η_W` with `J = (x_1,…,x_r) + (x_{r+1},…,x_c)·(x_1,…,x_c,y_j)` (:22);
  a coherent global `J` with `I² ⊂ J ⊂ I`, same support, `J = I` away from `W`, "no lower-codim unaccounted jump"
  (:23); a high-twist rank `(c−1)` submodule `N' ⊂ I/I²` and `K(m) = ∩ I_{W_i/C}^{(m_i)}` (:34); for the singular
  variant a "coherent global parameter-supported ideal and rank-r submodule" (:30). The check is arithmetic only:
  "ALL 4495 triples … via Python (not proof substitute)" (:28).

## Lean file
`GLMProposed/GLMS37W09.lean` (105 lines, `import Mathlib` only, no repo imports). Theorems: `span_le_singleton`,
`ampleLine_le_ker`, `ample_carrier_blind`, `ample_carrier_span_le_ker`, `ample_carrier_span_blind`,
`ample_carrier_cannot_pay`, `ample_carrier_cannot_pay_family`; `#print axioms` for each. Every Mathlib name used
(`Submodule.span_le`, `Submodule.smul_mem`, `Submodule.subset_span`, `Set.mem_singleton_iff`,
`Set.singleton_subset_iff`, `LinearMap.mem_ker`, `LinearMap.map_smul`, `smul_zero`, `le_trans`,
`Submodule.mem_map_of_mem`, `Submodule.mem_bot`, `Submodule.exists_dual_map_eq_bot_of_notMem`) occurs in owner
`.lean` files that compile on CI. Label: `ABSTRACT-LEAN-UNCHECKED`.

## Places that supply the wanted cycle under another name
- `GSTUniversalResolvedSupportHodge.lean:2638` `proper_blowup_mixed_push` — supplies the ring identity under the
  hypotheses `hProjection`, `hExceptional`; no centre, no exceptional divisor, no `V.X`.
- `GSTUniversalResolvedSupportHodge.lean:2697` `incidence_center_projective_push_coefficient` — a coefficient
  identity of a Chern polynomial; the owner states (:2682-2684) it does not assert a bundle with the needed residual
  period exists on every `X`.
- `GSTUniversalResolvedSupportHodge.lean:2953` `one_center_exceptional_feedback` — a ℚ-algebra identity for an
  abstract `ell`, `h`, `character`; the centre is `character : ℕ → A`.
- `GSTUniversalChowRetractToTarget.lean:447`, `:897` — structures whose `native`/`betti`/`exceptionalNative` maps
  are fields supplied by the user.
- None of these yields `∃ Z : codimensionCycles V.X p, q (H.cycleClass p Z) ≠ 0` for arbitrary `V`: **none found**.

## Slice audit (S17: 5 modules, 2037 lines, import depth 25–26)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTHodgePoincareStrands | 303 | combinatorial "world cells" `Fin A × Fin B`; Hodge charge `C−d`, charge-strand projectors, reflection `q ↦ (A−B)−q`, strand orthogonality, crown `hodge_poincare_strand_crown` | no | pure finite combinatorics; 0 occurrences of `Scheme`, `cycleClass`, `codimensionCycles`; "Poincare"/"Hodge" name a model, not `H.hodgeBigrading`; `set_option maxHeartbeats 10000000` |
| GSTSquarePureHodgeDuality | 218 | on square worlds the world duality restricts to an involutive ℤ-linear automorphism of the pure-diagonal sector = coordinate reversal; `Bool`-gated `navigationStar` | no | docstring :172 "It does not assume an algebraic Hodge-star correspondence on X"; same combinatorial carrier |
| GSTTheActConstruction | 619 | ternary digits of `4^K`: self-read law, "the act" ↔ feedback-tree escape, kill classes mod 243/729, survivor maps, socket `hTailF_of_feedback` | no | every conclusion is under `hB : erdos_even_conjecture_iff_tailF` (an equivalence hypothesis, :562, :577); unrelated to cycles or cohomology; `maxHeartbeats 20000000` |
| GSTUniversalLefschetzKernel | 575 | closed matrix kernel of powers of an abstract class `L A B` on `WorldCoef A B := WorldCell A B → ℤ`: `binom n (digitDistance)` iff forward and causal time; nilpotency index `A+B−1`; cosmic lift not nilpotent | no | "Lefschetz" is a combinatorial operator on an abstract module; no link to hard Lefschetz on `RationalSingularCohomology`; relies on `worldAct_L_pow_boundary` (imported) |
| GSTBladeWave | 322 | ternary digits of `4^(1+3m)` and `4^(3^a·core)`; `dust_root_mod243`; wave periodicity | no | pure `Nat` arithmetic; imports `GSTTheActConstruction` only |

Importers of S17 modules are the `GSTClassicalHodge*Generation`/`…Arsenal…` family, `GSTHodgeBigradedCosmology`,
`GSTPureHodgeLefschetzKernel` — further combinatorial layers, not `GSTHypothesis`; S17 cannot supply B.9's carrier.

## What remains
For every `V : SmoothProjectiveComplexScheme`, every `H : HodgeBigradedBettiData V` of the canonical family, every
`p : ℕ`, every `α ∈ rationalHodgeSubspace (H.hodgeBigrading p)` and every
`q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ` with `q α ≠ 0`, to exhibit: a closed subscheme
`C ⊆ V.X` of codimension `c < p` that is a regular immersion or lci with ideal `I`; a codimension-`p` closed
subscheme `W ⊆ V.X` with `W ⊆ C_reg` (or `W` on the singular locus of `C`) and `q (H.cycleClass p [W]) ≠ 0`; and a
coherent ideal `J` with `I² ⊆ J ⊆ I`, `V (J) = C`, `J = I` at the generic point of every component of `C` not
containing `W`, and `J` of the rank-jump form at `η_W`. None of `C`, `W`, `I`, `J` is constructed in the repo;
by F1 the existence of `W` alone is the chart Hodge statement, so B.9 cannot be discharged without `HODGE-STRENGTH`.
