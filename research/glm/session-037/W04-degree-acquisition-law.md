# W04 — Degree acquisition law from the owner recursion  (GLM session 037)

## Assignment
Boss's task A.4: on the arbitrary original smooth projective `X`, is there a law `D(·)` assigning a
degree `d` to each datum such that every detector-visible cycle needed at a Hodge class is found among
cycles of degree `≤ d`? Files: `GLMProposed/GLMS37W04.lean` (new, Mathlib-only), this report; slice S04 audit.

## Answer in one sentence
For degree banks that cover the genuine cycles and are nested, "every Hodge class is a rational
combination of cycle classes of ONE bank" (equivalently, by W03, every detector reading the class reads a
cycle of that bank) holds iff the chart Hodge statement `U ≤ LinearMap.range cl` holds — so a degree law
exists exactly when Hodge holds, and (DOT's isogeny family) the degree it needs is not bounded by the
fixed Hilbert data.   Label: **HODGE-STRENGTH** (Lean part `ABSTRACT-LEAN-UNCHECKED`; the
"no cutoff from fixed Hilbert data" half is DOT's paper-level fact, quoted, not Lean).

## Exact statements relied on (file:line, quoted)
* `GSTStratificationGate.lean:115-118`: `def ChartHodgeStatement (V) (H) (p : ℕ) : Prop :=
  rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* `GSTGeometricRealizationStage2D.lean:42`: `noncomputable def codimensionCycles` (genuine cycles).
* W03 `GLMProposed/GLMS37W03.lean:53` `family_acceptance_iff_mem_span` (`(∀ q, q α ≠ 0 → ∃ t,
  q (cl (Z t)) ≠ 0) ↔ α ∈ span ℚ (range (cl ∘ Z))`), `:141` `iSup_span_eq_range_of_cover`, `:158`
  `graded_acceptance_iff_hodge_slice_of_cover` — read, not redone (the cover lemma is re-proved
  self-contained here because repo imports are forbidden).
* DOT `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md:58`: "For any prime ℓ,
  E=C/(Z+τZ), τ transcendental upper-half-plane, E_ℓ=C/((1/ℓ)Z+τZ). Actual quotient φ=[identity] degree ℓ."
  … "Surface S=E×E_ℓ, horizontal B1, vertical B2, H_s=3(B1+B2) very ample cubic product Segre, H_s²=18,
  Hilbert polynomial9t²." … "Thus ℓ≤d_fd_g, deg_Hs W=3(d_f+d_g)≥6√ℓ." (for every `q_s`-visible curve `W`).
* `:62`: "ALL X have fixed dim, polarization H^{2p}=9(2p)!, embedded Hilbert polynomial9t²(t+1)^{2p−2},
  ambient P^{9·2^{2p−2}−1}, Hodge rank fixed" … "Yet first q-source unbounded: if 9(2p)! d^p <6p!√ℓ,
  EVERY first degree-d cut component blind regardless later symbolic/cardinal navigation." …
  "Thus no universal cutoff solely from such combinatorial, Hilbert/rank/normalized-period/comass budgets."

## Result
Setup (Mathlib-only): ℚ-spaces `F`, `C`; `cl : C →ₗ[ℚ] F`; banks `B : ℕ → Set C`; bank of classes
`A d := Submodule.span ℚ (cl '' B d)` (monotonicity NOT assumed); Hodge subspace `U : Submodule ℚ F`.
DEGREE LAW := `∀ α : F, α ∈ U → ∃ d, α ∈ A d` (the degree may depend on `α`). By W03
`family_acceptance_iff_mem_span` this says: for every detector `q` with `q α ≠ 0` some `c ∈ B d`
has `q (cl c) ≠ 0`.

* (a1) `degreeLaw_iff_hodge`: `∀ d, A d ≤ A (d+1)` → `(∀ α ∈ U, ∃ d, α ∈ A d) ↔ U ≤ ⨆ d, A d`.
  Proof: `→` `le_iSup`; `←` helper `mem_iSup_of_nested` (`x ∈ ⨆ d, A d → ∃ d, x ∈ A d`), which
  applies `Submodule.mem_iSup_of_directed` to `Directed (· ≤ ·) A`, obtained from step-nestedness by
  `le_of_nested` (induction on the index, `max i j` as the common upper bound).
* (a2) `degreeLaw_le_iSup`: without nestedness only `(∀ α ∈ U, ∃ d, α ∈ A d) → U ≤ ⨆ d, A d` holds.
  The converse fails: `F = ℚ²`, `A 0 = ℚ∙(1,0)`, `A 1 = ℚ∙(0,1)`, `A d = ⊥ (d ≥ 2)`; then
  `(1,1) ∈ A 0 ⊔ A 1 = ⨆ d, A d` but `(1,1) ∉ A d` for all `d` (witness stated in prose, not Lean).
* HODGE-STRENGTH, `degreeLaw_exists_imp_hodge` (no hypothesis on the banks):
  `(∀ α ∈ U, ∃ d, α ∈ span ℚ (cl '' B d)) → U ≤ LinearMap.range cl`, because `A d ≤ range cl` always.
  Hence any construction that, on ARBITRARY `V`, returns for every Hodge class a degree `d` with
  `α ∈ span ℚ (cl '' B d)` proves `ChartHodgeStatement V H p` (put `U := rationalHodgeSubspace`,
  `cl := H.cycleClass p`, `C := codimensionCycles V.X p`).
* (b) `degreeLaw_exists_iff_hodge_of_cover` (MAIN): cover `∀ c, ∃ d, c ∈ B d` and nested banks
  `∀ d, B d ⊆ B (d+1)` → `(∀ α ∈ U, ∃ d, α ∈ span ℚ (cl '' B d)) ↔ U ≤ LinearMap.range cl`.
  Proof: `⨆ d, span ℚ (cl '' B d) = range cl` (cover: `iSup_le`/`span_le` one way, `le_iSup`/`subset_span`
  the other), `span_nested_of_nested` (`span_mono`), then (a1). `→` needs neither hypothesis.
* (c) `not_le_iSup_iff_exists_not_mem`: nested → `(∃ α ∈ U, ∀ d, α ∉ A d) ↔ ¬ U ≤ ⨆ d, A d` (`←` is
  hypothesis-free). `no_degreeLaw_of_unbounded` (hypothesis-free): `(∃ α ∈ U, ∀ d, α ∉ A d) →
  ¬ (∀ α ∈ U, ∃ d, α ∈ A d)`. The quantifier swap `∀ d, ∃ α_d ∈ U, α_d ∉ A d` does NOT suffice for
  infinite `U` (`A d := span ℚ {e 0, …, e (d−1)}`, `U := ⨆ d, A d`: every `α ∈ U` is in some bank,
  yet every bank misses a Hodge class).
* (e) `uniform_degreeLaw_of_finite`: nested banks, `v : Fin n → F` with `v i ∈ U` and
  `U ≤ span ℚ (range v)`, and a per-class law → `∃ d, U ≤ A d` (ONE degree for the whole Hodge space;
  `d := Finset.sup univ f`, `f i` the degree of `v i`). For such `U` the swapped hypothesis of (c)
  does kill the law (contrapositive). This is the "law in the datum alone" reading of task A.4.
* (d) Arithmetic mirror of DOT's family: `sqrt_square K : Nat.sqrt ((K+1)*(K+1)) = K+1`,
  `exists_square_with_large_sqrt (K) : ∃ ℓ, 6 * Nat.sqrt ℓ > K`,
  `exists_prime_with_large_sqrt (K) : ∃ ℓ, Nat.Prime ℓ ∧ 6 * Nat.sqrt ℓ > K`
  (`ℓ` a prime `≥ (K+1)²`, from `Nat.exists_infinite_primes`; `Nat.le_sqrt`).

Reading of DOT (paper-level, quoted): banks `B_ℓ d := {W on X_ℓ | deg_{H_ℓ} W ≤ d}` are nested and cover.
The class `β_ℓ` is a Hodge class (`q_ℓ β_ℓ = 1`). If `β_ℓ ∈ span ℚ (cl '' B_ℓ d)`, W03's equivalence gives
a `W ∈ B_ℓ d` with `q_ℓ (cl W) ≠ 0`, and DOT's bound forces `d ≥ 6 p! √ℓ`. So the least degree of the law at
`β_ℓ` (and the uniform degree of (e)) tends to infinity over a family with ONE fixed Hilbert polynomial
`9t²(t+1)^{2p−2}` (`9t²` for `p = 2`): no function of the fixed Hilbert data bounds it. This is a bound on
how LARGE a degree law must be, not a failure of the law (Hodge holds for `β_ℓ`, which is algebraic).

Caveats: (i) cover and nestedness are hypotheses; the repo has no degree function on
`codimensionCycles V.X p` (G0-C `classical-unimplemented`), so `B d` is not instantiated in the repo.
(ii) (e) needs a finitely spanned `U`; the repo does not establish finite-dimensionality of
`rationalHodgeSubspace` for arbitrary `V`. (iii) DOT's `deg_Hs W ≥ 6√ℓ` was not re-proved here.

## Lean file
`GLMProposed/GLMS37W04.lean` — 178 lines, `import Mathlib` only, header `GLM-PROPOSED —
ABSTRACT-LEAN-UNCHECKED (session 037, W04)`, 14 theorems each followed by `#print axioms`:
`le_of_nested`, `mem_iSup_of_nested`, `degreeLaw_iff_hodge`, `degreeLaw_le_iSup`,
`degreeLaw_exists_imp_hodge`, `iSup_span_eq_range_of_cover`, `span_nested_of_nested`,
`degreeLaw_exists_iff_hodge_of_cover`, `not_le_iSup_iff_exists_not_mem`, `no_degreeLaw_of_unbounded`,
`uniform_degreeLaw_of_finite`, `sqrt_square`, `exists_square_with_large_sqrt`,
`exists_prime_with_large_sqrt`. Label: ABSTRACT-LEAN-UNCHECKED (never compiled: no toolchain).
Identifier verification: `Submodule.mem_iSup_of_directed` = `Mathlib/LinearAlgebra/Span/Defs.lean:360`
of tag `v4.33.0-rc2` (`theorem mem_iSup_of_directed {ι} [Nonempty ι] (S : ι → Submodule R M)
(H : Directed (· ≤ ·) S) {x} : x ∈ iSup S ↔ ∃ i, x ∈ S i`); `Nat.le_sqrt` `Mathlib/Data/Nat/Sqrt.lean:37`
(`m ≤ sqrt n ↔ m * m ≤ n`), `Nat.sqrt_eq` `:78` — all three read from the raw source at
`https://raw.githubusercontent.com/leanprover-community/mathlib4/v4.33.0-rc2/...` (the task's URL
`.../leanprover/mathlib4/...` returns 404; the organisation is `leanprover-community`). In repo owner
files: `Nat.exists_infinite_primes` (`GSTNativeContactModularBirth.lean:25`),
`Submodule.mem_span_range_iff_exists_fun` (`GSTKrylovCapacityBettiBounds.lean:151`, pinned
`RingTheory_Ideal_Operations.lean:1370-1373`), `Submodule.span_mono` (`GSTFinitePointLawLanding.lean:380`),
`Submodule.sum_mem` (`GSTPrimeRadixRegularSeed.lean:488`), `Submodule.smul_mem`
(`GSTNativeActualPulseRange.lean:62`), `le_iSup` (`GSTProductRadixGraphOrbit.lean:120`), `iSup_le`
(`GSTG0IdentificationSeam.lean:152`), `Finset.le_sup` (`GSTCardinalDefectTermination.lean:141`),
`le_max_left/right` (`GSTNativeActualJetPreservingCut.lean:107-108`), `omega`
(`GSTNativeContactModularBirth.lean:26`); `Submodule.span_le`, `Submodule.subset_span`,
`LinearMap.mem_range` as in W03. No `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`maxHeartbeats`.

## Places that supply the wanted cycle under another name
* `GSTClassicalHodgeProjectivePrincipalSection.lean:52,123,149,156,220` — supplies genuine reduced
  principal closed subschemes of projective space (`projectivePrincipalSection`, `principalSection`,
  `principalSectionAt`) pulled back along `V.projective.immersion`, with an equation avoiding a chosen
  point (`source_not_mem_principalSection`, `:211`). Hypersurface-type sections only; no degree bound
  (`degree_pos` only), not members of `codimensionCycles`, no cycle class, no detector reading;
  `:22` "No Hodge data and no cycle-class map occur here." Not a supply of the wanted cycle.
* Otherwise none found in S04.

## Slice audit (S04 — 10 modules, 1833 lines, depth 1–3)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTNativeCurvaturePath | 167 | curvature carry `carry N g seed : ℕ → A × A` on one native fold; `carry_classes` (readout `cl (carry k) = (v k, v (k+1))`), `source_for_each_channel`, `curvature_orbit_spans`, `simultaneous_native_pivots` | orbit side only: imported by S34 `GSTHodgeNativeCurvaturePath`, `GSTHodgeNativeWorldtraceOrbit`; no cycle on `X` | all geometry in hypotheses `natural`, `hgap`, `hedge`, `hcover`; header `:12-14` "The cycle-class square and the curvature equations on the genuine original-X fiber are the geometric inputs. No preimage for any channel except the initial seed is provided." |
| GSTWeilSeedDiscriminator | 202 | exact ℚ-arithmetic of the 3-dimensional `[2+i]` block (`T²e = −14 T e − 625 e`): `krylovDet_factor`, `exceptional_pair_spans`, `mixed_channel_cover`, `span_of_arbitrary_mixed_weil_seed` | orbit side only: imported by S34 `GSTHodgeWeilForwardOrbit` | `hcover` (span = ⊤) assumed; header `:9-10` "This arithmetic is not a construction of a cycle representing the exceptional seed" |
| GSTClassicalHodgeProjectivePrincipalSection | 258 | reduced principal closed subschemes of projective space and their pullbacks to `V.X` | no (importers: S20/S21 `GSTClassicalHodgePrincipalSectionNoetherian`, `GSTClassicalHodgeProjectiveSeparatorKrull`) | `set_option maxHeartbeats 30000000` (`:25`); no Hodge data, no cycle class, no codimension-`p` cycle |
| GSTFourPowerAffineExponentPeel | 180 | 3-adic digit peel of affine four-power orbits (`peel0/1/2`, `affineOrbit_low_trit_exact`, `affineOrbit_exponent_trichotomy`) | no | combinatorial GST world; `maxHeartbeats 20000000` |
| GSTFourPowerDirectExistence | 202 | `CommonTwo`, `FourPowerDirectExistence : Prop` and implications (`directExistence_implies_source_two`, `commonTwo_iff_exists_killingTrit_hit`) | no | `FourPowerDirectExistence` (`:26-28`) is a DEFINITION; this module proves no existence, only consequences; `maxHeartbeats 20000000` (`:7`) |
| GSTFourPowerDirectNo22 | 143 | forbids digit `22` under no-common-two hypotheses | no | `maxHeartbeats 20000000`; nothing geometric |
| GSTFourPowerOntologicalAdapter | 97 | `CreationCertificate`, `FourPowerCreationMaster : Prop`, `creation_certificate_iff_navigation_fourPower` | no | `:18-19` "Exact standalone proposition formerly intended to be supplied by `gst_four_power_creation_certificate_inline`. It is a dependency, not an axiom." — an unproven dependency Prop |
| GSTInfiniteBadTransport | 196 | all-depth bad-language transport (`InfiniteBadCoupledControl`, `infinite_bad_coupled_control`) | no | `maxHeartbeats 10000000`; hypotheses `CoupledInvariant`, `SeededBadTrace` |
| GSTU2DAtomicBridge | 228 | U-chart charge = carry potential; `weighted_mixed_rectangle_*`, `infoPotential_nonpositive` | no | `maxHeartbeats 10000000`; purely combinatorial |
| GSTFourPowerAffineBadState | 160 | transfer `commonTwo_iff_affineCommonTwo`, residue cases | no | `maxHeartbeats 20000000` |

No `sorry`/`admit`/`axiom` in S04. Two modules feed the S34 spine (orbit words), none supplies a cycle.

## Repair notes
None assigned.

## What remains
* Surviving statement (every quantifier): for every ℚ-space `F`, every `cl : C →ₗ[ℚ] F`, every
  `B : ℕ → Set C` with `∀ c, ∃ d, c ∈ B d` and `∀ d, B d ⊆ B (d+1)`, and every `U`:
  `(∀ α : F, α ∈ U → ∃ d, α ∈ span ℚ (cl '' B d)) ↔ U ≤ LinearMap.range cl`; and without any
  hypothesis on `B`: the `→` direction. A repo-typed instance needs a degree grading of
  `codimensionCycles V.X p` and G0-C — neither exists (OPEN, `classical-unimplemented`).
* The uniform law (e) in the repo needs finite-dimensionality of `rationalHodgeSubspace` for
  arbitrary `V` (OPEN in the repo).
* CI compilation of `GLMProposed/GLMS37W04.lean` (job `verify-glm-proposed-mathlib`) is pending.
* DOT's bound `deg_H W ≥ 6 p! √ℓ` stays paper-level; only `6√ℓ > K` is Lean here.
