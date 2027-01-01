# W11b — adversarial audit of session 038 (typed target, hidden Hodge, circular projectors, G0 pins, compile risks)

## Scope
Read: `BRIEF-038.md`; `GLMProposed/GLMS38W00.lean`, `GLMS38W01.lean`, `GLMS38W3.lean`, `GLMS38W06.lean`; reports `W01`–`W8`.
`GLMS38W09.lean`/`GLMS38W10.lean` do NOT exist; the probe file is `GLMS38W3.lean` (not `W03`). Nothing was compiled (no toolchain).
Owner files quoted below were read at the stated lines. Time-boxed: `graphRealized` (Algebra.lean:162-175) was not opened.

## (1) Quantifiers — CONFIRMED-WITH-CAVEAT
* `Deliverable` (`GLMS38W01.lean:37-49`, duplicated verbatim at `GLMS38W06.lean:158-170`): fields `B c`, `hB : cl B ≠ 0`, `hc : cl c ≠ 0`,
  `hcHodge : cl c ∈ rationalHodgeSubspace (H.hodgeBigrading p)`, ONE `r`, ONE `W`, `hrB : r (cl B) ≠ 0`,
  `point_identity : ∀ x : CodimensionPoint V.X p, …`. Same `r` and same `W` for all `x`; `CodimensionPoint X p := {x // Order.coheight x = p}`
  (`GSTNativeCodimensionCyclePresentation.lean:33-34`) is exactly the actual codimension-`p` points. `B` carries NO primitivity or Hodge
  assumption. This matches every item of BOSS's list.
* CAVEAT A (order). As a structure, `∃ h : Deliverable V H p` is `∃ B ∃ c ∃ r ∃ W`. BOSS's "Fix … ACTUAL cycles `B c`" is the `∀ B c`
  reading. That reading is carried ONLY by the conclusion `∃ h, h.B = B ∧ h.c = c` of `exists_deliverable_of_pointIdentityToWord`
  (`GLMS38W06.lean:183-189`), which is conditional on `PointIdentityToWord`. FIX: add to W1 an explicit
  `def Deliverable.forAll V H p : Prop := ∀ B c, cl B ≠ 0 → cl c ≠ 0 → cl c ∈ U → ∃ r, ∃ W, r (cl B) ≠ 0 ∧ (point identity)`.
* CAVEAT B ("actual" read). `r` is ANY `ℚ`-linear functional (W00:40-43, separation). Nothing geometric is required of it. That is what
  BOSS's typed text says, but "actual complementary read" should not be read as "pairing read".
* No existentially quantified hypothesis anywhere in W1/W6 (`point_identity_extends` takes `hpoint : ∀ x`). `PointIdentityToWord`
  (`GLMS38W06.lean:46-54`) is a `def … : Prop` used as a hypothesis: `∀ r ∀ c, cl c Hodge → ∃ W, ∀ x, …`. It is honestly labelled MISSING.
* `point_identity_extends` (`GLMS38W01.lean:72-99`) DOES cover every element of `codimensionCycles V.X p`. Owner chain:
  `finiteNativeEquiv` (`GSTClassicalHodgeCoherentNativeDescent.lean:42-45`) := `compactCyclePresentationLinearEquiv V.X p`
  (`GSTClassicalHodgePointKernelOperatorLift.lean:137-144`) with `toLinearMap := realizePresentationLinear` (= `Finsupp.linearCombination`,
  `:60-64`, `rfl`-equal to `realizeFiniteCodimensionPresentation`, `:67-72`) and `invFun := presentationOfNativeCycle`
  (`GSTCompactNativeCyclePresentation.lean:35-47`: the coefficients of the cycle on its finite support; finiteness via
  `native_cycle_support_finite` on a quasi-compact scheme); `left_inv`/`right_inv` are the roundtrips
  (`GSTClassicalHodgeCompactPresentationRoundtrip.lean:43-`, `ext y` and a case split on `coheight y = p`). This is pure
  algebraic-cycle combinatorics; no cohomology, no Hodge input. The `rfl`/owner-lemma step at `GLMS38W01.lean:61-63` is LEGITIMATE
  (W06:200's `rfl` is a compile risk only, see (5)). VERDICT: CONFIRMED.
* Referee's note (not claimed by anyone): for `p = dim X` every point class is a multiple of `[pt]`, so the existential Deliverable is
  trivially true there with the identity graph carrier. An instance at top grade is no evidence.

## (2) Hidden Hodge assumptions
| place | used | status |
|---|---|---|
| W01:43, W06:164 `hcHodge` | `cl c` Hodge | HYPOTHESIS (fine). It is used ONLY in `licensed_of_pointIdentityToWord` (W06:155); the `Deliverable` itself never uses it. |
| W00:68-70 `scalarWord_mem_of_mem` | `w ∈ U` | HYPOTHESIS. |
| Lean files W00/W01/W3/W06 | — | NO Poincaré duality, NO hard Lefschetz, NO primitivity, NO `cl (at x) = [W_x]` anywhere. |
| W06 §4 (`P¹×P¹`, "PointIdentityToWord HOLDS") | `cl (pt c₀) = h`, `cl (K.nativePointImage p x) = deg • h` | USED SILENTLY on the owner's free `cycleClass`; true only for honest data (input G8, acknowledged at W6:51 end). Should be REDUCED(G8), not PROVED-PAPER. |
| W05:65, W05:84 | "algebraic of type (p,p) ⇒ in rationalHodgeSubspace" | True for honest data, NOT provable for the owner's `H`; REDUCED(G0-3/4). |
| W05:73, W05:85 | primitivity of `B` | Explicitly irrelevant; not used. Fine. |
| W07 §(c) | PD, Hodge symmetry, Hodge orthogonality, AND `A_q ⊆ Hdg_q` | All stated as assumptions, `classical-unimplemented`. See check below. |
| W04:54-107 | Lefschetz decomposition, hard Lefschetz (`L`), Hodge–Riemann adjointness (`Λ`) | Not in Lean; the reduction "ASSUMES the Hodge statement at another grade" is flagged (W04:105-106). Honest, but it is Hodge-strength, not progress. |
| W08:108 | `⟨cl x, h²⟩ = 2Σ [W_x]·h_i h_j` on `(P¹)⁴` | honest `cl` (G8) + product structure. REDUCED(G8). |
| W03:51 (LI) | "`single_i ⊗ cl c` is licensed for a basis of the Hodge fibre" | An INPUT that IS the Hodge-strength statement in disguise (see (3)). Labelled as input, not used silently. |

Check of W07's claim "Rad = 0 ⇔ ChartHodgeStatement (n − p)" on paper: CONFIRMED-WITH-CAVEAT.
With `A_q ⊆ Hdg_q`, Hodge orthogonality gives `⊕_{(r,s)≠(p,p)} H^{r,s} ⊆ (Hdg_{n−p})^⊥`, and by PD `h^{n−p,n−p} = h^{p,p}`, so the
dimensions agree and `(Hdg_{n−p})^⊥ ∩ H^{2p} = ⊕_{(r,s)≠(p,p)} H^{r,s}`; hence `Hdg_p ∩ (Hdg_{n−p})^⊥ = 0` and `Hdg_p ≅ Hdg_{n−p}^*`.
`Rad = {u ∈ A_p : u ⊥ A_{n−p}}` is the kernel of `Hdg_p ≅ Hdg_{n−p}^* → A_{n−p}^*`, which is `0` iff `A_{n−p} = Hdg_{n−p}`.
Caveats: (i) `ChartHodgeStatement` (`GSTStratificationGate.lean:115-118`) is `Hdg ≤ range cl`; the equivalence with `Hdg = A` needs
`A ⊆ Hdg`, i.e. honest `cl`. (ii) `Rad` is the restricted radical only; the full cup pairing has no radical by PD. (iii) This supplies
the READ `⟨·, cl Θ⟩` only; its natural carrier `C × Θ` has infinite left fibres (W06:48), so it gives no WORD.

## (3) Circular projectors — CONFIRMED-WITH-CAVEAT
* An owner letter is `(K, T, h)` with `T` a FREE field (`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76`), and
  `RealizesAmbientOnPoints K T` (`GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237`) constrains `T` ONLY on point classes.
  `nativePointImage` is a set-theoretic sum of residue degrees (`GSTClassicalHodgeFiniteClosedCorrespondence.lean:120-148`), and a carrier
  is a scheme + closed immersion into `X × X` + finite left fibres (`:72-79`). So W6's criterion ("realized iff the point action is a finite
  combination of carrier point-actions") is literally the definition of a word list; `word_eval_of_letters` (W06:74-104) is the `⇐` half.
  No projector, no spanning set of cycle classes, no matching column enters `GLMS38W01/W06`. CONFIRMED.
* Consequently `point_adjust` (`GSTSWordFusion.lean:572-580`) makes every operator agreeing on point classes realized: "realized/licensed"
  carries NO information off `range cl`. The whole content of `PointIdentityToWord` is:
  `∃ K i, q i : ∀ x, cl (Σ q i • (K i).nativePointImage p x) = r (cl (pt x)) • cl c`.
* Does the graph-carrier supply require choosing cycles with prescribed classes? NO for the Hodge statement: for `K = graph f`,
  `nativePointImage p x = f_*(pt x)` (Operator.lean:195-199), and the identity becomes `cl (f_*(pt x)) = r ([x]) • cl c` for every `x`.
  No cycle is chosen with a prescribed class; what is needed is the honest `cl` at all points (G8). NOT circular w.r.t. Hodge.
* BUT it is circular as a REDUCTION: `PointIdentityToWord` is exactly the original problem (the word with rank-one point action), neither
  weaker nor closer to a construction. On a general `X` the identity forces `f_*(x)` to be proportional to `c` for every codimension-`p`
  point, which needs a contraction of `X` onto a subvariety carrying `c` (product-type geometry). All instances of the session
  (`P¹×P¹`, `C₁×C₂`, `(P¹)⁴`, `P^{2p}` with `c = L`) are of that type. The session's Lean takes the carrier form (W06:108-122), NOT the
  "letters from a basis of the Hodge fibre" form (GLMS37W35); no `GLMS38W*` file imports GLMS37W35. The basis form WOULD be circular:
  W03:55 shows `(ND1)+(LI)` force `cl B = 0`, i.e. that route is self-defeating, as W3 says.
* VERDICT: the criterion does not assume what must be constructed, but constructs nothing; the deliverable is OPEN on every `X` without
  a contraction/product structure. Label REDUCED (to `PointIdentityToWord`) is correct; it must not be counted as a step.

## (4) G0 data the deliverable needs on the original `X` (numbered; where the owner states / does not state it)
1. Analytification: `AnalytificationData V := { space : TopCat, pointsEquiv : ComplexPoint V ≃ space }` (`GSTGeometricRealizationStage2F.lean:60-63`).
   NOT stated: that `space` is the complex-analytic space with its topology, Hausdorff, triangulable.
2. Betti cohomology: `rationalSingularChains` = Mathlib chains on `space` (`Stage2F.lean:71-74`). NOT stated: finite-dimensionality
   (`GLMS38W3.lean:39` takes `[FiniteDimensional ℚ E]` as an instance hypothesis, not derived from `V`), cup product, Poincaré duality.
3. Hodge bigrading: `HodgeBigrading VQ n := { component : Fin (n+1) → Submodule ℂ (Complexification VQ), independent, spans }`
   (`GSTGeometricRealizationStage2G.lean:77-85`), `ppComponent := component (ppIndex p)` (`:88-97`). NOT stated: that it is the Hodge
   decomposition of `X` (Hodge symmetry, conjugation, Hodge–Riemann). Any direct-sum grading qualifies, so "cl c Hodge" is an arbitrary
   condition until this is pinned.
4. Cycle class: `cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2*p)`
   (`Stage2G.lean:126-137`) is a FREE linear map. NOT stated: `cl (pt x) ≠ 0`, `cl (pt x) = [W_x]` (G8 of W05:114, W06 §4, W08:117),
   multiplicativity, pushforward/pullback naturality, algebraic ⇒ Hodge.
5. Spine: the graph letter `graphRealized G f` carries `cohomologyOperator := (G.pushforward_naturality p f.hom).cohomologyPushforward`
   (Algebra.lean:162-175, per W06:22): the operator is the SUPPLIED spine's pushforward, i.e. an input. NOT stated in this session: which
   spine is canonical for the original `X`. (Whether `graphRealized` proves `realizes_on_points` or takes it: NOT VERIFIED here.)
6. Compactness: `smoothProjectiveCompactSpace V : CompactSpace V.X` (`GSTClassicalHodgeCoherentNativeDescent.lean:43`) is Zariski
   quasi-compactness, stated in owner Lean; needed only for item (1) of this audit's first section. Fine.
7. `range cl = span of point classes` (`GSTClassicalHodgeAtomicSpan.lean:129`) follows from the presentation equivalence; no G0 input.
8. NOWHERE does the session write which `H` is "the canonical G0 data"; `W01:23` only pins the structure. Until a predicate
   `IsCanonicalG0Data H` (or a construction) exists, `∃ h : Deliverable V H p` is a statement about free data: with a degenerate `H`
   (e.g. `component (ppIndex p) = ⊤`, `cl` arbitrary) it is either trivially true or false and says nothing about `X`.
   This is the main DEFECT of the typed target relative to BOSS's "pin every assumption about canonical G0 data".

## (5) Compile risks (LEAN-UNCHECKED; by line, with proposed fix)
`GLMS38W06.lean`
* :135 `rw [hW, LinearMap.smulRight_apply, ← hK x]` — after the second rewrite the goal is already reflexive; `← hK x` finds no
  `T (cl pt x)` pattern and errors. FIX: drop `← hK x` (`rw [hW, LinearMap.smulRight_apply]`).
* :154 `rw [hW', LinearMap.smulRight_apply]` — the goal `(smulRight r (cl c)) y ∈ U` has no `(realizedWordPair W').cohomologyOperator`;
  `rw [hW']` errors. FIX: `obtain ⟨W', -, -⟩` and `rw [LinearMap.smulRight_apply]`.
* :99 `rw [operatorPair_cohomology, hK a x, h0, zero_add]` — `hK a x` must see `T a` through the structure projection
  `(⟨K a, T a, hK a⟩).cohomologyOperator`; `rw` may not reduce it. FIX: insert `show q a • T a (…) + _ = _` before, or `simp only []`.
* :200 `rfl : finiteNativeEquiv V p φ = realizeFiniteCodimensionPresentation …` — must unfold `finiteNativeEquiv` through its
  `by letI …; exact …` body. FIX: use the W01 route (`realizePresentationLinear_apply V.X p φ`) or `compactCyclePresentationLinearEquiv_apply`.
* :150 `point_adjust H p …` — namespace `GSTSConstructionField.QuantaFlux.Fusion` (opened at `GSTSWordFusion.lean:254`, confirmed);
  explicit `H p` to be checked against that section's `variable` line.
* :146/:151 `Module.End ℚ E` vs `E →ₗ[ℚ] E` unification; :81/:104 `List.sum l (fun i => …)` and `List.sum_cons` names (fallback: `List.foldr`).
* :111 `∃ (ι : Type)` with `word_eval_of_letters {ι : Type*}` — universe 0 instance, fine.
`GLMS38W01.lean`
* :61-63 `realizePresentationLinear_apply` applied to `finiteNativeEquiv V p φ` — needs the same unfolding; instance argument differs
  (proof-irrelevant, OK). FIX: `unfold finiteNativeEquiv` first, or `letI : CompactSpace V.X := smoothProjectiveCompactSpace V` + `compactCyclePresentationLinearEquiv_apply`.
* :65 `AddMemClass.coe_sum`/`coe_smul` — names depend on the Mathlib `Finsupp.sum`/`AddMonoidAlgebra` naming; copy the lemma list of the
  owner's `realizeFiniteCodimensionPresentation_apply` proof. :66 `Submodule.sum_mem` is applied to a sum in `codimensionCycles` (a
  `Subtype`) while the span lives in `AlgebraicCycle V.X ℚ`; may need `AddMemClass.coe_sum` on `↑`. FIX: prove `Z.1 ∈ span` directly.
* :88 `Submodule.span_induction ?_ ?_ ?_ ?_ h` — order of the membership hypothesis depends on the Mathlib version. FIX: the `induction …
  using Submodule.span_induction with | mem | zero | add | smul` form used at W00:59.
* :125 `smul_ne_zero h.hrB h.hc` needs `NoZeroSMulDivisors ℚ (RationalSingularCohomology H.analytification (2*p))`; W01:70 says the owner
  uses it (`GSTClassicalHodgeLocalSeedBareLefschetzExtinction.lean:133`) — confirm the instance is for the same type.
`GLMS38W3.lean`
* :41, :54 `Basis.coord` / `Basis.coord_apply` — deprecated in current Mathlib. FIX: `(b.repr ≫ₗ Finsupp.lapply i)` or `b.equivFunL`.
* :31-34 `Finset.sum_apply` on `Fin n → E` with a dependent function — should be fine; `simp only [Pi.smul_apply, …]` to be checked.
`GLMS38W00.lean`
* :42 pattern `⟨r, hr, _⟩` of `Submodule.exists_dual_map_eq_bot_of_notMem` — the component order must match the owner's call
  (`GSTRelativeGramTrace.lean:102-109`), as the header says; not re-checked here.

## Verdicts
(1) CONFIRMED-WITH-CAVEAT (typed `∃` form is weaker than BOSS's `∀ B c`; the `∀` form lives only inside the conditional W06 theorem). `point_identity_extends`: CONFIRMED.
(2) Lean: CONFIRMED (no hidden Hodge use). Paper: W07 CONFIRMED-WITH-CAVEAT (assumes `A ⊆ Hdg` + classical theory, supplies no word); W06 §4 / W05 / W08 REDUCED(G8); W04 Hodge-strength, not a step.
(3) CONFIRMED-WITH-CAVEAT (no circular input in the Lean; the reduction is content-identical to the target and OPEN in general).
(4) DEFECT: the canonical G0 data are not pinned anywhere in the session (items 1–5, 8).
(5) 14 compile risks listed; 4 are certain errors if compiled as written (W06:135, W06:154, likely W01:88 or W06:200).
