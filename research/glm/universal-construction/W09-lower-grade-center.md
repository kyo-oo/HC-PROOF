# W09 (B.9) — Build the lower-grade center (GLM worker 09, 2027-01-01)

Labels: OWNER (quoted, file:line at HEAD 3be37040; every owner file cited is byte-identical to DOT's base
a0e6144c, checked by blob hash) / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / OPEN. Mathlib names
are read from /tmp/mathlib-src/mathlib4-4.33.0-rc2 (paths relative to `Mathlib/`). Counter-model arithmetic:
`python3 -I /tmp/w09_check/check_w09.py` (check, not proof). The W01/W05 dictionary is not repeated. Order
convention (`Scheme.le_iff_specializes`, AlgebraicGeometry/Scheme.lean:160: `a ≤ b ↔ b ⤳ a`): `W ≤ z` means
`W ∈ closure {z}` and `Order.coheight_anti` gives `coheight z ≤ coheight W`; `coheight x = ringKrullDim (stalk x)`
(AlgebraicGeometry/Properties.lean:376).

## 0. Verdict

1. A pure codim-c center is ALREADY CONSTRUCTED by the owner on arbitrary V: `proper_family e f ∅ p hS`
   (GSTNativeProperFamily.lean:40-48) with `S = ∅`. Because `ProjectiveSpectrum.vanishingIdeal ∅ = ⊤`
   (AlgebraicGeometry/ProjectiveSpectrum/Topology.lean:190) the row perturbation is unconstrained, and
   `cut_generic_grade` (GSTNativeProperCutStep.lean:50-64) turns `hlow` into "every component has coheight
   exactly r" for every `r ≤ p`. This finite avoidance (`scalar_avoids`) is the owner's native substitute for
   the pure-codimension half of Bertini; the only missing input is nonemptiness (W05 `globalCut_nonempty`).
2. Krull's theorem alone is one-sided: it gives `coheight ≤ c` for component generic points
   (`cut_has_low_generalization`, GSTNativeOrdinaryCutGrade.lean:15-18); the bound `coheight ≥ c` is the
   regular-sequence half and fails for arbitrary rows (counter-model M2).
3. DOT's "regular immersion center" is not an owner object: Mathlib-provable at the generic point of every
   component (§3(ii)), OPEN elsewhere ("c generators of height c in a regular local ring form a regular
   sequence"; no Cohen–Macaulay theory in the pinned Mathlib).
4. A grade-p prime `W` on the center is classically free (catenarity), which Mathlib lacks. The owner-native
   route runs the same cut machinery on C itself, from one dimension input `htopC` (a point of C of coheight
   ≥ p), with the grade lift by `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular` under the regular-sequence
   hypothesis (§4).
5. `q ([W]) ≠ 0` is the open acquisition (it implies the acceptance target at `(α, q)` with
   `Z := codimensionPointCycle V.X p W`); nothing in the center construction touches `q`. DOT's jump object
   (`I² ⊂ J ⊂ I`, conormal submodule `N'`) has no owner name (§4).

## 1. Target statement (exact Lean types)

```lean
open GSTNativeHomogeneousCutGeneration GSTNativeCodimensionCyclePresentation in
/-- Pure codim-c center cut by c rows on the ORIGINAL scheme: every component has coheight exactly c. -/
def LowerGradeCenter (V : SmoothProjectiveComplexScheme) (c : ℕ) : Prop :=
  ∃ N : ℕ, ∃ G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ, (∀ i, (G i).IsHomogeneous N) ∧
    (∀ x ∈ globalCut V.projective.immersion G, (c : ℕ∞) ≤ Order.coheight x) ∧
    (globalCut V.projective.immersion G).Nonempty
/-- Grade-p primes of the original scheme lying on the center `G`. -/
def CenterPrimes (V) (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ) (p : ℕ) : Type :=
  {W : CodimensionPoint V.X p // W.1 ∈ globalCut V.projective.immersion G}
/-- DOT's embedded prime (§4 defines RegularAt and Jump; the rows and their chart data are quantified). -/
def EmbeddedPrime (V) (H : HodgeBigradedBettiData V) (c p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) : Prop :=
  ∃ (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ) (N : ℕ) (hG : ∀ i, (G i).IsHomogeneous N)
    (a ha) (W : CodimensionPoint V.X p), W.1 ∈ globalCut V.projective.immersion G ∧
    RegularAt V a ha N G hG W.1 ∧ Jump G W.1 ∧
    q (H.cycleClass p (codimensionPointCycle V.X p W)) ≠ 0
```

## 2. (a) Owner inventory for grades `c < p`

| Name | file:line | What it is | Arbitrary V? |
|---|---|---|---|
| `abbrev CodimensionPoint (X) (p) := {x : X // Order.coheight x = p}`; `codimensionPointCycle X p x : codimensionCycles X p` | GSTNativeCodimensionCyclePresentation.lean:33-34, 37-48 | a TYPE and the atom at a GIVEN point; no constructor of points | supplied (the point) |
| `canonicalApexCutCycle [Nonempty V.X] (G) (p) : codimensionCycles V.X p` | GSTClassicalHodgeGeometryFirstGlobalPropagation.lean:420-425 | p principal cuts applied to the codim-0 generic point: a codim-p CYCLE, no support, ideal or point | constructed for arbitrary V given `G`; `canonicalApexCutCycle_is_hodge` :429-435; nonvanishing is the SUPPLIED `positive_cut` :463-467 |
| `cut_has_low_generalization (f) [Smooth f] (N k) (F : Fin k → _) (hF) (x) (hx : x ∈ globalCut e F) : ∃ y ∈ globalCut e F, x ≤ y ∧ coheight y ≤ k` | GSTNativeOrdinaryCutGrade.lean:15-18 | Krull half: every point of a k-row cut generalizes from a point of grade ≤ k (Krull at :44) | OWNER, arbitrary X |
| `supportIdeal e F : X.IdealSheafData`; `supportIdeal_support`; `cut_member` | GSTNativeProperCutStep.lean:19-25, 27-35 | the REDUCED closed subscheme of a cut | OWNER |
| `cut_generic_grade (f) [Smooth f] (N r) (F) (hF) (hlow : ∀ x ∈ globalCut e F, (r : ℕ∞) ≤ coheight x) : ∀ y ∈ mixedBank (supportIdeal e F), coheight y = r` | GSTNativeProperCutStep.lean:50-64 | exact grade of every component from `hlow` | OWNER; `hlow` is a hypothesis here |
| `strict_extension … (H) (havoid : ∀ y ∈ mixedBank (supportIdeal e F), H ∉ (e y).asHomogeneousIdeal) : ∀ x ∈ globalCut e (Fin.cons H F), (r+1 : ℕ∞) ≤ coheight x` | :66-91 | one more row avoids all components ⟹ grade ≥ r+1 | OWNER |
| `proper_family (f) [Smooth f] (S : Finset X) (p) (hS : ∀ x∈S, coheight x = p) : ∃ N₀, ∀ N ≥ N₀, ∀ r ≤ p, ∀ F : Fin r → _, hF → ∃ G, hG ∧ (∀ i, G i - F i ∈ (vanishingIdeal t).toIdeal^2) ∧ (∀ x∈globalCut e G, (r : ℕ∞) ≤ coheight x)` | GSTNativeProperFamily.lean:40-48 | CONSTRUCTS a pure grade-r cut from any `F` (take `F = 0`); `t := e '' S`; with `S = ∅` the congruence is modulo `⊤² = ⊤` | OWNER, arbitrary X; `S` supplied, `S = ∅` free (`hS` by `simp`) |
| `lower_grade_outside_bank`, `square_degree_avoidance`, `common_square_avoidance_at_degree`, `scalar_avoids` | GSTNativeProperFamily.lean:21-35; GSTNativeGlobalProperCutAvoidance.lean:17-21, 55-63, 89-92 | the finite avoidance behind `proper_family` | OWNER |
| `mixedBank (I) : Finset X`, `mem_mixedBank`, `actual_support_decomposes : (I.support : Set X) = ⋃ x ∈ mixedBank I, closure {x}`, `actual_select (I) (T ⊆ mixedBank I) : ∃ A, (destroy I A).support = ⋃ x ∈ T, closure {x}` | GSTNativeActualMixedBranchBank.lean:21-27, 66-70 | components of a closed support; selection of a subset | OWNER; `T` supplied |
| `actual_local_cut (P) [IsNoetherianRing (R P)] : ∃ v : Fin (r P) → A, let J := span v; P ∈ J.minimalPrimes ∧ J.map _ = m P ∧ length (R P ⧸ J.map _) = 1` | GSTNativeLocalCutGeneration.lean:87-91 (`actual_counted_local_cut` :101-106, `actual_regular_local_cut` :110-115) | rows cutting a GIVEN prime sharply (ring level) | OWNER; the prime `P` is supplied |
| `actual_projective_global_sharp_cut [CharZero K] (f) [Smooth f] (x : X) (p) (hp : coheight x = p) : ∃ a ha hx N₀, ∀ N ≥ N₀, ∃ F : Fin p → _, … x ∈ genericPoints (globalCut e F) ∧ …` | GSTNativeHomogeneousCutGeneration.lean:208-223 | p-row cut of which the GIVEN point is a component, multiplicity one | OWNER; the point is supplied |
| `proper_simultaneous_bank (f) [Smooth f] (p) (hp : 0 < p) (x : B → X) (hx : Injective x) (hgrade : ∀ b, coheight (x b) = p) : ∃ a ha hmem N₀, …` | GSTNativeActualProperSimultaneousCut.lean:22-40 | one pure p-cut containing every supplied grade-p point at length one | OWNER; the bank `x` is supplied at grade `p` |
| `actual_stalk_regular (f) [Smooth f] (x) : IsRegularLocalRing (stalk x)`; `actual_stalk_normal_generator_count … (hp : coheight x = p) : (maximalIdeal (stalk x)).spanFinrank = p`; `actual_stalk_exact_normal_parameters … : ∃ (v : Fin p → stalk x) (D : Fin p → Derivation K _ _), span v = m ∧ ∀ i j, D i (v j) = if i = j then 1 else 0` | GSTNativeActualNormalDimension.lean:60-61, 71-73, 79-85 | DOT's "true regular local ring of dimension p with parameters" at any grade-p point | OWNER, arbitrary smooth X |
| `every_ambient_successor_point_has_directed_cut_component (V) (p) (z : CodimensionPoint V.X (p+1)) : ∃ x, coheight x = p ∧ z.1 < x ∧ …` | GSTClassicalHodgePointClosureRelativeCut.lean:512-515 | constructs a grade-p GENERALIZATION of a supplied grade-(p+1) point (the direction we do not need) | OWNER; `z` supplied |
| `lower_grade_mask (A) (p) (S) (hgrade : ∀ y ∈ S, coheight y < p) (hcover : A.support ⊆ ⋃ y ∈ S, closure {y}) (hinside) : ∀ x ∈ A.support, coheight x = p → ∃ y ∈ A.support, x < y` | GSTNativeNonproperBranchSelector.lean:77-85 | a support covered by lower-grade closures has no grade-p component | OWNER; the cover `S` is supplied |
| `proper_blowup_mixed_push (pull : A →+* B) (push : B →+ A) (hProjection) (source center sign : A) (exceptional : B) (c) (hExceptional : push exceptional^c = sign*center)` | GSTUniversalResolvedSupportHodge.lean:2638-2646 | ABSTRACT ring law: the "center" is an element of a ring; no scheme, ideal, conormal or blow-up | OWNER (abstract) |
| `structure ResolvedSupportGysin (c) : supportMap : Y.X ⟶ X.X; nativeGysin; bettiGysin; …` | :63-79 | resolution data of a codim-(c+1) support | SUPPLIED structure |
| `ringKrullDim_quotient_regular_succ`, `local_regular_cut_crown` (one regular equation drops the dimension by one) | GSTClassicalHodgeLocalRegularCutDimension.lean:27-33, 69-76 | Mathlib wrapper; the c-equation law is imported (:1) but never instantiated | OWNER |
| Regular immersion, conormal sheaf `I/I²`, `I² ⊂ J ⊂ I`, scheme blow-up of a center, Bertini | — | ABSENT: `RegularImmersion` 0 hits in top-level GST*; `RegularSequence` occurs only as an import (GSTClassicalHodgeLocalRegularCutDimension.lean:2); `IsRegular R _` 0 uses; `supportIdeal` is reduced, so no `I²` object exists; the owner declares "scheme-level Bertini" a geometric input (GSTUniversalResolvedSupportHodge.lean:2722-2724, :2682-2684) | ABSENT |

## 3. (b) Existence of a codim-c center on paper

**Classical construction (GLM-INFERENCE).** `L` very ample, `d ≫ 1`, `s₁..s_c` general sections of `L^d`:
`C = V(s₁..s_c)` is smooth of pure codimension c (Bertini). Then `t₁..t_{p−c}` general sections of `L^d|_C`:
`W = V(s,t)` is smooth of codimension `p` in `X`, hence of codimension `p − c` in `C`, and lies in `C_reg`.
The classical input splits in three:

(i) *Pure codimension* ("every component of `V(s₁..s_c)` has coheight exactly c"). **Owner-native, no Bertini.**
GLM-PROPOSED glue: `proper_family e V.structureMap ∅ c (by simp)` with `r := c`, `F := fun _ => 0` gives
`G : Fin c → MvPolynomial (Fin (n+1)) ℂ` homogeneous of degree `N ≥ N₀` with `hlow : ∀ x ∈ globalCut e G,
(c : ℕ∞) ≤ Order.coheight x` (for `ℂ`: `Infinite`, `CharZero`, `Finite σ` hold). `cut_generic_grade e f N c G hG
hlow` then gives `∀ y ∈ mixedBank (supportIdeal e G), coheight y = c`. Why `S = ∅` is free: `t = ∅`,
`closure t = ∅`, `lower_grade_outside_bank` is vacuous, `square_degree_avoidance ∅` uses
`projective_bank_generators ∅` (GSTNativeProjectiveBankGenerators.lean:39) whose ideal is `⊤`
(`vanishingIdeal_univ`), so `G i − F i ∈ ⊤` is no constraint. This is a finite prime-avoidance argument
(`scalar_avoids`: the bad scalars form a finite set), not a genericity argument over a parameter space.
Nonemptiness: W05 §2(d) `globalCut_nonempty` (GLM-PROPOSED) with `htop : ∃ y : V.X, (c : ℕ∞) ≤ coheight y`;
its two Mathlib side conditions are `hP` (derivable from `MvPolynomial.ringKrullDim_of_isNoetherianRing` and
`Ideal.height_add_one_le_of_lt_of_isPrime`) and `hfin` (§5 L10 gives a route; no single name).

(ii) *Smooth center / regular immersion at every point.* Bertini. Not owner-native and explicitly disclaimed by
the owner (GSTUniversalResolvedSupportHodge.lean:2722-2724). The weaker statement that suffices for DOT's
local model at a generic point is owner-native: at `z ∈ mixedBank (supportIdeal e G)` the chart prime
`chartPrime hU ⟨z, _⟩` has height `c` (`chartPrime_height`, GSTNativeActualPrimeBank.lean:25-26) in the chart
ring, and `Localization.AtPrime` of it is regular of dimension `c` (`actual_affine_prime_regular`,
GSTNativeActualNormalDimension.lean:98-100), so the prime equals the maximal ideal
(`Ideal.eq_of_le_of_height_le`, RingTheory/Ideal/Height.lean:173; OWNER-used at GSTNativeActualPrimeBank.lean:45):
the reduced center is a regular immersion at each component's generic point (GLM-PROPOSED).

(iii) *Regular immersion at a non-generic point.* The rows generate an ideal of height `c` with `c`
generators in a regular local ring; classically such generators form a regular sequence (Cohen–Macaulay
rings satisfy grade = height). Mathlib has no depth, grade or Cohen–Macaulay theory, so this is OPEN in Lean
even though it is true. The owner has the reverse-use law imported: `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular`.

**Is the pure-codimension statement provable from Krull's principal ideal theorem alone? No.**
Krull (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`, RingTheory/Ideal/KrullsHeightTheorem.lean:239)
gives only `coheight ≤ c` for each component generic point; that is exactly `cut_has_low_generalization`. The
bound `coheight ≥ c` fails for special rows: M2 below (`F = (X₀², X₀X₁)` on `P²`, cut `= {X₀ = 0}`, grade 1 < 2).
The dimension inequality ("c sections leave a scheme of dimension ≥ n − c") is in Mathlib only in
Jacobson-radical form (`ringKrullDim_le_ringKrullDim_quotient_add_card`, :408, hypothesis `s ⊆ Ring.jacobson R`),
which is usable on stalks (`IsLocalRing.ringJacobson_eq_maximalIdeal`, RingTheory/LocalRing/MaximalIdeal/Basic.lean:107)
and not on the Jacobson chart rings of `X`; and it bounds the dimension of the quotient by a proper ideal,
which presumes the rows generate a proper ideal, so it does not by itself give nonemptiness.
**Weakest owner-native statement that suffices:** `hlow` for the produced family, i.e.
`∀ x ∈ globalCut e G, (c : ℕ∞) ≤ Order.coheight x`, together with nonemptiness. It is OWNER-constructive
(3(i)) and is strictly stronger than what Krull gives.

## 4. (c) The grade-p prime on the center: proposition, cheap and q-visible parts

```lean
/-- DOT's hypotheses at W: the c rows are a regular sequence of the chart stalk (regular immersion) and the
center is regular there.  OWNER `primeStalkEquiv` identifies this localisation with `X.presheaf.stalk W`. -/
def RegularAt (V) (a : MvPolynomial (Fin (V.projective.n + 1)) ℂ) (ha : a.IsHomogeneous 1) (N : ℕ)
    (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ) (hG : ∀ i, (G i).IsHomogeneous N) (W : V.X) : Prop :=
  ∃ (U : V.X.Opens) (hU : IsAffineOpen U) (hW : W ∈ U),
    let P := chartPrime hU ⟨W, hW⟩
    let v : Fin c → Localization.AtPrime P :=
      fun i => algebraMap _ _ (actualFrac V.X V.projective.immersion a ha N (G i) (hG i))
    RingTheory.Sequence.IsRegular (Localization.AtPrime P) (List.ofFun v) ∧
    IsRegularLocalRing ((Localization.AtPrime P) ⧸ Ideal.span (Set.range v))
/-- Placeholder for DOT's jump (item B.10): an ideal `J` with `I² ≤ J ≤ I`, same support, conormal
corank l at W.  No owner object carries `I² ⊂ J ⊂ I` (`supportIdeal` is reduced). -/
def Jump (G) (W) : Prop := True   -- OPEN: to be replaced by the B.10 definition, never by an axiom
```

**Proposition (GLM-PROPOSED, owner names).** For `V` smooth projective, `1 ≤ c < p`, and a family `G` with
`hlow : ∀ x ∈ globalCut e G, (c : ℕ∞) ≤ Order.coheight x`, nonempty cut, the dimension input
`htopC : ∃ x ∈ globalCut e G, (p : ℕ∞) ≤ Order.coheight x`, and `hreg : ∀ x ∈ globalCut e G, RegularAt V G x`:
`∃ W : CodimensionPoint V.X p, W.1 ∈ globalCut e G`. Consequently `EmbeddedPrime V H c p q` holds iff some
grade-p prime on some lower-grade center is `q`-visible and carries a jump.
`htopC` is the one dimension input on the center (classically: a closed point of the nonempty closed set
`globalCut e G` has coheight `dim V.X ≥ p`; "closed points have coheight equal to the component dimension" is
not located in Mathlib). It is NOT implied by W05's `htop : ∃ y : V.X, p ≤ coheight y`, whose `y` need not lie
on the center.

*Dimension-theoretic parts (cheap, no `q`).*
* (D1) The center with exact component grade: §3(i) (OWNER + W05 nonemptiness).
* (D2) `W ⊂ C` of grade `p`. Classically `C` is pure of codimension `c`, so each component has dimension
  `n − c ≥ p − c` and has points of every grade below a closed point (catenarity). Mathlib has only
  `Order.coheight_add_one_le` (Order/KrullDimension.lean:306), the strict-generalization direction, and no
  catenarity, so the chain is OPEN as a Mathlib fact. Owner-native route:
  1. `C := (supportIdeal e G).subscheme` (AlgebraicGeometry/IdealSheaf/Subscheme.lean:454) with
     `ι := subschemeι : C ⟶ X` (:472, `IsPreimmersion` :484, `QuasiCompact` :488) and `e_C := ι ≫ e`
     (`IsClosedImmersion (f ≫ g)`, AlgebraicGeometry/Morphisms/ClosedImmersion.lean:87); `C` is Noetherian.
  2. The owner's cut lemmas run on `C` verbatim once `[Smooth f]` is replaced by `[IsNoetherian X]`: its only
     use in `cut_has_low_generalization` is `IsNoetherianRing Γ(X,U)` (GSTNativeOrdinaryCutGrade.lean:23),
     which Mathlib gives for locally Noetherian schemes (AlgebraicGeometry/Noetherian.lean:56-59).
     Then `proper_family e_C ∅ (p−c)` gives `H : Fin (p−c) → _` with `hlow_C`.
  3. Nonemptiness of the `(p−c)`-cut on `C`: `globalCut_nonempty` on `C` needs a point of `C`-coheight
     `≥ p − c`. The point `x` of `htopC` works: `coheight x = ringKrullDim (stalk x) ≤
     ringKrullDim (stalk x ⧸ (G)) + c` by L2 (the `G i` lie in the maximal ideal since `x ∈ globalCut e G`,
     `cut_member` and `globalCut_chart_iff`), so `ringKrullDim 𝒪_{C,x} ≥ p − c`.
  4. `cut_has_low_generalization` on `C` gives `W'` with `coheight_C W' = p − c` exactly (`hlow_C`).
  5. Grade lift: under `RegularAt V G W'.1`, `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular` on the
     stalk gives `coheight W' = (p − c) + c = p` in `X`, and `globalCut e (Fin.append G H) = globalCut e_C H`,
     so `W' ∈ CenterPrimes V (Fin.append G H) p`.
  Step 5 is the one place where the regular-sequence hypothesis (DOT's own "regular immersion center") enters;
  steps 1-4 use Krull, the dimension inequality and OWNER lemmas only.

*q-visible part (the open acquisition).* `q (H.cycleClass p (codimensionPointCycle V.X p W)) ≠ 0`. It is the
January target at `(α, q)` with the atom as witness (`AcceptanceTarget`, W01 §3) restricted to primes on the
center, hence OPEN for arbitrary `V`; the center and `W` are built without `q`, and `Jump` is DOT's item B.10.
Logical position: `∃ W` on some center with `q ([W]) ≠ 0` implies the acceptance target (take
`Z := codimensionPointCycle`); the converse needs a codim-c center through an arbitrary given `W`, OPEN
owner-natively (the first `c` rows of a sharp `p`-cut at `W` cut a component through `W` of grade `≤ c`, not
necessarily `c`). DOT's blindness remark (0953 §2 line 36) concerns the jump, not `W`: on a smooth center every
grade-p prime lies in `C_reg` with one local normal form, so `w_{p,c,l}` cannot select `W`; selection is `q`'s.

## 5. (d) Mathlib-only lemmas for the integrator (pinned source; exact names)

* L1 Krull, upper bound: `Ideal.height_le_card_of_mem_minimalPrimes_span_finset {p : Ideal R} {s : Finset R}
  (hI : p ∈ (Ideal.span s).minimalPrimes) : p.height ≤ s.card` — RingTheory/Ideal/KrullsHeightTheorem.lean:239
  (OWNER-used at GSTNativeOrdinaryCutGrade.lean:44). Companion: `Ideal.exists_finset_card_eq_height_of_isNoetherianRing
  (p) [p.IsPrime] : ∃ s : Finset R, p ∈ (span s).minimalPrimes ∧ s.card = p.height` (:315); `Ideal.exists_minimalPrimes_le
  [J.IsPrime] (e : I ≤ J) : ∃ p ∈ I.minimalPrimes, p ≤ J` — RingTheory/Ideal/MinimalPrime/Basic.lean:75.
* L2 Dimension inequality (the "coheight ≥ n − c" half), Jacobson-radical form:
  `ringKrullDim_le_ringKrullDim_quotient_add_card (s : Finset R) (hs : (s : Set R) ⊆ Ring.jacobson R) :
  ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span s) + s.card` — KrullsHeightTheorem.lean:408; ideal form
  `ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (I) (h : I ≤ Ring.jacobson R)` (:368).
  On a local ring the hypothesis is `s ⊆ maximalIdeal R` via `IsLocalRing.ringJacobson_eq_maximalIdeal`
  (RingTheory/LocalRing/MaximalIdeal/Basic.lean:107).
* L3 Regular sequence, exact dimension drop: `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (rs : List R)
  (reg : IsRegular R rs) : ringKrullDim (R ⧸ ofList rs) + rs.length = ringKrullDim R` —
  RingTheory/KrullDimension/Regular.lean:210-211 (context `[CommRing R] [IsNoetherianRing R] [IsLocalRing R]`).
  `RingTheory.Sequence.IsRegular M rs` (structure) — RingTheory/Regular/RegularSequence.lean:146-148;
  `Ideal.ofList rs := span {r | r ∈ rs}` (:41); in a local ring `IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal
  [Nontrivial M] [Module.Finite R M] {rs} (h : ∀ r ∈ rs, r ∈ maximalIdeal R) : IsRegular M rs ↔ IsWeaklyRegular M rs` (:511-514).
  One-equation case: `ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors {x : R}
  (reg : x ∈ R⁰) (hx : x ∈ maximalIdeal R)` — Regular.lean:189-191 (OWNER-wrapped, GSTClassicalHodgeLocalRegularCutDimension.lean:27-33).
* L4 Order/scheme bridges: `Order.coheight a := height (α := αᵒᵈ) a` (Order/KrullDimension.lean:100);
  `coheight_strictAnti (hyx : y < x) (hfin : coheight x < ⊤) : coheight x < coheight y` (:302);
  `coheight_add_one_le (hab : b < a) : coheight a + 1 ≤ coheight b` (:306);
  `ringKrullDim_stalk_eq_coheight (x) : ringKrullDim (X.presheaf.stalk x) = coheight x`
  (AlgebraicGeometry/Properties.lean:376); `ringKrullDim_quotient_le (I)` (RingTheory/KrullDimension/Basic.lean:60);
  `IsLocalRing.maximalIdeal_height_eq_ringKrullDim` (RingTheory/Ideal/Height.lean:290).
* L5 For step (ii): `Ideal.eq_of_le_of_height_le [I.IsPrime] [I.FiniteHeight]` (RingTheory/Ideal/Height.lean:173).
* L6 Noetherian chart rings without smoothness: `Scheme.IsLocallyNoetherian (X) : Prop where component_noetherian :
  ∀ (U : X.affineOpens), IsNoetherianRing Γ(X, U)` (AlgebraicGeometry/Noetherian.lean:56-59).
* L7 Dimension of the polynomial ring: `MvPolynomial.ringKrullDim_of_isNoetherianRing [Finite ι] :
  ringKrullDim (MvPolynomial ι R) = ringKrullDim R + Nat.card ι` (RingTheory/KrullDimension/Polynomial.lean:119-120).
* L8 Route for W05's `hfin` (no single name): `IsFinite f → IsIntegralHom f` (AlgebraicGeometry/Morphisms/Finite.lean:117);
  `Ideal.height_le_height_add_of_liesOver [IsNoetherianRing S] (p) [p.IsPrime] (P) [P.IsPrime] [P.LiesOver p] :
  P.height ≤ p.height + (P.map (Quotient.mk (p.map (algebraMap R S)))).height` (KrullsHeightTheorem.lean:425-428);
  `Algebra.IsIntegral.isField_iff_isField [IsDomain S]` (RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean:632)
  makes the second summand `0`; this yields incomparability, hence strictness of the image of a chain.
  Integrality of the stalk map of a finite morphism was NOT located as a Mathlib lemma.

**Correction to the item's phrasing.** Krull's theorem bounds the HEIGHT (`≤ c`), not the coheight; the
coheight bound (`≥ n − c`) is L2 and needs the Jacobson-radical hypothesis. "A regular sequence of `c` elements
drops the dimension by `c`" is L3 and is in Mathlib.
**Not in the pinned Mathlib (searched by name and keyword):** Cohen–Macaulay, depth, grade, `IsSystemOfParameters`,
"an ideal of height `c` generated by `c` elements is generated by a regular sequence", catenary / equidimensional /
`height p + dim R/p ≤ dim R`, going-up or incomparability as lemmas, Bertini, the Krull dimension of `Proj`,
closed points of a nonempty closed set of a finite-type scheme.

**Smallest lemma to formalize** (the grade lift; it is the only new commutative algebra step 5 needs):
```lean
theorem coheight_add_of_regular_rows {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : U)
    {c p : ℕ} (hp : Order.coheight (x : X) = p) (v : Fin c → Γ(X, U))
    (hv : ∀ i, v i ∈ chartPrime hU x)
    (hreg : RingTheory.Sequence.IsRegular (Localization.AtPrime (chartPrime hU x))
      (List.ofFun fun i => algebraMap Γ(X,U) _ (v i))) :
    ringKrullDim (Localization.AtPrime (chartPrime hU x) ⧸ Ideal.span (Set.range fun i => algebraMap Γ(X,U) _ (v i)))
      = p - c := by
  have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hreg
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (chartPrime hU x) _, chartPrime_height hU x, hp] at this
  omega
```

## 6. Counter-models and the failed identity

* **Failed identity.** "`proper_simultaneous_bank` applied to `mixedBank (supportIdeal e G)` produces the
  grade-p primes on the center." **Blocking definition:** `hgrade : ∀ b, Order.coheight (x b) = p`
  (GSTNativeActualProperSimultaneousCut.lean:25). By `cut_generic_grade` every `b ∈ mixedBank (supportIdeal e G)`
  has `coheight b = c`, so `hgrade` is `c = p`, false for `c < p`. **Smallest model M1:** `V.X = P³`, `c = 2`,
  `G = (X₀, X₁)`: `C` is the line `{X₀ = X₁ = 0}`, `mixedBank = {η_L}`, `coheight η_L = 2 ≠ 3 = p`.
  **Next definition that must exist:** a grade-p bank on the center, `x : B → V.X` with
  `∀ b, coheight (x b) = p ∧ x b ∈ globalCut e G` (supplied), or the construction of §4 (D2).
* **M2 (Krull is one-sided).** `V.X = P²`, `c = 2`, `F = (X₀², X₀X₁)`: `globalCut e F = {X₀ = 0}` (script, 343
  grid points), its generic point has `coheight 1 < 2`, so `hlow` fails while Krull's `coheight ≤ 2` holds.
  `proper_family` repairs it by `F 0 + c·W` with `W` avoiding `η_{X₀=0}`.
* **M3 (pure grade does not give a smooth center).** `V.X = P³`, `c = 2`, `G = (X₀X₁, X₂)`: the cut is the
  union of the lines `{X₀ = X₂ = 0}` and `{X₁ = X₂ = 0}` (343 grid points), every point has `coheight ≥ 2`, so
  `hlow` holds; at `[0:0:0:1]` the Jacobian of `(X₀X₁, X₂)` in `(X₀, X₁, X₂)` has rank `1 < 2 = c` (script), so
  this grade-3 point is not in `C_reg` and `RegularAt` fails there.
* **M4 (the grade lift needs the regular sequence).** In `k[[x,y,z]]` the rows `(xy, xz)` generate an ideal
  with minimal primes `(x)` (height 1) and `(y, z)` (height 2): the grade is not pure and no regular sequence
  generates it. M2 is repaired by `proper_family`, M3 passes it, M4 is excluded by it (`hlow` fails on `(x)`).

## 7. Candidate Lean statements for the integrator (GLM-PROPOSED, unchecked; no file written)
```lean
namespace W09
open GSTNativeHomogeneousCutGeneration GSTNativeCodimensionCyclePresentation GSTNativeProperFamily
open GSTNativeProperCutStep GSTNativeActualNormalDimension AlgebraicGeometry MvPolynomial

/-- (3(i)) A pure codim-c center from free data.  `hnon` is W05's `globalCut_nonempty`, to be proved
as a theorem (route: `finite_from_empty_bank` + L8), never assumed as an axiom. -/
theorem exists_lowerGradeCenter (V : SmoothProjectiveComplexScheme) [Nonempty V.X] (c : ℕ) (hc : 1 ≤ c)
    (hnon : ∀ (N : ℕ) (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ), 0 < N →
      ∀ i, (G i).IsHomogeneous N → (∃ y : V.X, (c : ℕ∞) ≤ Order.coheight y) → (globalCut V.projective.immersion G).Nonempty)
    (htop : ∃ y : V.X, (c : ℕ∞) ≤ Order.coheight y) : LowerGradeCenter V c

/-- (D2) A grade-p prime on a lower-grade center, from the dimension input on the center and the
regular-row hypothesis at its points. -/
theorem exists_centerPrime_of_regular (V : SmoothProjectiveComplexScheme) {c p : ℕ} (hc1 : 1 ≤ c) (hcp : c < p)
    (G : Fin c → MvPolynomial (Fin (V.projective.n + 1)) ℂ)
    (hlow : ∀ x ∈ globalCut V.projective.immersion G, (c : ℕ∞) ≤ Order.coheight x)
    (htopC : ∃ x ∈ globalCut V.projective.immersion G, (p : ℕ∞) ≤ Order.coheight x)
    (a : MvPolynomial (Fin (V.projective.n + 1)) ℂ) (ha : a.IsHomogeneous 1) (N : ℕ)
    (hG : ∀ i, (G i).IsHomogeneous N)
    (hreg : ∀ x ∈ globalCut V.projective.immersion G, RegularAt V a ha N G hG x) :
    ∃ W : CodimensionPoint V.X p, W.1 ∈ globalCut V.projective.immersion G

/-- OPEN acquisition (item A.1-A.8 on a center): no candidate proof; stated to fix the target. -/
def CenterAcquisition (V) (H : HodgeBigradedBettiData V) (c p : ℕ) : Prop :=
  ∀ q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ,
    (∃ α : ClassicalHodgeFiber V H p, q α.val ≠ 0) → EmbeddedPrime V H c p q
end W09
```

`exists_lowerGradeCenter` is OWNER glue: `proper_family e V.structureMap ∅ c (by simp)`, `r := c`, `F := 0`,
then `hnon`. `exists_centerPrime_of_regular` is §4 (D2) steps 1-5. `CenterAcquisition` is the open part and is
NOT implied by anything in this note.
