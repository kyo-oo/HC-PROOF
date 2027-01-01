# W33 — Live seeds and empty fibres (GLM session 037)

## Assignment
E.33: at a chart `(V, H, p)`, decide when `NativeGSTSingleFoldOrbitLaw V H p` holds for free (empty
fibre) and what a cyclic orbit needs when the fibre is nonzero (live seed); state/prove the abstract
lemmas in `GLMProposed/GLMS37W33.lean` and the owner-typed trivial-fibre lemma on paper.

## Answer in one sentence
At a chart whose rational Hodge fibre is `⊥` the orbit law holds for free (every certificate is
cyclic, and one always exists: the empty word with the zero seed), but no chart has a provably
trivial fibre from the owner definitions alone — `p > dim X` does NOT give it, because the owner's
`RationalSingularCohomology` is the genuine singular cohomology of an arbitrary `TopCat` merely
equipotent with `V(ℂ)` — while at a nonzero fibre the orbit law is equivalent to
"range cl ≠ ⊥ ∧ some certificate is cyclic" and fails for the zero cycle-class record.
Labels: abstract lemmas `ABSTRACT-LEAN-UNCHECKED`; chart equivalence `REDUCED` (to a pure
linear-algebra identity, proved abstractly); "p > dim X ⇒ fibre trivial" `OBSTRUCTED` (paper
witness, not Lean-checked); orbit law at nonzero fibres `HODGE-STRENGTH` / `OPEN`.

## Exact statements relied on (file:line, quoted)
* `GSTClassicalHodgeFiberedCosmology.lean:44-48` — `abbrev ClassicalHodgeFiber (V) (H) (p : Nat) :=
  rationalHodgeSubspace (H.hodgeBigrading p)`.
* `GSTGeometricRealizationStage2G.lean:103-109` — `noncomputable def rationalHodgeSubspace ...
  (D : HodgeBigrading VQ (2 * p)) : Submodule ℚ VQ := ((D.ppComponent).restrictScalars ℚ).comap
  (complexificationMapQ VQ)`; `:77-85` — `structure HodgeBigrading VQ n where component :
  Fin (n + 1) → Submodule ℂ (Complexification VQ); independent : iSupIndep component;
  spans : (⨆ a, component a) = ⊤`.
* `GSTGeometricRealizationStage2F.lean:60-63` — `structure AnalytificationData (V) where
  space : TopCat; pointsEquiv : ComplexPoint V ≃ space` (an `Equiv`, no topology relation);
  `:51-53` — `abbrev ComplexPoint (V) := { f : complexBase ⟶ V.X // f ≫ V.structureMap = 𝟙 complexBase }`;
  `:86-99` — `-- The n-th rational singular cohomology object of the analytification. This is
  computed as homology of the singular cochain complex, not supplied as an arbitrary vector space.`
  `noncomputable def rationalSingularCohomologyObj (A) (n : Nat) : ModuleCat ℚ :=
  (rationalSingularCochains A).homology n`; `abbrev RationalSingularCohomology (A) (n) : Type :=
  rationalSingularCohomologyObj A n`.
* `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62` (certificate: `word`,
  `word_hodge`, `seedCycle`, `seed_hodge`), `:78-81` (`seed := ⟨H.cycleClass p C.seedCycle,
  C.seed_hodge⟩`), `:92-96` (`hodgeOrbit 0 = C.seed`, `hodgeOrbit (n+1) = C.hodgeOperator ...`),
  `:123-125` (`IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`).
* `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:204-208` — `abbrev
  RealizedCorrespondenceWord V H p := List (WeightedRealizedCorrespondence V H p)`;
  `:256-258` — `realizedWordPair ... | [] => CycleClassOperatorPair.zero`.
* `GSTClassicalHodgeGeometricCycleClassSpine.lean:162-166` — `zeroCycleClassSpine`:
  `algebraic_is_hodge := by intro p Z; exact Submodule.zero_mem _` (BRIEF F4).
* BRIEF F2: `GSTHodgeProofSpine.lean:22-26` — cyclic certificate ⇒ every Hodge class is a
  rational combination of genuine cycle classes.

## Result
### (a) Empty fibre — abstract lemma [`ABSTRACT-LEAN-UNCHECKED`, `cyclic_of_trivial_fiber`]
**Lemma.** For every ℚ-module `M` with `Subsingleton M` (equivalently `(⊤ : Submodule ℚ M) = ⊥`,
by `subsingleton_of_top_eq_bot`) and every `orbit : ℕ → M`:
`Submodule.span ℚ (Set.range orbit) = ⊤`.
Proof (3 lines): `Submodule.eq_top_iff'` reduces to `∀ x, x ∈ span`; `x = orbit 0` by
`Subsingleton.elim`; `orbit 0 ∈ span` by `Submodule.subset_span (Set.mem_range_self 0)`. ∎

### Lemma T — owner-typed form (paper; repo-typed, NOT formalised here)
**Statement.** For all `V : SmoothProjectiveComplexScheme`, `H : HodgeBigradedBettiData V`, `p : ℕ`
with `h : rationalHodgeSubspace (H.hodgeBigrading p) = ⊥`: there is
`C : RealizedCorrespondenceKrylovCertificate V H p` with `C.IsKrylovCyclic`; in fact EVERY such `C`
is cyclic.
Proof. `ClassicalHodgeFiber V H p = ↥(rationalHodgeSubspace (H.hodgeBigrading p))` is a subsingleton:
`⟨x, hx⟩ = ⟨y, hy⟩` because `h` turns `hx`, `hy` into `x = 0 = y` (`Submodule.mem_bot`). Apply the
abstract lemma to `C.hodgeOrbit : ℕ → ClassicalHodgeFiber V H p`. Existence: `[]` is a word (a
`List`), `realizedWordPair [] = CycleClassOperatorPair.zero`, and both Hodge fields hold because
every element lies in `⊥`; take `seedCycle := 0`. ∎
Hence `NativeGSTSingleFoldOrbitLaw V H p` holds at every chart with trivial fibre — the orbit law
costs nothing there.

### When is the fibre trivial? Is `p > dim X` a free discharge? [`OBSTRUCTED`, paper witness]
`rationalHodgeSubspace D = ⊥` iff no nonzero rational `α` has `1 ⊗ α ∈ D.ppComponent`; it is `⊤`
whenever `D.ppComponent = ⊤`. Two facts about the owner definitions:
1. `RationalSingularCohomology A n` is **never** defined as 0 beyond a dimension: it is the
   homology of the ℚ-linear dual of Mathlib's singular chain complex of `A.space` (`Stage2F:86-99`).
2. `A.space` is an arbitrary `TopCat` with `pointsEquiv : ComplexPoint V ≃ space` — a bare
   `Equiv` of types (`Stage2F:60-63`). Nothing relates the topology of `space` to `X`.
3. **Witness (paper).** `V` a smooth projective curve (so `|ComplexPoint V| = 𝔠`); `space := S² × S²
   × ℝ²` (cardinality `𝔠`), any bijection as `pointsEquiv`; `hodgeBigrading p` with
   `component (ppIndex p) := ⊤` and all other components `⊥` (a legal `HodgeBigrading`: the
   independence and spanning fields hold); `cycleClass := 0`. Then
   `RationalSingularCohomology A 4 ≅ H⁴(S² × S²; ℚ) ≠ 0`, and `rationalHodgeSubspace (H.hodgeBigrading 2)
   = comap (1 ⊗ ·) ⊤ = ⊤ ≠ ⊥`: the fibre at `p = 2 > 1 = dim V` is NONZERO.
4. Also (free, from `spans`): the weight-0 fibre is `rationalHodgeSubspace (H.hodgeBigrading 0) = ⊤`,
   i.e. all of `H⁰`; it is trivial iff `H⁰ = 0`.

**Conclusion.** "p > dim X ⇒ fibre trivial" is FALSE for `HodgeBigradedBettiData V` as the owner
defines it, not merely unproved; no boundary grade is discharged in Lean from the definitions.
For a GENUINE analytification it is true classically (`H^{2p}(X(ℂ);ℚ) = 0` for `2p > 2 dim X`), but
that needs (i) a homeomorphism datum `space ≃ₜ X(ℂ)^an`, which `AnalytificationData` does not
carry, and (ii) a singular-cohomology vanishing theorem above the covering dimension, absent from
Mathlib v4.33.0-rc2 (BRIEF F5; no vanishing lemma for `RationalSingularCohomology` occurs in the
repo — grep). So the analytification datum is exactly what is missing.

### (b) Live seed at a nonzero fibre [`ABSTRACT-LEAN-UNCHECKED`]
Setting: `F` a ℚ-space (weight-`2p` cohomology), `U : Submodule ℚ F` the fibre, `C` a ℚ-space
(genuine cycles), `cl : C →ₗ[ℚ] F`. `Cert U cl := ⟨word : Module.End ℚ F, word_hodge : ∀ x ∈ U, word x ∈ U,
seedCycle : C, seed_hodge : cl seedCycle ∈ U⟩`; `orbit X n := (X.word ^ n) (cl X.seedCycle)`
(`orbit_zero`, `orbit_succ` reproduce the owner's recursion); `IsCyclic X := span ℚ (range (orbit X)) = U`;
`span_coe_eq_top_iff`: for `v : ℕ → ↥U`, `span ℚ (range fun n => (v n : F)) = U ↔ span ℚ (range v) = ⊤`,
so `IsCyclic` is the owner's `IsKrylovCyclic`.
* `range_eq_bot_iff`: `LinearMap.range cl = ⊥ ↔ ∀ c : C, cl c = 0`.
* `no_live_seed_of_zero_range`: `range cl = ⊥ → ∀ c : C, cl c = 0` — every certificate's seed is `0`.
* `orbit_eq_zero_of_zero_seed`: `cl X.seedCycle = 0 → ∀ n, orbit X n = 0`;
  `zero_range_orbit_eq_singleton_zero`: `range cl = ⊥ → Set.range (orbit X) = {0}`.
* `cyclic_iff_of_nonempty_fiber`: `cl X.seedCycle = 0 → (IsCyclic X ↔ U = ⊥)`; hence
  `not_cyclic_of_zero_seed`: `U ≠ ⊥ → ¬ IsCyclic X`.
* `seed_ne_zero_of_cyclic` / `liveSeed_of_cyclic`: `U ≠ ⊥ → IsCyclic X → cl X.seedCycle ≠ 0` and
  `∃ c, cl c ∈ U ∧ cl c ≠ 0`. A cyclic orbit from a genuine seed needs a LIVE seed.
* `liveSeed_iff_range_ne_bot`: if `∀ c, cl c ∈ U` (cl restricted to Hodge classes) then
  `(∃ c, cl c ∈ U ∧ cl c ≠ 0) ↔ LinearMap.range cl ≠ ⊥`. (Without that hypothesis the exact
  statement is `∃ c, cl c ∈ U ∧ cl c ≠ 0 ↔ range cl ⊓ U ≠ ⊥`; "live seed ⟺ range ≠ ⊥" needs the
  restriction, which the owner's `cycleClass` does not have.)
* `orbitLaw_iff` (trichotomy): `(∃ X : Cert U cl, IsCyclic X) ↔ U = ⊥ ∨ (range cl ≠ ⊥ ∧ ∃ X, IsCyclic X)`.
* `orbitLaw_iff_of_zero_range`: `range cl = ⊥ → ((∃ X, IsCyclic X) ↔ U = ⊥)`.
All proofs are inductions on `n` plus `Submodule.span_le`, `Submodule.mem_bot`, `Submodule.eq_bot_iff`,
`Submodule.map_span`, `map_zero`; no Hodge-theoretic input.
Owner-typed reading (paper): for every `(V, H, p)` with `H.cycleClass p = 0` (the zero record,
BRIEF F4) and `rationalHodgeSubspace (H.hodgeBigrading p) ≠ ⊥`, `¬ ∃ C, C.IsKrylovCyclic`; with
fact 4 above, the zero record fails already at `p = 0` whenever `H⁰(A.space; ℚ) ≠ 0`. At a
nonzero fibre the orbit law implies `rationalHodgeSubspace (H.hodgeBigrading p) ≤ range (H.cycleClass p)`
(BRIEF F2): `HODGE-STRENGTH`.

## Lean file
`GLMProposed/GLMS37W33.lean` — `import Mathlib` only. Theorems: `cyclic_of_trivial_fiber`,
`subsingleton_of_top_eq_bot`, `cyclic_of_top_eq_bot`, `span_coe_eq_top_iff`, `orbit_zero`,
`orbit_succ`, `orbit_eq_zero_of_zero_seed`, `span_eq_bot_of_orbit_zero`,
`cyclic_iff_of_nonempty_fiber`, `not_cyclic_of_zero_seed`, `range_eq_bot_iff`,
`no_live_seed_of_zero_range`, `zero_range_orbit_eq_singleton_zero`, `seed_ne_zero_of_cyclic`,
`liveSeed_of_cyclic`, `liveSeed_iff_range_ne_bot`, `isCyclic_zeroCert_of_eq_bot`,
`orbitLaw_of_eq_bot`, `orbitLaw_iff_of_zero_range`, `orbitLaw_iff` (20 `#print axioms`).
Label: `ABSTRACT-LEAN-UNCHECKED`. Every Mathlib name used occurs in an owner `.lean` file except
`Set.mem_image` (core Mathlib) — verified by grep: `Submodule.eq_top_iff'`, `eq_bot_iff`, `mem_bot`,
`mem_top`, `map_span` (with `Set.range_comp`), `mem_map`, `map_top`, `range_subtype`,
`subtype_apply`, `span_le`, `subset_span`, `Set.range_subset_iff`, `Set.mem_range`,
`Set.mem_singleton_iff`, `LinearMap.mem_range`, `LinearMap.zero_apply`, `pow_succ'`,
`Module.End.mul_apply/one_apply`, `Subsingleton.elim`, `by_cases`, `Classical.byContradiction`.
`LinearMap.range_eq_bot` (0 owner files) was deliberately replaced by `range_eq_bot_iff`, reproved
from `LinearMap.mem_range` + `Submodule.mem_bot`.

## Places that supply the wanted cycle under another name
* `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:256-258` — the empty word `[]` gives
  `realizedWordPair [] = CycleClassOperatorPair.zero`: together with `seedCycle := 0` this is the
  certificate that discharges the orbit law at every TRIVIAL-fibre chart (no cycle needed).
* Nonzero fibres: none found. The orbit law there needs a live seed, hence `range cl ≠ ⊥`.

## Slice audit (if a slice is assigned)
Not assigned.

## Repair notes (if a repair was assigned)
Not assigned.

## What remains
1. CI for `GLMProposed/GLMS37W33.lean` (job `verify-glm-proposed-mathlib`); highest compile risk in
   `span_coe_eq_top_iff` (`Set.mem_image`/`Submodule.map_span` bookkeeping) and the `show`-lines of
   `zeroCert`.
2. Boundary grades are NOT discharged in Lean. The literal statement
   `∀ V H p, V.X.dim < p → rationalHodgeSubspace (H.hodgeBigrading p) = ⊥` is false (witness above).
   The surviving, true statement is: under the explicit analytification hypothesis
   `hA : ∀ V p, 2 * dim V.X < 2 * p → Subsingleton (RationalSingularCohomology (H.analytification) (2 * p))`
   (which for a genuine analytification is the classical vanishing of singular cohomology above the
   real dimension — unformalised), one gets `rationalHodgeSubspace (H.hodgeBigrading p) = ⊥`
   (submodule of a trivial module) and then, by Lemma T, `NativeGSTSingleFoldOrbitLaw V H p`.
   The `hA` premise is a real topological input, not a consequence of `ClassicalG0Inputs`.
3. Nonzero fibres: `∀ V p, rationalHodgeSubspace (H.hodgeBigrading p) ≠ ⊥ → ∃ C, C.IsKrylovCyclic`
   — `HODGE-STRENGTH` by BRIEF F2, `OPEN`; the abstract trichotomy shows it is the whole content
   of the target at those charts.
4. Repo-typed refutation of the zero record (for W08/W52/W62): it suffices to exhibit a record `inp₀`
   with `inp₀.cycleClass = 0` and a `V₀` with `¬ Subsingleton (RationalSingularCohomology
   (inp₀.analytification V₀) 0)`; then the `p = 0` fibre is `⊤ ≠ ⊥` and the orbit law fails.
