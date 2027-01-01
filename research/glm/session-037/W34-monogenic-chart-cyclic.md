# W34 — Monogenic chart, cyclic with the identity letter; boundary grades (E.34)  (GLM session 037)

## Assignment
E.34: (1) the rank-one identity-letter law abstractly; (2) does `NativeGSTSingleFoldOrbitLaw V H p`
follow for free at a chart whose Hodge fibre is spanned by one genuine cycle class; (3) what the
owner definitions give at the boundary grades. Files: this report, `GLMProposed/GLMS37W34.lean`.

## Answer in one sentence
On a chart whose Hodge fibre `ClassicalHodgeFiber V H p` has ℚ-rank 1, the orbit law holds for
EVERY word — the identity word `[(1, diagonalRealized)]` (it exists at every chart), the empty word
`[]` (zero operator), any other — exactly when some genuine cycle `Z ∈ codimensionCycles V.X p`
has `H.cycleClass p Z ≠ 0`; that existence IS the chart Hodge statement at the chart, so nothing
is discharged "for free": at arbitrary `p` the discharge is `HODGE-STRENGTH`, and at the boundary
grades `p = 0`, `p = dim X` it is a classical theorem that enters only as G0-B/G0-C data (the
nondegeneracy `cl Z ≠ 0` is NOT implied by the spine laws — `zeroCycleClassSpine`).
Label: `ABSTRACT-LEAN-UNCHECKED` (Lean), `HODGE-STRENGTH` (discharge, general `p`),
`REDUCED` (boundary grades: to the G0 nondegeneracy input).

## Exact statements relied on (file:line, quoted)
* `GSTHodgeSingleHypothesisOrbitCore.lean:29-34`: `def NativeGSTSingleFoldOrbitLaw (V) (H) : Prop :=
  ∀ p : Nat, ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic`.
* `GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62`: structure fields `word : RealizedCorrespondenceWord V H p`,
  `word_hodge : ∀ alpha, (realizedWordPair word).cohomologyOperator alpha.1 ∈ rationalHodgeSubspace (H.hodgeBigrading p)`,
  `seedCycle : codimensionCycles V.X p`, `seed_hodge : H.cycleClass p seedCycle ∈ rationalHodgeSubspace (H.hodgeBigrading p)`.
  `:78-81` `seed C := ⟨H.cycleClass p C.seedCycle, C.seed_hodge⟩`; `:92-96` `hodgeOrbit | 0 => C.seed | n+1 => C.hodgeOperator (C.hodgeOrbit n)`;
  `:123-125` `IsKrylovCyclic C := Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`;
  `:140-147` `exists_cycle (hcyc : C.IsKrylovCyclic) (alpha) (halpha : alpha ∈ rationalHodgeSubspace …) : ∃ Z, H.cycleClass p Z = alpha`.
* `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:204-208`: `abbrev RealizedCorrespondenceWord V H p := List (WeightedRealizedCorrespondence V H p)`
  with `WeightedRealizedCorrespondence := ℚ × RealizedFiniteClosedCorrespondence V H p`; `:256-261`: `realizedWordPair | [] => CycleClassOperatorPair.zero | (q,R) :: W => add (smul q R.operatorPair) (realizedWordPair W)` — a word is a weighted SUM of letters, not a composition.
* `GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-71`: `noncomputable def diagonalRealized : RealizedFiniteClosedCorrespondence V H p where geometry := FiniteClosedCorrespondence.graphCorrespondence (ComplexSchemeEndomorphism.id V); cohomologyOperator := LinearMap.id` and `@[simp] diagonalRealized_cohomologyOperator : ….cohomologyOperator = LinearMap.id := rfl`.
* `GSTUniversalGenuineClosure.lean:116-130`: `emptyWordSeedCertificate (Z : codimensionCycles V.X p) (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace …) : RealizedCorrespondenceKrylovCertificate V H p where word := [] …`.
* `GSTClassicalHodgeGeometricCycleClassSpine.lean:64-66`: `algebraic_is_hodge : ∀ p, ∀ Z : codimensionCycles V.X p, H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)`; `:162-181` `zeroCycleClassSpine` (the zero cycle-class datum satisfies every spine law).
* `GSTHodgeProofScope.lean:14-18`: `noOrbitLawForZeroCycleClass (H) (p) (a) (ha : a ∈ rationalHodgeSubspace …) (hne : a ≠ 0) : ¬ NativeGSTSingleFoldOrbitLaw V (zeroCycleClassData H)`.
* `GSTGeometricRealizationStage2D.lean:42-46`: `codimensionCycles X p : Submodule ℚ (AlgebraicCycle X ℚ)`, `carrier := {Z | Z.support ⊆ {x : X | Order.coheight x = p}}`.
* `GSTNativeCodimensionCyclePresentation.lean`: `abbrev CodimensionPoint X p := {x : X // Order.coheight x = p}` ("the generic-point coordinate of an irreducible codimension-p subvariety"), `codimensionPointCycle X p x : codimensionCycles X p`.
* `GSTClassicalHodgeCodimensionZeroFundamentalCycle.lean:9-11` "Mathlib identifies the coheight-zero points in the specialization order with the irreducible components"; `:92-97` `codimensionZeroFundamentalCycle V : codimensionCycles V.X 0`; `:106-116` its class under ANY linear `cl` is the sum of the component point classes (a formula, no nonvanishing).
* `GSTClassicalHodgeFiberedCosmology.lean:44-48`: `abbrev ClassicalHodgeFiber V H p := rationalHodgeSubspace (H.hodgeBigrading p)`.
* `GSTProjectiveOverC.lean:75-79`: `SmoothProjectiveComplexScheme` has fields `X`, `structureMap`, `smooth`, `projective` — no dimension, no irreducibility.
* `GSTKrylovCapacityBettiBounds.lean:456-466` `rankOne_span_singleton_eq_top (b : Module.Basis (Fin (0 + 1)) ℚ M) : span ℚ {b 0} = ⊤` (owner, CI-green) — the same span law from a `Fin 1` basis; `:502-523` `rankOne_capacity` ("THE RANK-ONE FIRING", zero certificate saturates a rank-one fibre).
* `GSTCanonicalGenuineFamily.lean:244-248` (G0-C): "the map whose surjectivity onto the rational `(p,p)` classes is the Hodge conjecture; the map itself is classical and must NOT be assumed surjective here. The zero map is refuted as a G0 candidate …".

## Result
Notation: `U := ClassicalHodgeFiber V H p = ↥(rationalHodgeSubspace (H.hodgeBigrading p))` (a ℚ-vector space); `cl := H.cycleClass p`.

**Lemma 1 (rank-one span law, abstract).** For a ℚ-vector space `F` with `Module.finrank ℚ F = 1` and `z : F`:
`Submodule.span ℚ {z} = ⊤ ↔ z ≠ 0`; more generally for nonzero finite-dimensional `F`,
`finrank ℚ F = 1 ↔ ∀ z, (span ℚ {z} = ⊤ ↔ z ≠ 0)`, and `span ℚ {z} = ⊤ → finrank ℚ F ≤ 1`.
*Proof.* Take a basis `b : Basis s ℚ F` (`Module.exists_basis`); `Module.finrank_eq_card_basis` gives `Fintype.card s = 1`,
so every index equals `e.symm 0` (`Fintype.equivFinOfCardEq`); `b.sum_repr` then writes every `y` as `c y • v`,
`v := b (e.symm 0)`. If `z = c z • v ≠ 0` then `c z ≠ 0` and `y = (c y / c z) • z ∈ span ℚ {z}`. Converse: if `2 ≤ finrank`
then `exists_linearIndependent_pair_of_one_lt_finrank` gives `v` with `LinearIndependent ℚ ![v, z]`, while `v ∈ span ℚ {z}`
forces `v = c • z`, contradicting `linearIndependent_fin2`. ∎

**Finding on the "identity word" (question 2).** The owner's word type is a `List` of weighted letters whose operator pair is the
weighted SUM (`realizedWordPair`). Hence: (i) the EMPTY word `[]` exists at every chart and realises the ZERO operator pair, not the
identity — this is the owner's own `emptyWordSeedCertificate` (closure :116-130); (ii) an identity word also exists at every chart:
`[(1, diagonalRealized)]`, whose cohomology operator is `1 • LinearMap.id + 0 = LinearMap.id` (by unfolding
`realizedWordPair`/`smul`/`add`/`zero` plus `diagonalRealized_cohomologyOperator`; no repo lemma states this for the word itself — the
only identity-word theorem in the corpus, `quadricIdentityWord_fiberOperator` at `GSTWordAlgebraSupplyFactory.lean:443`, is stated
on `quadricWorld m`). Both words satisfy `word_hodge` for free: `id alpha.1 = alpha.1 ∈ U`, resp. `0 ∈ U`.

**Theorem M (monogenic discharge, word-free).** Let `(V, H, p)` be any chart (any `HodgeBigradedBettiData V`, no spine needed) and
`W : RealizedCorrespondenceWord V H p` ANY word with `word_hodge` (e.g. `[]` or `[(1, diagonalRealized)]`). Let
`Z : codimensionCycles V.X p` be genuine with `seed_hodge : cl Z ∈ U`. If `Module.finrank ℚ U = 1` and `cl Z ≠ 0`, then
`C := ⟨W, word_hodge, Z, seed_hodge⟩ : RealizedCorrespondenceKrylovCertificate V H p` satisfies `C.IsKrylovCyclic`.
If `Module.finrank ℚ U = 0`, the certificate `⟨[], _, 0, Submodule.zero_mem _⟩` is cyclic (hollow case).
*Proof.* `C.seed = ⟨cl Z, _⟩ ≠ 0` in `U` (its first component is `cl Z ≠ 0`), `C.hodgeOrbit 0 = C.seed`, so
`span ℚ (range C.hodgeOrbit) ≥ span ℚ {C.hodgeOrbit 0} = ⊤` by Lemma 1. For the identity word the orbit is constant
(`orbit_one`, `span_orbit_one`); for `[]` it is `seed, 0, 0, …` (`span_orbit_zero`); for `W` arbitrary only `hodgeOrbit 0` is used. ∎
With the spine `inp.spine V`, `seed_hodge` is free (`algebraic_is_hodge`), so the only hypothesis with content is `cl Z ≠ 0`.

**Proposition 3 (the discharge is exactly the chart Hodge statement at rank one).** If `Module.finrank ℚ U = 1`, then
`(∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ↔ (∃ Z : codimensionCycles V.X p, cl Z ≠ 0 ∧ cl Z ∈ U)`
and the right side is equivalent to `ChartHodgeStatement V H p` (`rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range cl`).
*Proof.* ⇐ is Theorem M with `W := []`. ⇒: pick `alpha ∈ U` nonzero (rank 1), `C.exists_cycle hcyc alpha alpha.2` gives `Z` with
`cl Z = alpha`. For the chart statement: a one-dimensional `U` is `ℚ • alpha`, contained in `range cl` iff some `cl Z` is a nonzero
member of `U`. ∎  Hence `HODGE-STRENGTH`: the orbit law at a nonzero rank-one chart is the chart Hodge statement there (F1: equivalent
to the acceptance target). "Monogenic" discharges the WORD obligation only; the SEED obligation is untouched.

**Corollary 4 (degenerate record, abstract).** A zero seed is never cyclic on a nontrivial fibre, for ANY word
(`not_cyclic_zero_seed`: the orbit is identically `0`, span `= ⊥ ≠ ⊤`). This is the abstract content of the owner's
`noOrbitLawForZeroCycleClass`. The zero letter has a cyclic seed only on fibres of rank ≤ 1 (`not_cyclic_zero_op`: none for rank ≥ 2;
for rank 1 every nonzero seed works, by Theorem M). So the zero cycle-class record fails the orbit law at every chart with
nonzero Hodge fibre, although it satisfies every spine law — the spine does not see `cl Z ≠ 0`.

**Boundary grades (question 3).** `codimensionCycles V.X p` is spanned by the unit cycles `codimensionPointCycle V.X p x` at points of
`Order.coheight x = p`. In Mathlib's specialization order `Order.coheight x = 0 ↔ IsMax x` (`GSTClassicalHodgeProperCutCodimensionOne.lean:86-87`)
and the coheight-zero points are the generic points of the irreducible components (owner, CodimZero :9-11); so coheight = codimension and
the name is correct: closed points have coheight `dim O_{X,x} = dim X` and lie in `codimensionCycles V.X (dim X)`, NOT in weight 0.
* `p = 0`: seeds are the component cycles; `codimensionZeroFundamentalCycle V ∈ codimensionCycles V.X 0` is owner-proved (:92-104), its class
  is `∑` component point classes (:106-116). Theorem M applies iff `rationalHodgeSubspace (H.hodgeBigrading 0)` has rank 1 and
  `cl (codimensionZeroFundamentalCycle V) ≠ 0`. Classically (connected `X`): `H⁰(X,ℚ) = ℚ`, `cl₀([X]) = 1` — both are G0-B/G0-C content.
* `p = dim X`: seeds are `codimensionPointCycle V.X (dim X) x` at points of coheight `dim X` — classically the closed points; the owner has
  NO lemma giving `coheight x = dim X` for a closed point of a general `V.X` (only `lineClosedPointAt_coheight`,
  `GSTFiniteLinePointAlgebra.lean:1209`, on a constructed line). Theorem M applies iff the weight-`2 dim X` fibre has rank 1 (classically
  `H^{2n}(X,ℚ) ∩ F^n = ℚ·[X]`, the fundamental class) and some point cycle has nonzero class (classically `[pt] ↦ [X]` under Poincaré
  duality). Both G0-B/G0-C content; the required cycle is a POINT cycle at weight `n`, not at weight `0`.
* No other grade is touched. If a fibre has rank 0 the law holds trivially and hollowly.
* Discharged statement, with quantifiers: `∀ inp : ClassicalG0Inputs, ∀ V, ∀ p, (Module.finrank ℚ (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) = 1) → (∃ Z : codimensionCycles V.X p, (canonicalGenuineFamilyOf inp V).cycleClass p Z ≠ 0) → ∃ C : RealizedCorrespondenceKrylovCertificate V _ p, C.IsKrylovCyclic` — the second premise is exactly `ChartHodgeStatement` at that chart (Proposition 3), and at `p ∈ {0, dim X}` it is a theorem of classical topology that the record does NOT supply (F5; the zero record satisfies the spine with `cl = 0`).

## Lean file
`GLMProposed/GLMS37W34.lean` — `import Mathlib` only. Label: `ABSTRACT-LEAN-UNCHECKED` (never compiled; `#print axioms` on every theorem).
`cyclic_of_rank_one`, `rank_one_iff_span_singleton`, `cyclic_iff_ne_zero_of_rank_one` (identity-letter orbit form of (1)),
`finrank_le_one_of_span_singleton_eq_top`, `eq_zero_of_finrank_eq_zero`, `orbit`, `orbit_succ`, `orbit_one`, `orbit_zero`,
`span_orbit_of_mem_line`, `span_orbit_one`, `span_orbit_zero`, `not_cyclic_zero_op`, `not_cyclic_zero_seed`.
Identifiers: each occurs in a repo `.lean` file — `Module.exists_basis` (2 files), `Module.Finite.finite_basis` (1), `Fintype.ofFinite` (18),
`Fintype.equivFinOfCardEq` (3), `Module.finrank_eq_card_basis` (12), `Fintype.card_eq_zero_iff` (1), `Submodule.eq_top_iff'` (11),
`Submodule.mem_span_singleton` (19), `Submodule.span_le` (152), `Set.range_subset_iff` (18), `Submodule.mem_top` (83),
`Module.nontrivial_of_finrank_pos`, `exists_linearIndependent_pair_of_one_lt_finrank`, `linearIndependent_fin2`
(`GSTNativeComplexAxisContact.lean:77-81`, the idiom is copied verbatim with ℝ → ℚ), `Module.End.one_apply` (15), `Finset.sum_smul` (33).
Compile-risk points: the `Set`-indexed basis instance chain (`Finite s` → `Fintype s`); the pair order `![v, z]` inside
`linearIndependent_fin2`; `rw [← hcz]` motive in `cyclic_of_rank_one`; `le_bot_iff`/`Submodule.mem_bot.mp` (iff form) in `not_cyclic_zero_seed`.

## Places that supply the wanted cycle under another name
* `GSTClassicalHodgeCodimensionZeroFundamentalCycle.lean:92-116` — supplies the genuine weight-0 cycle `codimensionZeroFundamentalCycle V`
  and a formula for its class; supplies NO nonvanishing of the class.
* `GSTUniversalGenuineClosure.lean:116-130` — supplies the certificate SHELL (zero word, `word_hodge` free) for any Hodge genuine seed; the seed is an argument.
* `GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:62-71` — supplies the identity letter `diagonalRealized` at every chart (so an identity word exists); no seed.
* `GSTKrylovCapacityBettiBounds.lean:502-523` — the owner's rank-one capacity firing (zero certificate, `Fin 1` basis assumed); same rank-one locus, capacity gate instead of `IsKrylovCyclic`.
* `GSTWordAlgebraSupplyFactory.lean:443` — identity word on the quadric chart only (constructed variety).
* No module supplies, for a general `V`, a point of coheight `dim X` or a nonzero value of `cycleClass`.

## Slice audit (if a slice is assigned)
None assigned.

## Repair notes (if a repair was assigned)
None assigned.

## What remains
1. The surviving seed obligation at every rank-one chart: `∀ V p, Module.finrank ℚ (ClassicalHodgeFiber V H p) = 1 → ∃ Z : codimensionCycles V.X p, H.cycleClass p Z ≠ 0` — equivalent to the chart Hodge statement there (Proposition 3); `OPEN` in general (`HODGE-STRENGTH`), classical at `p = 0` and `p = dim X` but unformalised (needs G0-B rank of the fibre, G0-C nonvanishing).
2. Nondegeneracy of G0-C is not derivable from `GeometricCycleClassSpine` (`zeroCycleClassSpine`); a hypothesis `∀ V, (inp.cycleClass (codimensionZeroFundamentalCycle V) ≠ 0)`-type clause must be ADDED to the record to make even the boundary grades discharge — `OPEN` as a record design point.
3. The repo-typed theorem (Theorem M with `RealizedCorrespondenceKrylovCertificate`) was not written (Mathlib-only file required here); it is a short assembly of `cyclic_of_rank_one` with `emptyWordSeedCertificate` — `LEAN-UNCHECKED`-candidate for a repo-typed worker.
4. The word-side is fully discharged at rank one: for `W := [(1, diagonalRealized)]`, `realizedWordPair W` has identity cohomology operator (by `rfl`-level unfolding) — not yet a repo lemma; `LEAN-UNCHECKED`-candidate.
