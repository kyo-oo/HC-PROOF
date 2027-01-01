# W26 — D.26: "Prove its signed anti-restriction survives closure"  (GLM session 037)

## Assignment
Task D.26 (abstract content): a signed reading (detector) defined on a submodule must extend to the
closure of that submodule. Files read: `GSTClassicalHodge{LocalCyclicCriterion,CycleOperatorNaturality,
ConstructiveCyclicLanding,FiniteSupportArsenalConjugation}.lean`, owner call shapes for the Mathlib
lemmas used; written: `GLMProposed/GLMS37W26.lean`.

## Answer in one sentence
Over ℚ-vector spaces the "closure" of a bank is its span, and the anti-restriction law is pure
linear algebra: a signed reading on a linearly independent bank ALWAYS extends to a linear detector on
the whole space, a signed reading on any bank extends iff it already extends to the span of the bank,
and on a dependent bank it fails to extend exactly on readings that are nonzero on a relation.
Label: `REDUCED` (abstract half `ABSTRACT-LEAN-UNCHECKED`); the geometric half is `HODGE-STRENGTH`.

## Interpretation (and how the repo uses the phrase)
* Interpretation adopted: "signed reading" = a function `w : F → ℚ` on a bank `s : Finset F` of
  classes (its values on `s` are the signed coefficients); "restriction" = `q ↦ q|ₛ` for a linear
  detector `q : F →ₗ[ℚ] ℚ`; "anti-restriction" = an extension of `w` to a linear detector; "closure"
  = `Submodule.span ℚ (Set.range …)` (no topology over ℚ).
* The repo does NOT use the phrase this way. `grep -i "anti-?restriction|antiRestriction"` over all
  `*.lean` returns nothing; over `research/**/*.md` exactly one hit, DOT's
  `research/proof-assembly/gst-auto-runs/2027-01-01-0923-ist.md:101`: "actual normalization
  anti-restriction, rather than splitting f, as alternative acquisition" — a GEOMETRIC pushforward
  along a non-split normalization (row `j_+* − j_-*` on cycles), not an extension law for functionals.
* "signed" near restriction/reading/detector in `research/proof-assembly/*.md` always means signed
  rational combinations of cycles or signed pairings (e.g. `gst-s-construction-field.md:21`,
  `owner-prime-jet/proof.md:56`), never a signed extension problem.
* Nearest typed object: `CyclicSeed` (`GSTClassicalHodgeCycleOperatorNaturality.lean:167-177`):
  `coefficient : ι → ℚ` with `coefficient_ne_zero` IS a nowhere-zero signed reading on the bank of
  selected basis directions, and `class_eq` says a genuine cycle realises that signed combination.

## Exact statements relied on (file:line, quoted)
* `GSTQuantaFluxResidualOrder.lean:69-71`: `obtain ⟨ell, hext⟩ := LinearMap.exists_extend q` /
  `LinearMap.congr_fun hext x : ell x.val = q x` (conclusion is a `LinearMap` equality).
* `GSTClassicalHodgeCanonicalAmbientArsenal.lean:65,73-75`: `Classical.choose (LinearMap.exists_extend …)`,
  `LinearMap.congr_fun h alpha`.
* `GSTHodgeOrbitFrontier.lean:463,480`: `b.constr ℚ (fun i => …)`, `simp only [T, Module.Basis.constr_basis]`.
* `GSTKrylovCapacityBettiBounds.lean:151`: `obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem`.
* `GSTRecycledCycleBirth.lean:207`: `rw [Fintype.linearIndependent_iff (R := ℚ)]`.
* Docs (mathlib4_docs, `Mathlib/LinearAlgebra/Basis/Basic.html`): `Module.Basis.mk (hli : LinearIndependent R v)
  (hsp : ⊤ ≤ Submodule.span R (Set.range v)) : Basis ι R M`; `Module.Basis.mk_apply hli hsp i : Basis.mk hli hsp i = v i`.
* `GSTClassicalHodgeCycleOperatorNaturality.lean:227-233` `selected_basis_has_native_cycles (S) (seed : CyclicSeed S) :
  ∀ i, ∃ Z : codimensionCycles V.X p, H.cycleClass p Z = (classicalHodgeBasis V H p (S.basisIndex i)).1`.

## Result
Setting: `F` a ℚ-vector space, `s : Finset F` a bank, `w : F → ℚ` a signed reading,
`SignedReadingExtends s w := ∃ q : F →ₗ[ℚ] ℚ, ∀ x ∈ s, q x = w x`.

1. (a1) `extends_of_functional`: the restriction of a linear detector extends (take the detector).
   `extends_of_subset`: extendability is inherited by sub-banks.
2. THE SURVIVAL LAW `signed_reading_extends_iff_linear_on_span`:
   `SignedReadingExtends s w ↔ ∃ f : span ℚ (range (fun x : ↥s => x)) →ₗ[ℚ] ℚ, ∀ x : ↥s, f x = w x`.
   Proof: `→` compose with `Submodule.subtype`; `←` is `LinearMap.exists_extend` (Hahn–Banach over a
   division ring, via Zorn — needs NO finiteness). This is literally "the anti-restriction, once on the
   closure, survives to the whole space".
3. (a2) `extends_of_linearIndependent`: if `LinearIndependent ℚ (fun x : ↥s => (x : F))` then every
   `w` extends. Proof: the bank is a basis of its span (`Module.Basis.mk` from
   `linearIndependent_bankInSpan` + `span_bankInSpan`, both proved by hand from
   `Fintype.linearIndependent_iff` and `mem_span_range_iff_exists_fun`), the reading defines a linear
   functional there by `Module.Basis.constr` (it reads `w x` on the bank by `constr_basis`/`mk_apply`),
   and `exists_extend` carries it to `F`.
4. (a3) `no_extension_of_relation`: if `∑ x ∈ s, a x • x = 0` and `∑ x ∈ s, a x * w x ≠ 0`, no linear
   detector restricts to `w` (a detector reads `0 = q (∑ a x • x) = ∑ a x * w x`). Contrapositive with
   (a2): `consistent_of_linearIndependent` — on an independent bank every reading reads 0 on every relation.
5. The general "iff" (a2 ∧ a3 combined): `w` extends iff it reads 0 on every relation of the bank.
   The `→` half is 4; the `←` half (well-definedness of the functional on the span from consistency) is
   NOT in the Lean file — it needs the quotient/factorisation construction; `OPEN` as Lean, elementary as maths.

Why the sign is the whole content. In the repo the detectors are not arbitrary functionals but the
Lagrange projectors `Pᵢ(T)` of a spectral operator: `Pᵢ (basisⱼ) = δᵢⱼ`, i.e. the anti-restriction of the
Kronecker reading. 3 says such functionals on the span exist for ANY independent bank with NO spectral
hypothesis; `eigenvalue_injective` (`CycleOperatorNaturality.lean:110`) only buys that they are polynomials
in `T`, and `cycleClass_natural` (`:59-61`) only buys that they descend to cycles. So the linear-algebra
half of D.26 is free; the geometric half is the seed.

## Lean file
`GLMProposed/GLMS37W26.lean` (140 lines, `import Mathlib` only, no repo imports). Theorems:
`extends_of_functional`, `extends_of_subset`, `bankInSpan_coe`, `span_bankInSpan`,
`linearIndependent_bankInSpan`, `extends_of_linearIndependent`, `no_extension_of_relation`,
`signed_reading_extends_iff_linear_on_span`, `consistent_of_linearIndependent`; `#print axioms` for each
(expected: `Classical.choice` only where `classical`/`exists_extend` is used). Label: ABSTRACT-LEAN-UNCHECKED.
Identifiers NOT grepped in owner files (standard Mathlib, listed for the CI repairer): `Submodule.subtype_apply`,
`Submodule.coe_injective`, `Submodule.eq_top_iff`, `Module.Basis.mk`, `Module.Basis.mk_apply` (the last two
docs-checked). Fallback: `linearIndependent_span` (docs, same page as `LinearIndependent.codRestrict`) replaces
`linearIndependent_bankInSpan` in one line.

## Places that supply the wanted cycle under another name
* `GSTClassicalHodgeCycleOperatorNaturality.lean:227-233,244-257` — `selected_basis_has_native_cycles` /
  `finite_hodge_family_from_one_seed`: supplies `∃ Z, H.cycleClass p Z = basisᵢ` FROM a `SpectralCycleOperator`
  (operator on native cycles with a commuting `cycleClass` square, distinct rational eigenvalues) AND a
  `CyclicSeed` (a genuine cycle with class `= ∑ cᵢ • basisᵢ`, all `cᵢ ≠ 0`). The seed is a cycle for a
  prescribed nonzero Hodge class: circular for arbitrary `X`.
* `GSTClassicalHodgeConstructiveCyclicLanding.lean:106-112,166-177` — `exists_native_cycle`,
  `constructive_cyclic_landing_crown`: `∃ Z, cycleClass p Z = α` from `hlocal : ∀ p α, Nonempty (LocalCycleSpectralRealization …)`,
  whose field `seed : spectral.CyclicSeed` (`:60`) is that same hypothesis.
* `GSTClassicalHodgeLocalCyclicCriterion.lean:133-136,191-205` — `seed_mem_atomic`: the sum of the live
  basis classes lies in `pointCycleClassSpan p (H.cycleClass p)`; again assumed.
* No module of S26 concludes a seed, a `SpectralCycleOperator` or a `LocalCycleSpectralRealization`
  (grep of all conclusion lines: none). Nothing supplies the cycle for arbitrary `V`.

## Status of D.26 and Hodge strength
`REDUCED`. Signed anti-restriction survives closure unconditionally on the algebraic side (items 2–4).
On the geometric side "choosing the bank and the seed for a prescribed class" is
`HODGE-STRENGTH`: if for every `α : ClassicalHodgeFiber V H p` one exhibits a `LocalCycleSpectralRealization V H p α`,
then `exists_native_cycle` gives `∃ Z : codimensionCycles V.X p, H.cycleClass p Z = α` for every `α`, hence
`rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)` = `ChartHodgeStatement V H p`
(and every detector `q` with `q α ≠ 0` reads `q (cycleClass p Z) = q α ≠ 0`, the F1 acceptance target).
The seed alone (its `class_eq`, coefficients ≠ 0) already realises the nonzero Hodge class `∑ cᵢ • basisᵢ`.
Neither direction of my Lean theorems produces a cycle: the bank is supplied.

## Slice audit (S26, 8 modules, 1791 lines; all 8 contain 0 `sorry/admit/native_decide/axiom/opaque`)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---:|---|---|---|
| GSTClassicalHodgeLocalCyclicCriterion | 275 | Hodge ⇔ support certificates; local cyclic realizations on the finite support of a class (`:124-136`, `:241`) | conditionally (F2-type), `:191-205` | `hlocal : ∀ p α, Nonempty (LocalCyclicRealization …)`; its `seed_mem_atomic` (`:133-136`) is a genuine cycle for a prescribed Hodge class — HODGE-STRENGTH; `spectral` operator assumed |
| GSTClassicalHodgePrimitiveArsenalIrreducibility | 160 | algebra: a nonzero subspace invariant under 3 primitive operators is everything (`:116-150`) | no (invariant-subspace algebra, no cycles) | abstract `S`, no geometry; `set_option maxHeartbeats 30000000`, `maxRecDepth 1000000` (owner file) |
| GSTClassicalHodgeCycleOperatorNaturality | 276 | commuting square cycles↔cohomology; Lagrange extraction of basis cycles (`:50-61`, `:227-257`) | conditionally: `∃ Z, cycleClass p Z = basisᵢ` | assumes `SpectralCycleOperator` (operator ON native cycles, `eigenvalue_injective`) and `CyclicSeed` (`:167-177`) — neither constructed; seed is a cycle for a Hodge class |
| GSTClassicalHodgeLiveSheetIntertwining | 231 | live support index ↔ GST sheet index; nonzero diagonal atom; projector is a polynomial (`:117-199`) | no (index bookkeeping) | finite-window statements only; no cycle, no detector on cycles |
| GSTClassicalHodgePrimitiveArsenalRationalization | 223 | identifies finite primitive operators with rationalized world operators (`:124,156,193`) | no | coordinate identification; `maxHeartbeats 30000000` |
| GSTClassicalHodgeConstructiveCyclicLanding | 205 | local spectral operator + cyclic seed ⇒ native cycle with class `= α` (`:106-112`, `:166-177`) | conditionally: `∃ Z, cycleClass p Z = α` | `hlocal` (`:169`) contains `seed : spectral.CyclicSeed` (`:60`) — the Hodge-class cycle is assumed, then point presentation follows |
| GSTClassicalHodgeFiniteSupportArsenalConjugation | 194 | matrix units on the live support are conjugates of finite-window units; Lefschetz tomography detects `α ≠ 0` (`:152-190`) | no | `live_support_tomography_nonzero` is a cohomological moment of `α`, not a reading `q (cycleClass Z)`; no cycle |
| GSTClassicalHodgeIntegralLefschetzTransport | 227 | exact central-binomial Lefschetz coefficients on sheet atoms; wrong-time vanishing; Poincaré reflection (`:58-149`) | no | integral sheet algebra only; hypotheses `r.1 ≤ s.1`; no cycles |

## What remains
* CI check of `GLMS37W26.lean` (never compiled here); the general `←` of item 5 as Lean: `OPEN`.
* The surviving geometric statement, with every quantifier:
  `∀ (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) (α : ClassicalHodgeFiber V H p),
   Nonempty (LocalCycleSpectralRealization V H p α)` — i.e. for every class a natural cycle-operator pair with
  distinct eigenvalues on the support of `α` AND a genuine `Z : codimensionCycles V.X p` with
  `H.cycleClass p Z = ∑ i, c i • (classicalHodgeBasis V H p i).1`, `c i ≠ 0`. This is not supplied anywhere in S26
  and implies `ChartHodgeStatement V H p` for arbitrary `V`.
