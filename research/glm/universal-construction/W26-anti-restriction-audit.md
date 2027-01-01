# W26 AUDIT — D.26 "Prove its signed anti-restriction survives closure" (independent cross-audit)

Auditor: GLM worker 26, universal-construction campaign, 2027-01-01. Repo HEAD `136ef5b9`
(`glm53/universal-gst-word`), toolchain `leanprover/lean4:v4.33.0-rc2`, Mathlib pinned
`/tmp/mathlib-src/mathlib4-4.33.0-rc2`. Audited note: `research/glm/session-037/W26-anti-restriction.md`
(131 lines) and `GLMProposed/GLMS37W26.lean` (151 lines). No lake/lean was run; nothing compiled.

## 0. Verdict in one paragraph
PARTIAL. The note's *linear-algebra* content is correct, faithfully stated in Lean, and free of
forbidden tokens. But it is a REINTERPRETATION of D.26 that the repository never uses (the note's own
grep shows the only hit for "anti-restriction" is DOT's geometric one), and under the repository's
reading the note proves nothing about closure. My independent geometric derivation (numbers below)
shows the owner's signed row does survive proper closure, by a general open-restriction argument,
provided the two sheet maps extend to the closure (that extension is DOT's open condition). Two
likely CI repairs and one wrong line number in the note are listed in (d).

## (a) What the note calls "signed anti-restriction", and the owner names it relies on

**Definition (note :17-20; Lean :33-34, quoted):**
```lean
def SignedReadingExtends (s : Finset F) (w : F → ℚ) : Prop :=
  ∃ q : F →ₗ[ℚ] ℚ, ∀ x ∈ s, q x = w x
```
Note :17-20: "`signed reading` = a function `w : F → ℚ` on a bank `s : Finset F` … `restriction` =
`q ↦ q|ₛ` … `anti-restriction` = an extension of `w` to a linear detector; `closure` =
`Submodule.span ℚ (Set.range …)` (no topology over ℚ)."

**Main theorem (note :52-56; Lean :117-120, quoted):**
```lean
theorem signed_reading_extends_iff_linear_on_span (s : Finset F) (w : F → ℚ) :
    SignedReadingExtends s w ↔
      ∃ f : Submodule.span ℚ (Set.range fun y : ↥s => (y : F)) →ₗ[ℚ] ℚ,
        ∀ x : ↥s, f (bankInSpan s x) = w (x : F)
```
Supporting: `extends_of_linearIndependent` (Lean :82-84, note :57-62), `no_extension_of_relation`
(Lean :100-102, note :63-65), `consistent_of_linearIndependent` (Lean :135-137, note :65).

**Owner names — each checked in the working tree (all files sit at the repo root):**

| name used | note's citation | status |
|---|---|---|
| `LinearMap.exists_extend`, `LinearMap.congr_fun` | `GSTQuantaFluxResidualOrder.lean:69-71` | OWNER, exact: `obtain ⟨ell, hext⟩ := LinearMap.exists_extend q` / `LinearMap.congr_fun hext x` |
| `Classical.choose (LinearMap.exists_extend …)` | `GSTClassicalHodgeCanonicalAmbientArsenal.lean:65,73-75` | OWNER, exact |
| `b.constr ℚ (fun i => …)`, `Module.Basis.constr_basis` | `GSTHodgeOrbitFrontier.lean:463,480` | OWNER, exact |
| `Submodule.mem_span_range_iff_exists_fun ℚ` | `GSTKrylovCapacityBettiBounds.lean:151` | OWNER, exact |
| `Fintype.linearIndependent_iff (R := ℚ)` | `GSTRecycledCycleBirth.lean:207` | OWNER, exact |
| `cycleClass_natural` | `GSTClassicalHodgeCycleOperatorNaturality.lean:59-61` | OWNER, exact |
| `eigenvalue_injective` | `…CycleOperatorNaturality.lean:110` | **WRONG LINE**: :110 is `basisIndex : ι → ClassicalHodgeBasisIndex V H p`; the field is at :113 (`eigenvalue_injective : Function.Injective eigenvalue`), copied at :135 |
| `CyclicSeed` (`coefficient`, `coefficient_ne_zero`, `class_eq`) | `…CycleOperatorNaturality.lean:167-177` | OWNER, exact |
| `selected_basis_has_native_cycles` | `…CycleOperatorNaturality.lean:227-233` | OWNER, exact |
| `exists_native_cycle`, `seed : spectral.CyclicSeed` | `GSTClassicalHodgeConstructiveCyclicLanding.lean:106-112, :60` | OWNER, exact |
| `seed_mem_atomic` | `GSTClassicalHodgeLocalCyclicCriterion.lean:133-136` | OWNER, exact |
| "actual normalization anti-restriction, rather than splitting f" | `research/proof-assembly/gst-auto-runs/2027-01-01-0923-ist.md:101` (DOT pin `c928fd72`) | OWNER, exact |
| S26 slice: 8 modules, 1791 lines | note :112 | arithmetic confirmed (`wc`: 1791 total) |

All eight S26 modules exist. The note itself reports (note :21-25) that `anti-?restriction` occurs in
no `*.lean` file and in exactly one `research` file, DOT's `:101`, where it names a GEOMETRIC
pushforward (`j_+* − j_-*` on cycles). I confirm: the only `.lean` hits are now in `GLMS37W26.lean`
itself. DOT's pinned file also fixes the meaning of "closure": `:95` "graph to S' then **proper
closure in S'×Y**" and `:101` "**proper graph closure** and all seam channels". So in the owner's
vocabulary D.26 reads: the signed pushforward row of D.25's conductor/normalization stays nonzero
after the proper closure of its graph. The note's span-reading is a fourth, different reading.

## (b) Independent re-derivation

### Reading L (the note's): pure linear algebra — CORRECT
Statement audited: for a ℚ-space `F`, a finite bank `s ⊂ F` and `w : F → ℚ`, write
`Ext(w) := ∃ q ∈ F*, ∀ x ∈ s, q x = w x`. Claim: `Ext(w) ↔ ∃ f ∈ span(s)*, f|ₛ = w|ₛ`.
My proof. (⇒) restrict `q` to the span. (⇐) `f` is a functional on a subspace of a vector space;
extend it: take a basis `B` of `span(s)`, adjoin a basis of a complement, define the extension
arbitrarily on the new vectors. ∎ No finiteness of `F` is needed (Zorn in general,
`Classical.choice` in Lean). Corollaries, also re-derived: on a linearly independent bank every `w`
extends (put `f(Σ a_x x) := Σ a_x w x`, well defined by uniqueness of coefficients); if
`Σ a_x x = 0` and `Σ a_x w x ≠ 0` nothing extends (a functional reads `q(0) = 0`); and the general
`iff` — `Ext(w) ↔ w vanishes on every relation of s` — whose ⇐ half is well-definedness of `f`.
A `python3 -I` brute-force check over coefficient vectors in `[-3,3]` agrees (independent bank with
reading `(5,−7)` extends; bank `{e₁,e₂,e₁+e₂}` with reading `(1,1,0)` does not).
Assessment: the statement is true and is the textbook basis-extension / Hahn–Banach fact. It
constrains neither `X`, nor `H`, nor `p`, nor the cycle class map. It cannot be a "source attempt".

### Reading G (the repository's): signed pushforward along a non-split normalization
Model (mine, stripped from DOT :101 but with the same mechanism). `E/ℂ : y² = x³ − x`, genus 1;
`ι(x,y) = (x,−y)` the hyperelliptic involution, `fix(ι) = {∞, (0,0), (1,0), (−1,0)}` (4 points);
`E° := E ∖ fix(ι)`, `x : E° → E°/ι = 𝔸¹∖{−1,0,1}`. Orientation double `N = E° × E → T = (E°/ι) × E`;
the two sheets are `j₊ = (x, id)` and `j₋ = j₊ ∘ (ι × id)`. Signed row of a cycle `D` on `N`:
`ρ(D) := (j₊* − j₋*)[D] = j₊*([D] − (ι×id)^*[D])`. This is the **anti-invariant** pushforward.
Take `D = Δ|_N` (the diagonal). Then `(ι×id)^*[Δ] = [Γ]`, the graph of `ι`.

Numbers (my computation; `python3 -I` check in brackets). In `H²(E×E) = (H²⊗H⁰) ⊕ (H¹⊗H¹) ⊕ (H⁰⊗H²)`,
`ι* = −1` on `H¹(E)` and `+1` on `H⁰, H²`. With `F₁ = [E×pt]`, `F₂ = [pt×E]`, a symplectic basis
`a₁,a₂` of `H¹(E)` (intersection matrix `J`), and `M(A) := Σ A_ij a_i⊗a_j`:
* `[Δ] = F₁ + F₂ + M(J)`, `[Γ] = F₁ + F₂ − M(J)`;
* `[Δ]² = χ(E) = 0`, `[Δ]·[Γ] = #fix(ι) = 4`, `[Γ]² = 0`, and `M(J)² = −2` (fibres are orthogonal
  to the mixed part: `0 = 2 + M(J)²`) [check: −2];
* signed difference `σ := [Δ] − [Γ] = 2M(J)`, matrix `[[0,2],[−2,0]]`, `σ² = −8 ≠ 0`
  [check: −8 by both the matrix formula and `0 − 2·4 + 0`]. Hence `σ ≠ 0` in `CH¹(E×E)_ℚ`.
* signed sum `[Δ] + [Γ] = 2(F₁+F₂)`, mixed part `0` [check: 0].

Comparison with the note: the note contains no worked example and no numbers, so there is nothing
to compare against; its "geometric half" (note :88-100) is a list of hypotheses that would supply a
seed cycle. My model verifies the SIGN MECHANISM only. On `E×E` every (1,1)-class is algebraic
(Lefschetz (1,1)), so the model exhibits no new Hodge class; the note's label `HODGE-STRENGTH` for
the step "choose the bank and the seed for a prescribed class" is fair.

## (c) "Survives closure" — which closure, and does it hold

**Reading L (closure = span).** Holds trivially: the span is by definition the smallest closed
(= all) subspace containing the bank, and section (b) shows extension from the span to `F`.
GLM-INFERENCE (paper, above) + GLM-PROPOSED (Lean :117-131).

**Reading G (closure = proper/Zariski closure of the graph; DOT :95, :101).**
Lemma (GLM-INFERENCE). Let `j̄₊, j̄₋ : N̄ → Ȳ` be proper, `Ȳ° ⊂ Ȳ` dense open, `N̄°` its preimage,
and suppose `j̄±|_{N̄°} = j±`. Let `D` be a cycle on `N̄°` and `D̄` its closure in `N̄` (componentwise
Zariski closure). Then in `CH_*(Ȳ°)`:
`(j̄₊* − j̄₋*)[D̄]|_{Ȳ°} = (j₊* − j₋*)[D]`.
Consequently, if the open row is nonzero then `(j̄₊* − j̄₋*)[D̄] ≠ 0` in `CH_*(Ȳ)`, and so is EVERY
other class on `Ȳ` extending the open row (the zero class restricts to zero).
Proof. (1) `D̄ ∩ N̄° = D`: `D` is closed in `N̄°`; a point of `D̄ ∩ N̄°` has all its `N̄`-neighbourhoods
meeting `D`, and its `N̄°`-neighbourhoods are exactly those contained in the open `N̄°`.
(2) Proper pushforward commutes with restriction to an open (open immersions are flat; flat
pullback and proper pushforward commute on cycles, the Cartesian square being
`N̄° → N̄` over `Ȳ° → Ȳ`). Apply (2) to `j̄₊`, `j̄₋` and subtract, using (1). ∎
What the lemma does NOT give: the existence of `j̄±`. That is DOT's open "proper graph closure".
What closure changes: the class lives on a proper scheme, hence carries a pure Hodge structure;
on `Ȳ°` it is only a mixed class. That is the content of "survives".

Numbers in the model. Open row on `T`: `ρ(Δ|_N) = j₊*(σ|_N)`. `σ|_N ≠ 0` because
`H¹(E) → H¹(E°)` is injective (ranks 2 → 5; `H¹(E°) = H¹(E) ⊕ ℚ^{4}/ℚ`), and `j₊*` is injective on
rational Chow groups because `E° → E°/ι` is finite flat of degree 2 (`j₊* j₊* = 2`). Closed row on
`T̄ = ℙ¹ × E`: `j̄₊*(σ) ≠ 0` since `E → ℙ¹` is finite flat of degree 2 and `σ ≠ 0` (σ² = −8). The
row survives closure. [Note: one fibre class, `F₁`, does map to zero on the open (`H²(E°) = 0`);
this is why the mixed part, not the fibre part, is the robust detector.]
"Anti-restriction" in the sense of restriction to a closed centre: for a seam component
`C = {p} × E`, `p ∈ fix(ι)`, we have `Δ ∩ C = Γ ∩ C = {(p,p)}`, so `σ|_C = 0`. (My script printed
`equal: False` there because it compared the labels `"o"` and `"iota(o)"` as strings; `ι(p) = p`
for a branch point, so the two restrictions coincide.) The signed class is invisible from the seam
where the two sheets meet, is nonzero globally, and is nonzero after closure.

**Where the mechanism gives nothing (counter-models).**
1. Invariant input. If `(ι×id)^*[D] = [D]` (any cycle pulled back from the base `T`, any fibre),
   then `ρ(D) = 0` before and after closure. The signed row only ever sees the anti-invariant part.
2. Split normalization. If the "two sheets" are two disjoint copies mapping identically
   (`j₊ = j₋`), then `ρ(D) = [D] − [D] = 0` identically: the ambient split-form cancellation (D.29).
   The row of section (b) is nonzero only because `ι` MOVES the diagonal (DOT: "sheets … MOVE").
3. Failure of extension. If `j±` do not extend over the boundary, the closed row is undefined and
   the lemma has no hypothesis to act on. Not resolved here; OPEN (DOT's condition).

## (d) Audit of `GLMProposed/GLMS37W26.lean`

Forbidden tokens (rule 2): **none**. `grep` for `sorry|admit|native_decide|axiom|opaque|set_option`
hits only `admits` at :17, :19, :31 — the English verb in doc-comments, not the tactic. Nine
`#print axioms` commands (:141-149) are checks, not declarations. `import Mathlib` only (:25); no
repository import. The note's claim "140 lines" (note :78) is stale; the file has 151 lines.

Mathlib names against the pinned source (`/tmp/mathlib-src/mathlib4-4.33.0-rc2`):
* `LinearMap.exists_extend` — `Mathlib/LinearAlgebra/Basis/VectorSpace.lean:289`:
  `{p : Submodule K V} (f : p →ₗ[K] V') : ∃ g : V →ₗ[K] V', g.comp p.subtype = f`, over
  `[DivisionRing K]` (:42). Applies over ℚ exactly as used at :89, :127. CONFIRMED.
* `Module.Basis.constr` — `Mathlib/LinearAlgebra/Basis/Defs.lean:513`;
  `constr_basis` — `Defs.lean:543`; `Module.Basis.mk_apply` — `Basis/Basic.lean:122` (inside
  `namespace Module.Basis`, :40), whose statement itself uses `Basis.mk hli hsp`, so `Module.Basis.mk`
  exists. CONFIRMED.
* `Submodule.subtype_apply` — `Submodule/LinearMap.lean:89`; `Submodule.coe_sum` —
  `Submodule/LinearMap.lean:104`; `Submodule.eq_top_iff'` — `Submodule/Lattice.lean:163`
  (`p = ⊤ ↔ ∀ x, x ∈ p`); `LinearMap.comp_apply` — `LinearMap/Defs.lean:503`;
  `Submodule.mem_span_range_iff_exists_fun` — `LinearAlgebra/Finsupp/LinearCombination.lean:382`;
  `linearIndependent_span` (the note's fallback) — `LinearIndependent/Basic.lean:208`. CONFIRMED.
* Used by the compiling owner files (citation in (a)) and therefore present in the project build:
  `LinearMap.congr_fun`, `Module.Basis.constr_basis`, `Fintype.linearIndependent_iff (R := ℚ)`.
* Not located by me at a first-guess path; integrator to confirm in CI: `Submodule.coe_injective`.

Suspicious steps (all "likely", unverified without Lean):
1. **:58 `rw [Submodule.eq_top_iff]` followed by `intro x` (:59) and `exact Submodule.sum_mem …`
   (:65).** The pinned source derives `eq_top_iff'` from the unprimed lemma by
   `eq_top_iff.trans ⟨fun h _ ↦ h trivial, fun h x _ ↦ h x⟩` (`Submodule/Lattice.lean:163-164`),
   so the unprimed right-hand side carries an extra membership binder. Then `intro x` leaves the
   goal `x ∈ ↥(span …) → …`, `rw [hxe]` (:64) rewrites inside that hypothesis, and :65 cannot close
   an implication. The owner uses only the primed form (`GSTArbitraryWorldReturnLaw.lean:301,361`,
   `GSTArbitraryWorldCapacityCount.lean:473`) and never the unprimed one for submodules.
   Repair: use `Submodule.eq_top_iff'`.
2. **`refine'` at :75, :91, :128.** No owner file uses `refine'` (0 of the `GST*.lean` files). In the
   pinned Mathlib the only mention under `Mathlib/Tactic/` is `Linter/DeprecatedSyntaxLinter.lean:17-21`,
   which describes `refine'` as backward-compatible syntax superseded by `refine`/`apply`. Expect the
   deprecation linter; replace by `refine … ?_`/`apply`.
3. :52 `bankInSpan_coe … := rfl` and :39 `⟨q, fun _ _ => rfl⟩` rely on defeq of the `Finset`
   coercion; standard, but they are the first places to look if elaboration fails.
4. Expected `#print axioms` output: `Classical.choice` (with `Propext`, `Quot.sound`) for
   `span_bankInSpan`, `linearIndependent_bankInSpan`, `extends_of_linearIndependent`,
   `signed_reading_extends_iff_linear_on_span`, `consistent_of_linearIndependent`; none for
   `extends_of_functional`, `extends_of_subset`, `bankInSpan_coe`, `no_extension_of_relation`.

Statement fidelity: Lean :37-39, :42-45, :82-84, :100-102, :117-120, :135-137 match the note's items
1-4 word for word. Note item 5 (the general `iff`) is only half in Lean: `no_extension_of_relation`
is its ⇒ direction; the ⇐ direction is absent, and the note says so (note :66-68, :125). Honest.
Label: the note writes `ABSTRACT-LEAN-UNCHECKED` / `REDUCED`; neither is a BRIEF label. Correct
labels: the Lean is GLM-PROPOSED; the paper arguments are GLM-INFERENCE.

## (e) Verdict and candidate Lean statement

AGREED:
* A1. Reading L is correctly stated; theorems 1-4 of the note are true (my proof in (b)).
* A2. Owner citations are exact except one line (table in (a)).
* A3. No forbidden tokens; `exists_extend` and the basis lemmas exist in the pinned Mathlib with
  compatible signatures.
* A4. The note discloses that its reading is not the repository's and that no module supplies the
  seed; I confirmed both.

DISAGREED:
* D1. Reading. D.26 says "its signed anti-restriction", i.e. that of D.25's conductor; the sole
  owner use (DOT :101) is the geometric row `(j₊* − j₋*)`, and DOT :95/:101 say "closure" of a
  graph. The note proves a statement about neither that row nor that closure.
* D2. The status `REDUCED` (note :14, :103) overstates. The algebraic part has no content for the
  target, and the geometric part is untouched.
* D3. `eigenvalue_injective` is at `:113`, not `:110`.
* D4. Likely CI failures at Lean :58-65 and lint hits for `refine'` (section (d)).

ADDED (GLM-INFERENCE): under the owner's reading the claim of D.26 is TRUE in the model and in
general whenever the sheet maps extend to the proper closure — lemma in (c) — with the explicit
nonzero witness `σ = [Δ] − [Γ]`, `σ² = −8`, on `E×E`.

Candidate Lean statement for the integrator (GLM-PROPOSED, with the two repairs from (d)):
```lean
-- keep GLMS37W26.lean :33-34, :37-45, :82-84, :100-102, :117-120, :135-137 as written,
-- after: :58 `Submodule.eq_top_iff'`; :75,:91,:128 `refine … ?_` instead of `refine'`.
-- add the missing ⇐ half of note item 5 (statement; proof route below):
theorem signed_reading_extends_iff_kills_relations (s : Finset F) (w : F → ℚ) :
    SignedReadingExtends s w ↔
      ∀ a : F → ℚ, ∑ x ∈ s, a x • x = 0 → ∑ x ∈ s, a x * w x = 0
```
Proof route for the new theorem: let `ϕ : (↥s →₀ ℚ) →ₗ[ℚ] span ℚ (range (fun y : ↥s => (y : F)))`
send `e_x ↦ x` (surjective) and `ψ : (↥s →₀ ℚ) →ₗ[ℚ] ℚ` send `e_x ↦ w x`. The right-hand side says
`ψ` kills `ker ϕ`. Split `ϕ` (a surjection of ℚ-spaces onto a submodule; a complement exists by the
same `Submodule.exists_isCompl` that `exists_extend` is built on — exact lemma name to be verified)
and compose `ψ` with a section; the result descends to the span and `LinearMap.exists_extend`
finishes. ⇐ is elementary; it was left OPEN by the note.

Geometric candidate — OPEN, and the next definition that must exist. A Lean form of the lemma in
(c) needs an open-restriction map on native cycles,
`restrict : codimensionCycles V.X p → codimensionCycles U p` for `U` open in `V.X` (owner name for
`codimensionCycles V.X p` and `H.cycleClass p`: `GSTClassicalHodgeCycleOperatorNaturality.lean:169,173`),
together with the commutation `restrict U (j̄* D̄) = j* (restrict (j̄⁻¹ U) D̄)` for proper `j̄`. No
such map or commutation is among the names the note lists for S26, and I did not locate one. Until
it exists, "survives closure" cannot be stated natively; the paper lemma above is the result to
formalise once it does.

## BRIEF wrap-up
* Paid (OWNER): `LinearMap.exists_extend` usage shapes; `CyclicSeed`; `selected_basis_has_native_cycles`;
  `exists_native_cycle`; DOT's row and closure vocabulary (all file:line in (a)).
* Proposed (GLM-PROPOSED, unchecked): the six theorems of `GLMS37W26.lean`, after the repairs.
* Inferred (GLM-INFERENCE): the re-derivation in (b); the closure lemma and the numbers in (c).
* Assumed: the extension of the sheet maps to the proper closure (DOT's open condition).
* Open: the ⇐ half of note item 5 as Lean; the native restriction map on codimension cycles; a bank
  and seed for a prescribed class on an arbitrary `X` (this last is the Hodge-strength step).
