# W4 — Mixed inputs by least failing grade and the owner's lower-grade transports (GLM session 038)

## Assignment
Treat a MIXED input `B = Σ_i F(single_i (cl c)) z_i` at `(X, p)` by its least failing grade `q ≤ p` and the repo's
lower-grade transports; define "least failing grade", quote every transport (direction, hypotheses, what the repo has
vs. assumes), verify both induction directions on paper, give one example where the induction goes through and one
where it provably fails. Files read: `BRIEF-038.md`, `W19`, `W31`, `W09`, `GLMS37W19.lean`, `GLMS37W31.lean`.

## Answer in one sentence (REDUCED)
Every transport in the repo raises or preserves grade on the cycle side (cut `p → p+1`, successor `p → p+1`, pushforward
`p → p`, Gysin `p−j−1 → p`, trace `p → p`); none lowers the GRADE of a class on the same `X`, so a grade-`q` word
(which acts on `H^{2q}`) can never be fed a grade-`p` class by a realized operation; the READ transports both ways
only through Lefschetz `L^j` (downward, algebraic: hyperplane multiplication) or `Λ^j` (upward, Hodge theory), and the
WORD at grade `p` must then be REBUILT by the rank-one compiler `(⟨·, cl Θ⟩) ⊗ cl c` — so the mixed-input reduction
to a lower grade is valid for the read and vacuous for the word: the surviving input is exactly the grade-`p` statement
`(P) ∃ Θ actual of grade n−p with ⟨cl B, cl Θ⟩ ≠ 0` (non-degeneracy of the algebraic pairing on the actual classes),
which is `HODGE-STRENGTH`/`OPEN` and is NOT removed by any lower-grade induction.   Label: `REDUCED` (to (P) and (S)).

## Exact statements relied on (file:line, quoted)
* `GSTStratificationGate.lean:115-118`: `ChartHodgeStatement V H p := rationalHodgeSubspace (H.hodgeBigrading p) ≤ LinearMap.range (H.cycleClass p)`.
* `GLMS37W19.lean:41-42`: `descent_iff (A) (u₀) (s) (g) (hl : ∀ j ∈ s, g j ∈ A) : mixed u₀ s g ∈ A ↔ u₀ ∈ A`;
  `:77-79` `descent_needs_lower_grades : ∃ A s g u₀, mixed u₀ s g ∈ A ∧ u₀ ∉ A ∧ ¬ (∀ j ∈ s, g j ∈ A)` (the premise is not removable).
* `GLMS37W31.lean:53-54` `read_push_needs_read_component : q (π (∑ i ∈ s, β i)) ≠ 0 → ∃ i ∈ s, q (π (β i)) ≠ 0` (one-sided);
  `:64-68` `transport_lower_grade_source_is_false` (piece read ⇏ total read: `β 0 = v, β 1 = −v`); `:90-93` `single_read_component`;
  `:112-114` `deg_transport_ne_zero_iff : deg ≠ 0 → (q (π b) ≠ 0 ↔ q (π v) ≠ 0)`.
* `W31-lower-grade-trace.md:35-37` step 0 (Gysin exactness, Mayer–Vietoris, strictness → Hodge lifting) and `:45-46` step 4
  (naturality of cycle class under proper pushforward): "classical, unimplemented", NOT in Mathlib v4.33.0-rc2, NOT in the repo.
* `GSTClassicalHodgePrincipalCutNativeCycle.lean:36-42`: `principalCutPresentation (V) [IrreducibleSpace V.X] (x : V.X) : FiniteCodimensionPresentation V.X 1`;
  `:46-50` `principalCutCycle … : codimensionCycles V.X 1`; `:55` `principalCutCycle_eq_sum` (sum of coheight-one point cycles).
* `GSTClassicalHodgePrincipalCutSuccessorOperator.lean:70-77`: `successorPresentation (V) (p) (x : CodimensionPoint V.X p) : FiniteCodimensionPresentation V.X (p + 1) :=
  (relativeCodimensionOneFinset V x.1).sum (successorAtomPresentation V p x)`; `:81-87` atom `= single` when coheight `= p+1`, `:95-101` atom `= 0` otherwise;
  `:177-184` `successorNativeOperator (V) (p) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X (p + 1)`; `:187-195` `successorNativeOperator_point`.
* `GSTClassicalHodgeProjectivePointTransport.lean:188-193`: `smoothProjectiveNativePushforward (V) (f : V.X ⟶ V.X) (p) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p`; `:221` `_point`.
* `GSTUniversalChowRetractToTarget.lean:447-481` `structure SchemeBlowupGysin (B C T) (HB HC HT) (c p)` with fields
  `native : ∀ i, codimensionCycles (blowupHodgeSource B C c i).X (blowupSourceCodim p c i) →ₗ[ℚ] codimensionCycles T.X p` (`blowupSourceCodim p c i = p − (j+1)` for `i = some j`, else `p`),
  `betti`, `readout`, `cycleClass_natural : HT.cycleClass p (native i Z) = betti i (….cycleClass (blowupSourceCodim p c i) Z)`,
  `readout_hodge : alpha ∈ rationalHodgeSubspace (HT.hodgeBigrading p) → readout i alpha ∈ rationalHodgeSubspace (….hodgeBigrading (blowupSourceCodim p c i))`,
  `reconstruct : (∑ i, betti i (readout i alpha)) = alpha`.
* `GSTNativeRelativeTraceZeroExtinction.lean:19-39` `traceZeroProj_trace/_fixed/_idempotent/_chain (d : ℚ) (hd : d ≠ 0) (tr : C →ₗ[ℚ] B) (lift : B →ₗ[ℚ] C)` — abstract trace and lift, no cover.
* `GSTClassicalHodgeBranchPacketPlaneRealization.lean:1231-1271` `finiteGraphWordGradedPair` with `.cycleOperator`, `.cohomologyOperator`, `comp_cycle`, `comp_betti` (one grade);
  `GSTClassicalHodgeCrossCarrierGSTProgramFusion.lean:55` `crossCarrierOfGradedPair`. `cycycleOperator`: no owner `.lean` declaration (hits only in `W08…md`, catalog json); nearest is `cycleOperator`.
* `deg`: no geometric degree / projection formula in the repo (grep `genericDegree|projectionFormula|pushpull`: 0 owner hits); only the abstract `deg_transport` (`GLMS37W31.lean:107-109`).
* `W09-lower-grade-center.md:9-11`: no blow-up `Bl_I X` is ever constructed; `SchemeBlowupGysin` is a hypothesis structure.

## Result
**0. Two facts that frame everything.** (F-a) Every actual class is Hodge: `A_p := range (H.cycleClass p) ⊆ rationalHodgeSubspace (H.hodgeBigrading p)`
(the cycle class of a codimension-`p` cycle has type `(p,p)`). So a mixed input is NOT "Hodge + non-Hodge"; its mixedness is the
LEFSCHEETZ decomposition of its type-`(p,p)` class (W19's setting) plus the fact that different bank cycles `z_i` are seen by different words.
(F-b) Linearity: the point identity for all actual `x` forces `W (cl B) = r (cl B) • cl c ≠ 0`, and `r` is FIXED on `A_p` by `W`:
`r (cl x) • cl c = W (cl x)` and `cl c ≠ 0` give `r|_{A_p} = ρ_W` where `ρ_W (cl x)` is the scalar with `W (cl x) = ρ_W (cl x) • cl c`.
Hence **the deliverable ⇔ ∃ realized word `W` of grade `p` with `W (A_p) ⊆ ℚ • cl c` and `W (cl B) ≠ 0`** (then `r` is the read of `W`; an
arbitrary off-range extension is NOT allowed by BRIEF line 23, so `r` must be this read, not a chosen extension).

**1. Least failing grade (definition).** Fix a polarization `h` (hyperplane class; `2p ≤ n`; for `2p > n` use Poincaré duality on `H^{2n−2p}`).
For `β = cl B ∈ A_p` write its Lefschetz decomposition `β = Σ_{j ∈ s(β)} L^j u_j`, `u_j ∈ Hdg^{p−j,p−j}_prim (X) ⊂ H^{2(p−j)}`, `L^j u_j ∈ A_p`.
For an actual cycle `Θ` of grade `n−p` let `r_Θ := ⟨·, cl Θ⟩` (cup product, integrate). A piece `j` is **probeable** if `∃ Θ` actual of
grade `n−p` with `⟨L^j u_j, cl Θ⟩ ≠ 0`; it is **seen** by the word `W` if `W (L^j u_j) ≠ 0`. The **least failing grade** of `B` is
`LFG (B) := min { p − j : j ∈ s(B), piece j not probeable }` (and `∞` if every piece is probeable). The grade of a piece is the grade of its
primitive SOURCE; the index-0 piece (primitive part of `β`) has grade `p` itself. Because `cl B ≠ 0` and PD is nondegenerate, a non-probeable
piece exists iff `β`-part lies in the radical `Rad := (A_{n−p})^{⊥} ∩ A_p` of the algebraic pairing.

**2. The transports (direction, what moves, hypotheses, status).**
| transport | moves | direction | hypotheses it needs | repo status |
|---|---|---|---|---|
| `principalCutCycle` (`:46`) | WORD/cycle | grade of a point cycle → codim 1 in `X` | `cl (cut) = h ∪ cl` (cycle-class naturality for hyperplane multiplication, G0-D) | cycle built; cohomology law NOT proved (`classical-unimplemented`, W19 R3) |
| `successorNativeOperator` (`:177`) | WORD/cycle | `p → p+1` | same law `cl (Σ successors) = h ∪ cl x`; atoms are a SELECTED finite set (`relativeCodimensionOneFinset`), so the law holds only if the selection is a full hyperplane section | cycle map proved linear; cohomology law NOT in repo |
| `smoothProjectiveNativePushforward` (`:188`) | WORD/cycle | `p → p`, same variety, `f : X ⟶ X` endomorphism only | none beyond smooth projective (`_realize`, `_point` proved) | PROVED (cycle level); no cohomology-side statement; no lower-grade source (W31 `:87-92`) |
| `SchemeBlowupGysin.native` / `.betti` | both | `p−j−1 → p` (blowup source → `T`) | `cycleClass_natural`, `readout_hodge`, `reconstruct` are FIELDS of the structure: ASSUMED | hypothesis structure, never constructed (W09) |
| Gysin exactness + Hodge lifting (W31 step 0) | class | grade `p` on `Ȳ` → grade `p−1` on a divisor `D_i` | vanishing `π*α|_U = 0` (input (ii), OPEN); strictness | NOT in repo, NOT in Mathlib |
| trace / `deg` (`GLMS37W31` (d), `traceZeroProj_*`) | READ | `p → p` (through `π : Ȳ → X`), multiplies the read by `deg` | `deg ≠ 0`, projection formula `π_* π^* = deg` | abstract only (`ABSTRACT-LEAN-UNCHECKED`); no cover, no degree in repo |
| `GradedPair` (`finiteGraphWordGradedPair`) | WORD | one grade; `comp` closes words under concatenation | none | PROVED at one grade; no grade change |
| hyperplane multiplication `L^j` (used below) | READ downward / WORD upward | `q → p` on classes (`A_q ⊆` via `h^j · Z`), so READ `p → q` by `r_q := r_p ∘ L^j` | R3: `cl (h^j · Z) = h^j ∪ cl Z` | `classical-unimplemented` (W19 R3) |
| Lefschetz lowering `Λ^j` (used below) | READ upward | `q → p`: `r_p := r_q ∘ Λ^j` | Lefschetz decomposition, Hodge–Riemann adjointness `⟨Λ^j a, b⟩ = ⟨a, L^j b⟩` | NOT in repo (G0-D `GradedLefschetzRealization`, `classical-unimplemented`); `Λ` is NOT induced by any algebraic correspondence (correspondences have degree ≥ 0) |

**3 (a) UPWARD induction `q → p`, `p = q + j`.** Given at grade `q`: read `r_q` on `H^{2q}`, `r_q (cl B_q) ≠ 0`, word `W_q` with
`W_q (cl x_q) = r_q (cl x_q) • cl c_q` for all actual codim-`q` points `x_q`; set `B := h^j · B_q`. Chain:
`W_q (cl x_q) = r_q (cl x_q) • cl c_q` ⇒ **[step U1: need an actual `x_q` with `cl x_q = Λ^j (cl x_p)` for EVERY actual `x_p` — this is
where it BREAKS: `Λ^j` of an actual class is not actual in general (it is the Hodge statement at grade `q` for the primitive pieces of `x_p`), and
`Λ^j` is not a realized operation on any `x_p`]** ⇒ `W_q (Λ^j cl x_p) = r_q (Λ^j cl x_p) • cl c_q` ⇒ [step U2: the output `cl c_q ∈ H^{2q}` must become
`cl c_p ∈ H^{2p}` — `W_q` acts on `H^{2q}`, the grade-`p` word must act on `H^{2p}`; no realized operation raises the ACTING DEGREE of a word]
⇒ `? = r_p (cl x_p) • cl c_p`. Steps U1 and U2 both fail for the WORD. What survives is the READ: `r_p := r_q ∘ Λ^j = ⟨·, L^j θ_q⟩`
(HR adjointness) with `r_p (cl B) = r_q (cl B_q) ≠ 0` when `cl B_q` is primitive. The grade-`p` word is then REBUILT, not transported:
`W_p := c × Θ` with `Θ` of grade `n−p` (`cl Θ = L^j θ_q`), i.e. the rank-one compiler (S). Verdict: **upward transport of the deliverable is
INVALID as a word transport; VALID for the read only (Hodge theory, `classical-unimplemented`); the word at `p` is the original grade-`p`
problem with the read `r_p`.** Hypothesis needed: HODGE-STRENGTH at grade `q` for all actual `x_p` (U1) — and even with it the word is not moved.

**3 (b) DOWNWARD induction `p → q`.** Given the deliverable at `p`. READ: `r_q := r_p ∘ L^j` is well defined on actual classes by R3 and
`r_q (cl B) ≠ 0`... only for ONE piece: `r_p (cl B) = Σ_j r_p (L^j u_j) ≠ 0 ⇒ ∃ j₀ : r_{q₀} (u_{j₀}) ≠ 0` — this is `read_push_needs_read_component`
(`GLMS37W31.lean:53`, PROVED abstractly). The converse (piece ⇒ total) is FALSE (`transport_lower_grade_source_is_false`, `:64`; geometric instance
below). WORD: `W_q` must satisfy `W_q (cl x_q) = r_q (cl x_q) • cl c_q` on `H^{2q}` for a Hodge `cl c_q ≠ 0` of grade `q` (a NEW blocked output
must be supplied at grade `q`); `W_p ∘ (cut)^j` maps `H^{2q} → H^{2p}` and outputs in `ℚ cl c_p ⊂ H^{2p}`, so the scalar must be extracted and
re-multiplied by `cl c_q`: again a rank-one rebuild at grade `q`, not a transport of `W_p`. Verdict: **downward is VALID for the read (one-sided,
piece-wise) and VACUOUS for the word (rebuild at `q` via (S))**; it is the contrapositive direction for proofs (failure at `q` ⇒ failure at `p` of that piece),
so it cannot produce the grade-`p` deliverable.

**4. Can mixed inputs be reduced to the least failing grade?** With the rank-one compiler
**(S)** for every actual `C` of grade `p` and every actual `Θ` of grade `n−p`, `C × Θ` (acting `v ↦ ⟨v, cl Θ⟩ • cl C`) is a realized word of grade `p`
(DOT's "strict compiler yields rank one θ ⊗ v for every actual v"; the owner's D-fold/S-field are to supply it — NOT verified here),
the deliverable for `(B, c)` is EQUIVALENT to **(P) `∃ Θ` actual of grade `n−p` with `⟨cl B, cl Θ⟩ ≠ 0`** (⇐: `r := ⟨·, cl Θ⟩`, `W := c × Θ`;
the point identity holds for ALL actual `x`; ⇒ by F-b, `r|_{A_p}` is a read of a realized word — this direction does not need (S) but does not
give the form `⟨·, cl Θ⟩` without it). (P) is a statement at grade `n−p` about the SINGLE class `cl B`; by F-b and W31 (b) it follows from
"some piece probeable with the others cancelling nowhere", and it FAILS exactly when `cl B ∈ Rad`. The reduction to a lower grade:
the pieces of index `j ≥ 1` are probeable iff their primitive sources pair nontrivially with actual classes after `L^j` — by HR this is a
pairing at grade `q = p−j` against `L^j Θ`, i.e. against actual classes of grade `n−q`; the index-0 piece lives at grade `p` and NO lower
grade reaches it. Hence the reduction of a mixed input to its least failing grade ASSUMES the Hodge statement (non-degeneracy of the algebraic
pairing) at ANOTHER grade `n−q` for the pieces `j ≥ 1`, and nothing at all for the primitive piece: **HODGE-STRENGTH**, unchanged by the induction.
This is `descent_iff` (`GLMS37W19.lean:41`) with its premise `hl` (lower components actual = Hodge statement at grades `p−j`) and
`descent_needs_lower_grades` (`:77`): the premise is not removable, so the reduction is an equivalence UNDER Hodge-strength, not a removal.

**5. Examples.**
*Goes through: `X = P¹×P¹`, `p = 1`, `q = 0`.* `H⁰ = ℚ [X]`, grade 0 is trivial (`c_0 = X`, `r_0 = id`, `W_0 = id`: `W_0 (cl x) = cl x = r_0 (cl x) • [X]`).
`H² = ℚ a ⊕ ℚ b` (`a`, `b` fibre classes, `a ∪ b = 1`), `h = a + b`; Lefschetz: `L H⁰ = ℚ (a+b)`, `H²_prim = ℚ (a−b)`. Cut: `B = h · X`,
`cl B = a + b`. Upward read: `r_1 := r_0 ∘ Λ = ⟨·, h/2⟩` (`r_1 (a) = r_1 (b) = 1/2`); `r_1 (cl B) = 1 ≠ 0`. Word at `p = 1`: `W_1 := B × B`
(`v ↦ ⟨v, h⟩ • h`, the correspondence `h × h ⊊ X × X`, i.e. "cut then output `h`"): `W_1 (cl x) = ⟨cl x, h⟩ h = 2 r_1 (cl x) • cl B` for every
actual curve `x`. The induction goes through because the lowered read is itself algebraic (`Λ` becomes `L` on the Poincaré-dual side),
and the word is rebuilt at grade 1 by (S) with `Θ = B`, `C = B`. PROVED-PAPER (for (S) on this `X`: the correspondence is an explicit cycle). General
fact on this `X`: every nonzero actual `B` is probeable (`B = αa+βb`: take `Θ = a` or `b`), so the deliverable holds for every `(B, c)`, `cl c ≠ 0`.
*Provably fails: the downward step "piece ⇒ total" and the upward step U1, both on the same `X`.*
(i) Cancellation (`transport_lower_grade_source_is_false` realised): `B := (a+b) + (a−b) = 2a` (two pieces: grade 0 via `L`, and primitive grade 1);
`Θ = a`: `⟨a+b, a⟩ = 1`, `⟨a−b, a⟩ = −1`, total `⟨2a, a⟩ = 0`: the read `r_a` sees both pieces and kills the total although `cl B ≠ 0`. So "each piece
probeable ⇒ `B` probeable by the same read" is false; (P) needs a `Θ` that avoids the cancellation (here `Θ = h`: `⟨2a, h⟩ = 2`). A grade-`q`
deliverable for a piece therefore does NOT imply the grade-`p` deliverable for `B` with the transported read — W31 (c), `ABSTRACT-LEAN-UNCHECKED`.
(ii) U1: `B' := a − b` is primitive (`L (a−b) = 0`): its only piece has grade `p = 1`; `LFG (B') = 1 = p`, no lower grade exists for it; the cut
words (reads `⟨·, h⟩`) kill it (`⟨a−b, h⟩ = 0`), so a probe built ONLY from the principal cut/successor (all of which raise grade through `h`)
cannot read `B'`. Here `Λ (a−b) = 0`, so the upward transport from grade 0 carries no information: the induction BREAKS at U1 exactly as stated.
(Unconditionally on this `X`, `B'` is still probeable by `Θ = a`, so the DELIVERABLE does not fail — only the cut-based induction does.)
(iii) An `X` where the deliverable itself fails needs `Rad ≠ 0`; DOT's own line (`W19…md:21`) "genuine algebraic pairing radical may exist"
names it; no unconditional example is known to me — `OPEN`.

## Lean file
None (paper assignment; no new Lean). The two abstract laws used are `GLMProposed/GLMS37W19.lean` and `GLMProposed/GLMS37W31.lean` (`ABSTRACT-LEAN-UNCHECKED`).

## What remains (exact statement, every quantifier)
* **(S)** For every smooth projective complex `X`, every `p`, every actual `C : codimensionCycles V.X p` and every actual `Θ : codimensionCycles V.X (n−p)`,
  the rank-one operator `v ↦ ⟨v, H.cycleClass (n−p) Θ⟩ • H.cycleClass p C` is `(realizedWordPair W).cohomologyOperator` for some
  `W : RealizedCorrespondenceWord V H p`. REDUCED to the owner's D-fold/S-field compiler; not verified in this session.
* **(P)** For the given `B`, `∃ Θ` actual of grade `n−p` with `⟨H.cycleClass p B, H.cycleClass (n−p) Θ⟩ ≠ 0`, i.e. `cl B ∉ (A_{n−p})^{⊥}`.
  `HODGE-STRENGTH` / `OPEN` (the algebraic pairing radical; DOT's barrier). It is a grade-`n−p` statement; no lower-grade induction removes it.
* **(R3)** `∀ j, ∀ Z actual of grade p−j, H.cycleClass p (h^j · Z) = (h^j) ∪ H.cycleClass (p−j) Z` — the only law the READ transports need;
  `classical-unimplemented` (W19 R3), not in Mathlib v4.33.0-rc2.
* **(U1)** `∀ x_p actual of grade p, Λ^j (cl x_p) ∈ A_q` — HODGE-STRENGTH at grade `q` (`descent_iff` premise `hl`); even granted, the word is not transported.
