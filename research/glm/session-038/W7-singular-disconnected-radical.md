# W7 — The map on singular `B`, disconnected charts, and the radical (GLM session 038, wave 2, assignment 7)

## Assignment
Test the scalar word `T_r x = r x • cl c` (`GLMS38W00.scalarWord`, pairing read `r = ⟨·, cl Θ⟩` of W4) on (a) singular / non-reduced `B`,
(b) disconnected `X`, (c) the radical of W20; (d) pin what the owner's Lean handles versus what is an unstated G0 assumption.
Files read: `BRIEF-038.md`, `W02`, `W3`, `W4`, `W20-radical-case.md`, `GLMS37W20.lean`, `GLMS38W00.lean`, and the owner files quoted below.
Labels used exactly as in the brief. Time-boxed: 16 minutes; nothing below was compiled or checked in Lean.

## Answer in one sentence (per case)
* (a) **PROVED-PAPER (no obstruction)** — the cycle datum is a ℚ-function on points, so multiplicities are exact by linearity and
  singularity/non-reducedness of `B` is invisible to `cl`; information is lost only on the WORD side (`nativePointImage` counts carrier
  points with the right residue degree only — the left multiplicity and fibre lengths are absent).
* (b) **REDUCED** (to an unstated G0 input "cohomology of `X` is the direct sum over components") — cycles are automatically per component,
  the cohomology/Hodge data are global with no component axiom; same-component deliverables assemble; a cross-component scalar word
  (bank on `X₁`, `c` on `X₂`) needs a finite-left carrier from `X₁` to `X₂`.
* (c) **PROVED-PAPER: `Rad = 0 ⇔ ChartHodgeStatement (n−p)`** — hence a pairing-read obstruction to a nonzero `cl B` is a COUNTEREXAMPLE
  to the Hodge conjecture at grade `n−p`; none is known (OPEN). The brief's suggested witnesses (supersingular curve, `α² = 0`, W31 `α`)
  are isotropic at most, never radical.
* (d) Three unstated G0 assumptions pinned: "cycle classes are Hodge", "cohomology decomposes over components", "letters are graph-type".

## Exact statements relied on (file:line, quoted)
* `GSTProjectiveOverC.lean:75-79` `structure SmoothProjectiveComplexScheme where X : Scheme; structureMap : X ⟶ complexBase; smooth : Smooth structureMap; projective : ProjectiveOverC X structureMap` — no `IrreducibleSpace`, no `ConnectedSpace`, no equidimensionality.
* `research/pin/mathlib-51e6992/AlgebraicCycle_Basic.lean:44-45` `abbrev AlgebraicCycle (X : Scheme.{u}) (R) [Zero R] := Function.locallyFinsupp X R`.
* `GSTGeometricRealizationStage2D.lean:42-44` `codimensionCycles (X) (p) : Submodule ℚ (AlgebraicCycle X ℚ)` with carrier `{Z | Z.support ⊆ {x : X | Order.coheight x = p}}`.
* `GSTNativeCodimensionCyclePresentation.lean:33-34` `abbrev CodimensionPoint X p := {x : X // Order.coheight x = p}`; `:37-46` `codimensionPointCycle X p x` = `Function.locallyFinsuppWithin.single x.1 (1 : ℚ)`.
* `GSTGeometricRealizationStage2G.lean:126-137` `structure HodgeBigradedBettiData V where analytification; hodgeBigrading : ∀ p, HodgeBigrading (RationalSingularCohomology analytification (2*p)) (2*p); cycleClass : ∀ p, codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2*p)` — three fields, nothing else.
* `GSTGeometricRealizationStage2G.lean:77-85` `structure HodgeBigrading (VQ) (n) where component : Fin (n+1) → Submodule ℂ (Complexification VQ); independent : iSupIndep component; spans : (⨆ a, component a) = ⊤`.
* `GSTClassicalHodgeFiniteClosedCorrespondence.lean:123-132` `targetAtomPresentation K p z := if coheight (K.right z) = p then Finsupp.single ⟨K.right z, _⟩ (pointResidueWeight K.right z) else 0`; `:134-141` `transition K p x := (K.leftFiberFinset x.1).sum (K.targetAtomPresentation p)`; `:143-148` `nativePointImage K p x := realizeFiniteCodimensionPresentation V.X p (K.transition p x)`.
* `GSTClassicalHodgeProjectivePointTransport.lean:54-56` `pointResidueWeight (f : X ⟶ Y) (x : X) : ℚ := (Scheme.Hom.residueDegree f x : ℚ)`.
* `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237` `RealizesAmbientOnPoints K T : ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`.
* `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-79` `structure FiniteClosedCorrespondence V where carrier : Scheme; intoProduct : carrier ⟶ selfProduct V; closedImmersion : IsClosedImmersion intoProduct; leftFiber_finite : ∀ x : V.X, ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite`.
* `GSTSOriginalWord.lean:38,66,95,174,189` — every lemma carries the HYPOTHESIS `(ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))`.
* `GSTSUniversalRead.lean:28-31` `structure Bank (z : Fin n → Z) where physical …; determines : ∀ P : Submodule ℚ E, (∀ i, H.cycleClass p (z i) ∈ P) → LinearMap.range (H.cycleClass p) ≤ P`; `:55-57` `readout`; `:90-97` `uniform` (`F (readout D) = 1`, `F (readout W) = 0` for all words `W`).
* `GLMS38W00.lean:40-43` `exists_read_of_ne_zero`; `:56-63` `agree_of_agree_on_points` (`smul` step: `simp only [map_smul, hx, smul_smul, mul_comm]`); `:47` `scalarWord`.
* `GLMS37W20.lean:79-84` `pairing_detectors_vanish_on_radical (B) (u) (S) (hS : ∀ w ∈ S, B u w = 0) : q ∈ {r | ∃ w ∈ S, ∀ x, r x = B x w} → q u = 0`.
* `GSTSWordFusion.lean:612` region: `smoothProjective_cycleClass_range_eq_atomic_span V H p` (range of `cl` = span of point classes; W3 cites `:612`).

## Result
### (a) Singular / non-reduced `B` — no obstruction on the side of `B`
The cycle datum is `Function.locallyFinsupp X ℚ` (points → ℚ). `codimensionCycles X p` is the functions supported on the coheight-`p` locus.
* **Singular support.** A nodal curve `C ⊂ P²` is a legitimate element: `codimensionPointCycle P² 1 η_C` has support `{η_C}`, coheight 1. Its class
  is `deg C · h`, the same as a smooth curve of that degree. `H.cycleClass` is a linear map on a function space (`:134-137`), so it cannot see
  singularity; `r (cl B) ≠ 0` depends on `cl B` alone. **Nothing is lost and nothing can be lost: the datum never had the information.**
* **Multiple point `m·x`.** `m·x = m • codimensionPointCycle x`, so `cl (m·x) = m • cl x`. If `T (cl x) = r (cl x) • cl c` then
  `T (cl (m·x)) = m • T (cl x) = m r (cl x) • cl c = r (cl (m·x)) • cl c`. This is exactly `agree_of_agree_on_points` (`:56-63`): the point
  identity for the POINT `x` forces the identity for every actual cycle with correct multiplicities. Verdict for the brief's question: yes,
  `T (cl x) = r (cl x) • cl c` holds for the points of `B` with multiplicities, for every `m`, by linearity — PROVED (abstract, LEAN-UNCHECKED).
* **Non-reduced structure.** A subscheme has no `cycleClass` in this formalism; only its fundamental cycle `Σ m_i x_i` does. Passing `2[x]`
  as `2 • codimensionPointCycle x` is the convention; the identity `cl(2[x]) = 2 cl x` is then a tautology, not a theorem about schemes.
  UNSTATED ASSUMPTION if one wants "the class of a non-reduced scheme equals the class of its fundamental cycle": it is built into the datum.
* **Residue extension.** For `x` a closed point of a ℂ-scheme of finite type `κ(x) = ℂ`, so there is no residue degree on actual cycles; `pointResidueWeight`
  is a number attached to a MORPHISM at a point, i.e. to the word, not to `B`.
* **Where information IS lost — the word side (finding).** `nativePointImage K p x = Σ_{z ∈ leftFiber(x)} residuedeg(K.right, z) · [K.right z]`
  (`:123-148`): one term per CARRIER POINT `z`, weighted by the right residue degree only. Two gaps.
  (i) *Left multiplicity.* The true action of a finite correspondence `C ⊆ X × X` on a prime cycle `[D]` is `pr_{2*} pr_1^* [D] =
  Σ_{z ∈ pr_1^{-1}(η_D)} residuedeg(left,z) · residuedeg(right,z) · [right z]` (the left degree is the multiplicity of the component of
  `pr_1^{-1}(D)` through `z`). Witness on paper: `X = P¹`, `C = {y² = x} ⊂ P¹ × P¹` (one generic point `z`, `left : z ↦ η_x` of degree 2,
  `right : z ↦ η_y` of degree 1). True operator on `H²(P¹)`: `2·id`. Owner's `nativePointImage 1 η_x = 1·[η_y]`, so `RealizesAmbientOnPoints`
  (`:231-237`) forces `T (cl η_x) = [pt]`, NOT `2[pt]`. For graph carriers the left degree is 1 and the formula is correct (which is what the
  docstring "for graph correspondences this is exactly the residue-degree factor" claims). PROVED-PAPER for the witness; the reading of
  `Scheme.Hom.residueDegree` as a field degree is LEAN-UNCHECKED (not found in the local pin by grep).
  (ii) *Fibre length.* `leftFiberFinset` counts scheme points; a non-reduced fibre (length `m` at a point where `right` is an isomorphism) gives
  weight 1 instead of `m`. Harmless for the operator algebra: the true operator is `m •` the reduced one, realizable by the ℚ-weight of `WeightedRealizedCorrespondence`.
  Consequence for the deliverable: the owner's "realized word" is the POINT-PUSHFORWARD convention; it agrees with `pr_{2*}pr_1^*` on graph-type
  letters and differs on general finite-left carriers by the left degrees. (S) "is `r ⊗ cl c` realized" is therefore relative to this convention.

### (b) Disconnected `X` — REDUCED to a G0 input
* `V.X` may be disconnected (`:75-79`): `X = (P¹×P¹) ⊔ (P¹×P¹)` is a legal `V.X`. (Only some transports assume `[IrreducibleSpace V.X]`, W4 line 28.)
* **Cycles: per component automatically.** Specialisation chains stay inside a component, so `Order.coheight` is computed inside it; hence
  `CodimensionPoint X p ≅ ⊔_i CodimensionPoint X_i p` and `codimensionCycles X p = ⊕_i codimensionCycles X_i p` (a function is the sum of its
  restrictions). `codimensionPointCycle X p x` is the same function as `codimensionPointCycle X_i p x`. PROVED-PAPER (set-level; trivial).
* **Cohomology, Hodge, class: global, no component axiom.** `hodgeBigrading p` is `component/independent/spans` on one space `H^{2p}(X)`
  (`:77-85`); `HodgeBigradedBettiData` has no field relating `H^{2p}(X)` to the components of `X`; `ClassicalHodgeFiber V H p` (`GSTClassicalHodgeFiberedCosmology.lean:44-47`)
  is one subspace of the global space. No disjoint-union / Künneth lemma for `RationalSingularCohomology` was found (grep `kunneth` hits five
  unrelated-looking files; contents not checked). **G0 input (U):** `H^{2p}(X) = ⊕_i H^{2p}(X_i)`, `hodgeBigrading` respects the sum, and
  `H.cycleClass p` sends `codimensionCycles X_i p` into the `i`-th summand.
* **Assembly, same component (`B`, `c` both on `X₁`).** A letter of `X₁` is a letter of `X`: `C ↪ X₁ × X₁ ↪ X × X` is a closed immersion and the
  fibre over `x ∉ X₁` is empty (finite). For `x ∉ X₁`, `nativePointImage x = 0`, so `W (cl x) = 0`, and the point identity there reads
  `0 = r (cl x) • cl c`, i.e. needs `r` to vanish on the classes of the other components — true under (U) by taking `r := r₁ ∘ pr₁`.
  So the per-component deliverable gives the global one. Under (U): PROVED-PAPER.
* **Cross component (bank `z_i` on `X₁`, blocked `c` on `X₂`; `B` on `X₁`).** The point identity for `x ∈ X₁` needs a word mapping the `X₁`-part of
  `H^{2p}` into `ℚ cl c₂`: a carrier `C ⊆ X₁ × X₂` finite over `X₁`. If `X₁ ≅ X₂` (two copies of `P¹×P¹`), `C := Γ_{iso}` works and
  `W := Γ_iso ∘ (r ⊗ cl (iso^* c))` satisfies the identity on all of `X` (`graphRealized`, PROVED-CI per W3, plus (S) on `X₁`).
  For general components a cross carrier exists only when some closed subset of `X₁` admits a morphism to `X₂`; e.g. a curve `C ⊂ X₁` and a point
  `q ∈ X₂` give `C ↪ X₁ × X₂, s ↦ (s, q)` — finite over `X₁` — but its pointwise image is `0` on every point `x ∉ C` (see (a)(i)), so it reads
  nothing unless `x = η_C`. UNSTATED ASSUMPTION: that the scalar word `r ⊗ cl c` is realized for a cross-component `c`.
* **Astra's `Bank.determines` and `F`.** `determines` (`:30-31`) says the bank classes span `range (H.cycleClass p)` — a GLOBAL statement. A bank on
  `X₁` cannot satisfy it when `range (cl)` contains classes from `X₂`; so `uniform` (`:90-97`) does not apply with that bank (its hypothesis
  `Bank H p z` fails). If one enlarges the bank to all components, `F` is one scalar on all responses; `F (single_i (cl c))` is then formed
  from words `r_i ⊗ cl c` that are cross words whenever `z_i` and `c` lie on different components — Astra's theorem is conditional on those
  words being realized, so nothing is proved and nothing breaks; the input needed is again (S) for cross-component pairs.

### (c) The radical — `Rad = 0 ⇔` Hodge at grade `n−p`
Notation: `n = dim X`, `A_q := range (H.cycleClass q)`, `Hdg_q := rationalHodgeSubspace (H.hodgeBigrading q)`, `⟨u, w⟩ := ∫_X u ∪ w` on
`H^{2p} × H^{2(n−p)}`, `Rad := {u ∈ A_p : ∀ w ∈ A_{n−p}, ⟨u, w⟩ = 0}` (W20 (c) with `S := A_{n−p}`).
* **The full pairing has no radical.** For smooth projective `X` the cup pairing `H^{2p} × H^{2(n−p)}` is perfect (Poincaré duality). So W20's
  `InRadical B u` for the GENUINE pairing never holds with `u ≠ 0`; the geometric obstruction is only the restricted one (`S := A_{n−p}`).
* **Theorem (paper: Poincaré duality + Hodge decomposition; `classical-unimplemented`).** Assume `A_q ⊆ Hdg_q` for `q = p, n−p` (see (d)).
  Then the pairing `Hdg_p × Hdg_{n−p} → ℚ` is nondegenerate and `Rad = 0 ⇔ Hdg_{n−p} = A_{n−p} ⇔ ChartHodgeStatement V H (n−p)`.
  Proof. `(Hdg_{n−p})^⊥ ∩ H^{2p}` has dimension `b_{2p} − h^{n−p,n−p} = b_{2p} − h^{p,p}` (PD, Hodge symmetry) and contains `⊕_{(r,s)≠(p,p)} H^{r,s}`
  (Hodge orthogonality), which has that dimension; so it equals it and `Hdg_p ∩ (Hdg_{n−p})^⊥ = 0`. Hence `Hdg_p → Hdg_{n−p}^*` is an isomorphism and
  `Rad = 0 ⇔ Hdg_{n−p}^* → A_{n−p}^*` is injective ⇔ `A_{n−p} = Hdg_{n−p}`. ∎
* **Consequences.** (1) If Hodge holds at grade `n−p`, then for EVERY `B` with `cl B ≠ 0` there is an actual `Θ` of grade `n−p` with
  `⟨cl B, cl Θ⟩ ≠ 0` — the pairing read is never obstructed and (P) of W4 holds. (2) Conversely, a nonzero `cl B ∈ Rad` is an actual (hence Hodge)
  class annihilated by all actual classes of grade `n−p`; by the theorem it forces `A_{n−p} ⊊ Hdg_{n−p}`: a COUNTEREXAMPLE to the Hodge conjecture
  at `(X, n−p)`. None is known. So the "radical obstruction to pairing reads" is not an independent obstruction: it is implied by, and weaker
  than, the failure of Hodge. Label: pairing reads PROVED-PAPER (unobstructed under Hodge at `n−p`); the existence of an obstructed `X` is OPEN.
* **Known radical-free cases.** `p = 1` (every `X`, `n ≥ 2`): `A₁ = Hdg₁` by Lefschetz (1,1) and the Hodge index form `(β,γ) ↦ β·γ·h^{n−2}` on `NS_ℝ` is
  nondegenerate, so `Θ := γ · h^{n−2}` (a complete-intersection curve) reads any nonzero `β`. `n = 2` (every `p`): Hodge holds on surfaces.
  `X` with `p = 0` or `p = n`: trivial (`Θ = X`, resp. a point).
* **The brief's witnesses do not work (and cannot, by the theorem).** Supersingular elliptic curve: no such curve over ℂ (supersingularity is
  characteristic `p`); over ℂ `Hdg₁(E) = ℚ[pt] = A₁`. Abelian surface with `α = pr₁*[pt]`, `α² = 0`: `α` is isotropic, not radical —
  `⟨α, pr₂*[pt]⟩ = ∫_{pt×pt} 1 = 1 ≠ 0`; moreover `∫` on `Hdg₁` of a surface has signature `(1, ρ−1)`, nondegenerate, so `Rad = 0` on every surface.
  W31's `α = pr₁*[pt]` on `E₁×E₂×E₃` (`p = 1`, `n = 3`): `⟨α, E₁×{0}×{0}⟩ = ∫ pr₁*[pt]·pr₂*[pt]·pr₃*[pt] = 1 ≠ 0`; it is pairing-probeable (W31's
  issue there was the trace detector, not the pairing).
* **General reads.** If Hodge fails at `n−p` and `cl B ∈ Rad`, a read `r` with `r (cl B) ≠ 0` still exists (`exists_read_of_ne_zero`), and the
  deliverable survives iff some such `r` has `r ⊗ cl c` realized. Realizable reads known to us: pairing reads (via the compiler (S), REDUCED) and
  graph reads (`graphRealized`: `f_* v = ρ(v) cl c` only when `f_* H^{2p} ⊆ ℚ cl c`). Neither is guaranteed on `Rad`. Verdict: OPEN, and exhibiting
  the obstruction requires a Hodge counterexample; exact input below.

### (d) Pins — handled in Lean vs. unstated G0 assumptions
| item | status | where |
|---|---|---|
| multiplicities of actual cycles under `cl` and under the point identity | HANDLED (linearity) | `Stage2G.lean:134-137`; `GLMS38W00.lean:56-63` |
| singular support of an actual cycle | HANDLED by construction (datum is a function on points) | `Stage2D.lean:42-44` |
| `range (H.cycleClass p) ⊆ rationalHodgeSubspace (H.hodgeBigrading p)` ("cycle classes are Hodge") | UNSTATED — not a field of the data; a hypothesis in every owner use | `Stage2G.lean:126-137`; `GSTSOriginalWord.lean:38,66,95,174,189` |
| left multiplicity / fibre length in the action of a non-graph letter | UNSTATED (graph-type convention) | `FiniteClosedCorrespondence.lean:123-148` |
| class of a non-reduced subscheme = class of its fundamental cycle | UNSTATED convention (no subscheme-level `cycleClass`) | `Stage2D.lean:42-44` |
| connectedness / irreducibility of `V.X` | NOT assumed anywhere in the deliverable chain | `GSTProjectiveOverC.lean:75-79` |
| decomposition of `H^{2p}(X)`, `hodgeBigrading`, `range cl` over components | UNSTATED (no Künneth / disjoint-union lemma found) | `Stage2G.lean:77-85, 126-137` |
| cup pairing, Poincaré duality, Hodge orthogonality | NOT in Lean (`classical-unimplemented`, W4 §2) | — |

## Lean file
None (paper assignment; no new Lean).

## What remains (exact statement, every quantifier)
* **(U)** For every `V`, every `H : HodgeBigradedBettiData V`, every `p`, and every decomposition `V.X = ⊔_{i ∈ I} X_i` into connected components:
  there are subspaces `E_i ⊆ RationalSingularCohomology H.analytification (2*p)` with `⊕_{i∈I} E_i = ⊤`, `H.hodgeBigrading p` preserving each `E_i`,
  and `∀ i, ∀ Z ∈ codimensionCycles X_i p (as a cycle on V.X), H.cycleClass p Z ∈ E_i`. (G0 input; `classical-unimplemented`.)
* **(H-cl)** For every `V`, `H`, `p`: `LinearMap.range (H.cycleClass p) ≤ rationalHodgeSubspace (H.hodgeBigrading p)`. (Needed for the theorem of (c); the
  deliverable assumes it only for `c`.)
* **(P)** For the given `B` with `cl B ≠ 0`: `∃ Θ ∈ codimensionCycles V.X (n−p), ∫_X (H.cycleClass p B) ∪ (H.cycleClass (n−p) Θ) ≠ 0`. Under (H-cl) and
  `ChartHodgeStatement V H (n−p)` this holds for every such `B` (paper). Without Hodge at `n−p`: OPEN, equivalent to `cl B ∉ Rad`.
* **(S-cross)** For every read `r` with `r (H.cycleClass p B) ≠ 0`: is `r ⊗ H.cycleClass p c` the `cohomologyOperator` of some `W : RealizedCorrespondenceWord V H p`?
  Known: yes for pairing reads under the compiler (W4 (S), REDUCED); for radical `cl B` and cross-component `c`: OPEN.
* **(L)** The owner's convention: for every finite-left carrier `K`, `K.nativePointImage p x` equals the cycle `pr_{2*} pr_1^* [x]` — FALSE on paper for
  `C = {y² = x} ⊂ P¹ × P¹` at `p = 1` (`1` vs `2`). Either restrict letters to graph type, or weight `targetAtomPresentation` by `pointResidueWeight K.left z` too.
