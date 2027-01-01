# W8 — The forced conormal rank jump built on an actual X, and cancellation broken without a matching column

Labels: PROVED-CI · LEAN-UNCHECKED · PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN.
Read: `BRIEF-038.md`, `universal-construction/FOR-DOT.md` (83 lines), `W10-conormal-rank-jump.md`, `W11-expected-codim.md:205-214`,
`W29-nonsplit-audit.md:44-56`, `W02-dot-finite-left.md`, `W3-complementary-probe.md`, `W4-mixed-inputs.md`. Owner Lean quoted from the
working tree (read-only). Arithmetic CHECK (not a proof): pairing on `H⁴((P¹)⁴)` with `python3 -I` (below). No Lean written.

## Assignment
(1) quote FOR-DOT's rank-jump argument with its exact geometric hypotheses and say what owner Lean constructs; (2) build the cut on a concrete
`X` with components, classes, intersection numbers; (3) choose the read `r` FIRST, compute `r (cl Z_i)`, break cancellation (or prove it
unavoidable) with no preselected matching column; (4) link to the deliverable and state exactly what is missing.

## Answer in one sentence (PROVED-PAPER on the instance; REDUCED for the deliverable)
On `X = (P¹)⁴` (`n = 2p = 4`, `p = 2`) the centre `C = {pt}×P¹×P¹×P¹` and ONE conormal section `σ = (b₀c₀+b₁c₁)d₀` of `I/I²⊗O(1,1,1)` force
FOR-DOT's rank drop `c = 1 → c−1 = 0` exactly on a two-component cut `Z = Z₁ ∪ Z₂` with `cl Z₁ = h₁h₄`, `cl Z₂ = h₁h₂+h₁h₃`; the
component-independent polarization read `r = ⟨·, h²⟩` (chosen before any component is known) gives `r (cl Z₁) = 2`, `r (cl Z₂) = 4`,
`r (cl Z) = 6` — nothing cancels; the cancellation FOR-DOT/W11 warn about is real but is a cancellation BETWEEN components for a detector
(`q = ⟨·, h₂h₃−h₂h₄⟩`: `1, −1, 0`) that kills the ambient class, and it is broken by the component alone; `B := Z₁`, `c := S₃₄`
give the deliverable ON THIS `X` with a word made of six owner graph carriers, reduced to three named inputs.

## Exact statements relied on (file:line, quoted)
- `FOR-DOT.md:8-11`: "DOT's same-support route needs a center `C` of codimension `c < p` and a codimension-`p` prime `W ⊂ C` at which the
  conormal rank drops. The candidate produces the rank-drop locus without consulting any detector".
- `FOR-DOT.md:13-17`: rows `G : Fin c → homogeneous forms on X` (`C = V(G_0,…,G_{c-1})`), `H' : Fin (p-c) → homogeneous forms on C`,
  `J_m := (G_0,…,G_{c-2}) + G_{c-1}·(G_0,…,G_{c-1}, H'_0^m, …, H'_{p-c-1}^m)`.
- `FOR-DOT.md:19-25`: "`I² ⊆ J_m ⊆ I`" (F1), "`V(J_m) = V(I)`" (F2), "the fiber rank of `J_m/I²` drops from `c` to `c − 1` exactly on the
  prescribed cut `V(H') ∩ C`, of codimension `p − c` in `C`, hence grade `p` in `X`" (F3; "a check, not a proof").
- `FOR-DOT.md:24-25`: "the rows are chosen by `proper_family e f ∅ c`, whose type carries no detector, ticket or hit".
- `FOR-DOT.md:29-34`: still needed: "the regularity input `RegularAt` at grade `p` and the conormal basis at each `W_i`", "the dimension
  input `htopC`", "an isolated difference read", "`ForcedJumpAcquisition`: some component `W_i` … has `q (cl [W_i]) ≠ 0` for an independent
  detector `q`", "equivalent in strength to the chart Hodge statement".
- `FOR-DOT.md:36-37`: "a detector killing the ambient class forces `Σ_i e_i q([W_i]) = 0`; a one-component forced bank is blind to such
  detectors". Same in `W11-expected-codim.md:209-211`: "visibility can only occur in opposite-signed pairs".
- `W29-nonsplit-audit.md:51-52`: "both sheets are transverse complete cuts of one multidegree, so `[Z₊] = [Z₋]` and `Δ = [Z₊] − [Z₋] = 0`.
  An anti-invariant detector sees nothing."
- `W10-conormal-rank-jump.md:196-202` (Lemma C(i)): "for `l = 1` this is `s = p − 1` sections … `D_{c−1}` has expected codimension
  `p − c` for EVERY `c < p` … The corank-1 jump at grade `p` is therefore forced by `p − 1` general high-twist conormal sections from a
  center of ANY codimension `c < p`." And `:126` `w_{p,c,l} = Σ_{j=0}^{l−1} binom(p−c+l, j)`.
- OWNER `GSTNativeProperFamily.lean:40-48` `theorem proper_family (f : X ⟶ Spec (.of K)) [Smooth f] (S : Finset X) (p : ℕ) … ∃ G : Fin r →
  MvPolynomial σ K, (∀ i,(G i).IsHomogeneous N) ∧ (∀ i,G i-F i ∈ (…vanishingIdeal t).toIdeal^2) ∧ (∀ x∈globalCut e G, (r : ℕ∞) ≤ Order.coheight x)`.
- OWNER `GSTNativeActualNormalDimension.lean:60` `actual_stalk_regular`, `:79` `actual_stalk_exact_normal_parameters` (regular stalk of dim `p` with `p` parameters).
- OWNER `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78` `structure FiniteClosedCorrespondence V` (`leftFiber_finite : ∀ x : V.X, …Finite`);
  `:120-130` `targetAtomPresentation` (`by_cases hz : Order.coheight (K.right z) = p` → `Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight …)`, else `0`);
  `:143` `nativePointImage`; `:231` `def graphCorrespondence`, `:247-249` `graphCorrespondence_left … = 𝟙 V.X`.
- OWNER `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231` `RealizesAmbientOnPoints`; `GSTSWordFusion.lean:48` `letter i := (f i).smulRight (v i)`,
  `:557-560` `transferPair g c` with `cohomologyOperator := g.smulRight (H.cycleClass p c)`.

## Result

### 1. The rank-jump argument and its hypotheses (PROVED-PAPER on the instance; nothing of F3 is in owner Lean)
Instantiated with `c = 1` (one row): `I = (G₀)`, `I² = (G₀²)`, `J_m = G₀·(G₀, H'^m) = (G₀², G₀H'^m)`, so `J_m/I² = G₀·(H'^m)/(G₀²) ≅ (H'^m)·O_C ⊂ O_C`
(via `G₀f ↦ f mod G₀`). Its fibre at a point of `C` has rank `1` where `H' ≠ 0` and rank `0` where `H' = 0`: the drop `c → c−1` is exactly
`V(H')∩C`, of codimension `p−c = 1` in `C`. This is FOR-DOT's F1–F3 for `c = 1` — the general case is W10 §2 (local law, GLM-INFERENCE).
Weight at each component: `w_{2,1,1} = binom(2,0) = 1`, so `Q(J) − Q(I) = −Σ_i q([Z_i])` (W10 `:127`).

| hypothesis | where it lives | status |
|---|---|---|
| rows from `proper_family e f ∅ c` (no detector in the type) | `GSTNativeProperFamily.lean:40-48` | CONSTRUCTED (owner) — on the instance `G₀ = a₁`, `C = V(a₁)` |
| regular stalk of grade `p`, `p` normal parameters (`Jump` of W10 §1) | `GSTNativeActualNormalDimension.lean:60, 79` | CONSTRUCTED (owner); not instantiated here |
| `C` smooth with locally free conormal; `I² ⊆ J_m ⊆ I`; `√J_m = I`; rank drop on `V(H')∩C` | — | ASSUMED in general (FOR-DOT "a check, not a proof"); PROVED here by hand for `c = 1` |
| `s = p−1` general sections, `D_{c−1}` of expected codimension `p−c`, nonzero Porteous class (W10 Lemma C(i)) | `hPorteous` is SUPPLIED in `gst_all_codimension_determinantal_chern_extraction` (W10 §4) | ASSUMED (genericity "NOT owner-native", W10 `:167-168`); here `D₀ = V(σ)` is written explicitly |
| blow-up `Bl_{J}X`, push `π_*`, the mixed push law | `proper_blowup_mixed_push` takes the push as a hypothesis (`GSTUniversalResolvedSupportHodge.lean:2638`) | ASSUMED; NOT USED below (the read is taken on the cut itself, not on `π_*E^p`) |
| `q([W_i]) ≠ 0` for an independent detector (`ForcedJumpAcquisition`) | — | PROVED on the instance for the polarization read (§3); OPEN in general (equivalent to the chart Hodge statement) |
| honest `cl (at x) = [W_x]` for the owner's free `cycleClass` | — | ASSUMED (W02 G8) |

### 2. The cut on `X = (P¹)⁴` (PROVED-PAPER; numbers CHECKED)
`X = P¹_a×P¹_b×P¹_c×P¹_d`, `n = 4`, `p = 2`, `c = 1`. `h_i` = class of `{pt}×…×P¹×…×{pt}` (live coordinate `i`); `h_i² = 0`, `∫ h₁h₂h₃h₄ = 1`.
`H⁴(X) = ⊕_{i<j} ℚ h_ih_j` (rank 6), pairing `⟨h_ih_j, h_kh_l⟩ = 1` iff `{i,j}∩{k,l} = ∅`, else `0` (CHECK: 6×6 matrix, all entries 0/1 as stated).
Centre `C := S₁ = {a₀}×P¹×P¹×P¹ = V(a₁)`, `cl C = h₁`, smooth, codimension `c = 1 < p = 2`; `I/I² = O_C(C) = O_C` (a fibre of `pr_a`), `L = O(1,1,1,1)`,
`E⊗L = O_C(1,1,1)`. ONE section (`s = p−1 = 1`, W10 Lemma C(i)): `σ := (b₀c₀+b₁c₁)·d₀ ∈ H⁰(O_C(1,1,1))`, degree `d = 1`.
Forced cut `Z := D₀(σ) = V(σ) ⊂ C`, codimension `1` in `C`, grade `p = 2` in `X`, Porteous class `c₁(E⊗L) = h₁(h₂+h₃+h₄)`.
Mutation: `J_m = (a₁², a₁σ^m)`; rank `1 → 0` exactly on `Z` (§1).
Components (both smooth, both isomorphic to `P¹×P¹`, reduced, multiplicity `1`):
* `Z₁ := {a₀}×P¹×P¹×{d₀}` = `V(d₀)∩C`, `cl Z₁ = h₁h₄`;
* `Z₂ := {a₀}×{b₀c₀+b₁c₁ = 0}×P¹_d` = `V(b₀c₀+b₁c₁)∩C`, `cl Z₂ = h₁(h₂+h₃)` (a smooth (1,1) curve in `P¹_b×P¹_c` times `P¹_d`).
Total `cl Z = h₁h₄ + h₁h₂ + h₁h₃ = h₁(h₂+h₃+h₄)` ✓ (the ambient class). `Z₁∩Z₂ = {a₀}×Γ×{d₀} ≅ P¹` (a curve; the two surfaces are
transverse there, so `Z` is reduced with multiplicity `1` on each) and `⟨cl Z₁, cl Z₂⟩ = 0` (index sets share `1`, `h₁² = 0`). Actual codimension-2 points: `x₁ := η_{Z₁}`, `x₂ := η_{Z₂}`; `Z = at x₁ + at x₂`.
Why not the suggested blow-ups: at `p = 2` on `Bl_{pt}P²` the cut is a 0-cycle and `H⁴` has rank 1 (every component has the same class —
cancellation cannot occur and nothing can be detected), and no blow-up push-forward exists in owner Lean (FOR-DOT `:52-57`).

### 3. Breaking cancellation with the read chosen FIRST (PROVED-PAPER; numbers CHECKED)
Read, fixed before the components are known — the polarization read of the brief's `n = 2p`: `h := h₁+h₂+h₃+h₄`, `Θ := h²` (actual, grade
`n−p = 2`), `r := ⟨·, Θ⟩`. It uses only `X` and `L`, not `C`, not `σ`, not the components.
`r (cl Z₁) = ⟨h₁h₄, h²⟩ = 2`, `r (cl Z₂) = ⟨h₁h₂+h₁h₃, h²⟩ = 4`, `r (cl Z) = 6` (CHECK). Every component is seen, with the same sign:
**for an effective cut there is no cancellation against the polarization read** — the FOR-DOT constraint is void for it.
The constraint is real for a detector that kills the ambient class, and here is the witness (exhibited, NOT used): `q := ⟨·, h₂h₃−h₂h₄⟩`
gives `q (cl Z₁) = 1`, `q (cl Z₂) = −1`, `q (cl Z) = 0` (CHECK): `Z₁` and `Z₂` are an opposite-signed pair in `q`, exactly
`W11:209-211`. The pair is `+1/−1` because both components are complete cuts of `C` of multidegree `(0,1,1,1)`-type — the mechanism of
`W29:51-52` (`[Z₊] = [Z₋]`, here `cl Z₁ ≠ cl Z₂` but `q (cl Z₁) = −q (cl Z₂)`). Breaking it needs no matching column: take `B := Z₁`
(the component), not `Z`; then `q (cl B) = 1 ≠ 0` for `q` too. A read `Σθ_{kl}⟨·,h_kh_l⟩` sees `Z₁` iff `θ₂₃ ≠ 0` (CHECK: the only
coordinate read seeing `Z₁` is `⟨·,h₂h₃⟩`, the class of the complement of `Z₁`'s support) and sees `Z₂` iff `θ₂₄+θ₃₄ ≠ 0`; selecting
`θ₂₃ ≠ 0, θ₂₄+θ₃₄ = 0` after seeing the components would be a matching column. It is not what is used: `r = ⟨·,h²⟩` has `θ_{kl} = 2`
for all six pairs, fixed before the cut is computed.
Verdict on "(3)": NOT OBSTRUCTED. Cancellation is unavoidable only for the pair `(Z, q)` with `q (cl Z) = 0`; it is avoided by (i) any read
with `r (cl Z) ≠ 0` (polarization) and (ii) reading a component instead of the cut. What the exponent `m` does not change: `r (cl Z_i)` is
independent of `m` (`m` changes lengths, not classes; FOR-DOT `:31`).

### 4. Link to the deliverable (REDUCED on this `X`; an INSTANCE, not the deliverable for an abstract `V.X`)
Output `c := at x_c`, `x_c := η_{S₃₄}`, `S₃₄ = {pt}×{pt}×P¹×P¹`, `cl c = h₃h₄ ≠ 0`, of type (2,2) (algebraic), Hodge.
`B := at x₁` (so `cl B = h₁h₄`), `r (cl B) = 2 ≠ 0`.
Word (PROVED-PAPER): for a 2-subset `U ⊂ {1,2,3,4}` let `φ_U : X → X` keep the coordinates in `U`, put them in positions `3,4`, and send the
others to the base point; `φ_U(X) = S₃₄`, and `φ_{U*}(h_ih_j) = h₃h₄` if `{i,j} = U`, `0` otherwise (all other `S_{ij}` map to a curve or a point).
Hence `K_U := graphCorrespondence φ_U` (owner, FCC:231) has `Φ_{K_U}(at x) = [W_x]·h_{U^c} · at x_c` for every actual codimension-2 point
`x = η_W`: the left fibre over `η_W` is the single point `(η_W, φ_U(η_W))`; if `φ_U|_W` is generically finite onto `S₃₄` its image point has
coheight `2` and the weight is `[κ(W):κ(φ_U W)] = [W]·h_{U^c}`; otherwise the image point has coheight `> 2` and the owner's own
`targetAtomPresentation` (FCC:126) returns `0`, matching `[W]·h_{U^c} = 0`. Since `h² = 2Σ_{i<j} h_ih_j` and every 2-subset occurs as `U^c`,
`W := 2·Σ_{i<j} K_{(ij)^c}` is a ℚ-combination of six owner graph carriers with, on every actual codimension-2 point,
`(realizedWordPair W).cohomologyOperator (cl x) = 2Σ_{i<j} ([W_x]·h_ih_j) • cl c = ⟨cl x, h²⟩ • cl c = r (cl x) • cl c`.
Check: `x₁`: `2·(1+1)·h₃h₄ = 2h₃h₄ = r(cl B)•cl c` ✓; `x₂`: `4h₃h₄` ✓; `x_c`: `2h₃h₄` ✓; `x = η_{S₁₂}` (`cl = h₁₂`): `2h₃h₄` ✓.
So on `X = (P¹)⁴` EVERY linear read is realized with the output `c` (all six matrix units `⟨·,h_kh_l⟩ ⊗ h₃h₄` are graph letters), and the
deliverable holds for every `B` with `cl B ≠ 0`: pick `r` with `r (cl B) ≠ 0` (W3 §3 (LI) holds on this `X`, `Blocked` is vacuous here).

## Lean file (if any)
None (assignment is the report only). Candidate statements: `φ_{U*}`-law above; `graphCorrespondence φ_U` point action; the pairing table of §2.

## What remains (exact statement, every quantifier)
1. (G8, INPUT) For the owner's `V`, `H` and every actual codimension-`p` point `x`: `H.cycleClass p (codimensionPointCycle V.X p x) = [W_x]`
   (honest fundamental class). For a FREE `cycleClass` nothing in §4 is provable; §4 is a statement about honest Hodge data.
2. (INSTANCE, LEAN-UNCHECKED, not written) There is `V : SmoothProjectiveComplexScheme` with `V.X ≅ (P¹)⁴` and honest `H`, the six
   `φ_U : V.X ⟶ V.X` and `K_U := graphCorrespondence φ_U : FiniteClosedCorrespondence V` satisfy
   `∀ x : CodimensionPoint V.X 2, K_U.nativePointImage 2 x = (Scheme.Hom.residueDegree …) • codimensionPointCycle V.X 2 x_c` with the
   scalar equal to `[W_x]·h_{U^c}` (contracted ⇒ `0`).
3. (G7, INPUT — W02 §4 item 1, W3 (LI)/(S)) From `K.RealizesAmbientOnPoints (r.smulRight (H.cycleClass p c))` produce
   `∃ Ww : RealizedCorrespondenceWord V H p, (realizedWordPair Ww).cohomologyOperator = r.smulRight (H.cycleClass p c)` for
   `r = ⟨·, h²⟩`; the owner's `transferPair` (`GSTSWordFusion.lean:557-560`) packages it, the supplying lemma was not found (W02 G7).
4. (GENERAL `X`, REDUCED to W4 (P)/(S)) The instance does not deliver on an abstract `V.X`: there one needs (P) `∃ Θ` actual of grade `n−p`
   with `⟨cl B, cl Θ⟩ ≠ 0` — the polarization read `h^{n−p}` kills every primitive class (W02 §3, W4 §5(ii)) — and (S) a realized word for
   `⟨·, cl Θ⟩ ⊗ cl c`, which on `(P¹)⁴` is supplied by graphs because `X` is a product; on a general `X` no such morphism is constructed.
5. (SOURCE SIDE, OPEN) On a general `X` the forced cut `D_{c−1}` is effective, so §3's "no cancellation for `r = ⟨·,h^{n−p}⟩`" persists
   for the components of the cut; but whether `h^{n−p}` sees the DETECTED class (i.e. `⟨cl Z_i, h^{n−p}⟩ ≠ 0` with `h^{n−p}` replaced by
   an algebraic `Θ` when the piece is primitive) is the chart Hodge statement — unchanged by the rank jump, as FOR-DOT `:32-34` says.
