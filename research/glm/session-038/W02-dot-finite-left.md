# W02 — DOT's finite-left product proof: steps, geometry checklist, positive cases (GLM worker 2, session 038)

Labels: PROVED-CI · LEAN-UNCHECKED · PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN.
Read: `git show c928fd7` (one file: `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md`, 136 lines) and `git show b5ca9ad`
(one file: `.../2027-01-01-1223-ist.md`, 85 lines). **`b5ca9ad` is NOT an ancestor of HEAD `dd622a9b`** (read anyway). The
finite-left product is c928fd7 §1, lines 11–13. b5ca9ad contains NO finite-left product (it is cyclic covers, conductors,
orbit monodromy, syzygies, Laurent gluing); nothing in it bears on this assignment. Owner Lean quoted from the working tree.
`git show` line numbers are cited as `c928fd7:L`; owner files as `File:line`.

## Assignment
(1) step list of DOT's finite-left product with file:line; (2) checklist: constructed on the ORIGINAL `V.X` in owner Lean, or assumed;
(3) which items OUR deliverable needs; (4) positive cases with the arithmetic and the point identity checked by hand.

## Answer in one sentence (REDUCED)
DOT's product is a SOURCE construction (it manufactures a Hodge class `v = π_*M^p` as the output of a rank-one operator
`θ⊗v`, `θ = ∫(·)H^p`); our deliverable has `c` SUPPLIED, so the product itself is not needed — what is needed from DOT's text
is only the "compiler" half (`universal-strict-converse.md` §3: realize `θ⊗cl c` by a finite-left carrier), and that half is
**assumed** in owner Lean for every carrier that is a genuine finite cover on the left, while for GRAPH-type carriers it is
**constructed** (`graphCorrespondence`), which already yields positive cases on `P¹×P¹`, `C₁×C₂`, `P^n`.

## Exact statements relied on (quoted)
- c928fd7:L11 "Let B=Bl_I X, π:B→X, finite f:B→P^{2p} with M=dπ*H−E, g:X→P^{2p} finite with g*O(1)=d_g H. Full scheme-theoretic
  weighted C=B×_{P^n}X, maps a=πh,b. g finite flat since equidim smooth X,P^n" · "Actual cycle class of full C in B×X is
  cap (f×g)^*[Δ_{P^n}], actual projective cell diagonal Σ h^i⊗h^{n−i}. All multiplicities included".
- c928fd7:L12 "Push after b*x, degree2p; only i=p term integrates, hence ALL actual rational middle cohom a_*b^*(x)=d_g^p (∫_X xH^p) · π_*M^p."
- c928fd7:L13 "This is canonical rank-one action, not point-compatible phantom; individual selected phase need not have this full operator.
  V=π_*M^p is actual weighted p-cycle ... Strict reduced-fiber licence of literal C not automatically paid (branch lengths/image
  collapse); use standard existing actual auxiliary-P finite-left compiler with θ=H^p and full actual V to realize same rank-one strict word."
- c928fd7:L9 "Existing universal-strict-converse §§3–4 finite-left compiler realizes rank one with actual source and actual complementary probe".
- `universal-strict-converse.md:126-183` (§3): "The FINAL carrier K of §2 thus individually realizes R_(E,Z)(α) = (∫_X α c_m(E)) cl(Z)
  on all point atoms for the canonical Betti map" (:167-169); "every rank-one operator defined using an algebraic complementary probe
  and an algebraic source is in the rational strict word span" (:178-180).
- Owner: `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78` `structure FiniteClosedCorrespondence V` (`leftFiber_finite :
  ∀ x : V.X, ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite`); `:120-130` `targetAtomPresentation`
  (`Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight K.right z)` if `coheight (K.right z) = p`, else `0`); `:134-139` `transition`;
  `:143-148` `nativePointImage`; `:231-244` `graphCorrespondence`.
  `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237` `RealizesAmbientOnPoints K T := ∀ x, H.cycleClass p
  (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`. `GSTSOriginalWord.lean:19-22` `licensed`.
  `GSTClassicalHodgeProjectivePointTransport.lean:54` `pointResidueWeight f x = (Scheme.Hom.residueDegree f x : ℚ)`.

## Result

### 1. Step list (c928fd7 §1). Supplied / constructed / assumed named for each step
| # | step | source | kind |
|---|---|---|---|
| S1 | `X` smooth projective, `n = 2p`, ample `H`; centre `I ⊂ X`, `π : B = Bl_I X → X`, `E` exceptional | L11 | SUPPLIED (assumed) |
| S2 | `f : B → P^{2p}` FINITE with `f*O(1) = M = dπ*H − E` | L11 | ASSUMED (no degree `d`, no proof that `|dH−E|` is base-point-free and finite; for `I = ∅` it is an embedding by `dH`, fine; for `I ≠ ∅` unverified here) |
| S3 | `g : X → P^{2p}` finite with `g*O(1) = d_g H`; "g finite flat since equidim smooth X,P^n" | L11 | ASSUMED (the reason given is wrong as stated: equidimensionality gives generically finite, NOT finite; a generic projection of an `n`-fold to `P^n` contracts a subvariety in general) |
| S4 | `C = B ×_{P^n} X` (scheme-theoretic, weighted), `a = π∘h`, `b` | L11 | CONSTRUCTED (fibre product) |
| S5 | `[C] = (f×g)^*[Δ] = Σ_{i+j=n} M^i · g^*h^j`, "all multiplicities included" | L11 | ASSUMED classical (Segre class of the diagonal; no diagonal/Segre object in owner Lean per FOR-DOT §2.4) |
| S6 | `a_* b^*(x) = d_g^p (∫_X x H^p) · π_*M^p`: only `i = p` survives because `b^*x · g^*h^{n−i}` lives in degree `2p + 2(n−i)` | L12 | PROVED-PAPER (one-line degree count; re-derived below) |
| S7 | `v := π_*M^p` is an actual weighted `p`-cycle on `X`; `x ↦ θ(x)·v`, `θ = d_g^p ∫(·)H^p`, is rank one | L12–13 | CONSTRUCTED as a class; Hodge because algebraic |
| S8 | Literal `C` is a finite-left carrier | — | FALSE in general (see G4); DOT withdraws it at L13 |
| S9 | Replace `C` by the auxiliary-`P` determinantal carrier of `universal-strict-converse.md` §3, "with θ=H^p and full actual V" | L13 | ASSUMED (compiler; nothing of it in owner Lean) |

Re-derivation of S6 (PROVED-PAPER): `[C] = Σ_i M^i · g^*h^{n−i}`; `b^*(x)` multiplies the `X`-factor, so the `X`-part is
`x · (d_g H)^{n−i}`, of degree `2p + 2(n−i)`, which is zero unless `n − i = p`; then `∫_X x·d_g^p H^p = d_g^p ∫ x H^p` and the
`B`-part `M^p` is pushed by `π`. Hence `θ` detects ONLY the `H^p`-component of `x`: `θ(y) = 0` for every primitive `y` of middle
degree (primitive = kernel of `L`, so `y·H^p = 0`).

### 2. REQUIRED GEOMETRY — checklist: constructed on the ORIGINAL `V.X` in owner Lean, or assumed
Owner carriers are all built as `FiniteClosedCorrespondence` literals. I grepped every `leftFiber_finite :=` / `left_isFinite :=`
literal in owner Lean (pin = working tree): `FiniteClosedCorrespondence.lean:237` (graph), `GSTBlockPairCorrespondenceAbstract.lean:423`
(pair of closed immersions), `SchemeFiniteCorrespondenceFirewall.lean:57,128`, `StrictGraphCorrespondence.lean:43` (graph of a finite
endomorphism), `FiniteClosedCorrespondenceTranspose.lean:116`, `GSTFinitePointShiftWord.lean:494` and `GSTTwelvePointFoldWord.lean:513`
(single point-pairs; left fibre is `{x}` or `∅`). **No owner term builds a carrier that is a finite cover of degree > 1 on the left.**

| id | item | status on the original `V.X` in owner Lean |
|---|---|---|
| G1 | `Bl_I X → X` and a FINITE `f : Bl_I X → P^{2p}` (S2) | ASSUMED. DOT pins `GSTNativeSingularFiniteProjection.actual_singular_finite_projection:110` (c928fd7:L3) — DOT's citation, I did not open the file; no blow-up push-forward exists (FOR-DOT §2.4) |
| G2 | a FINITE `g : X → P^{2p}` with `g*O(1) = d_g H` (S3) | ASSUMED; nothing grepped constructs a finite map `V.X → P^n` |
| G3 | `[C] = (f×g)^*[Δ]`, Segre diagonal, push with multiplicities (S5–S6) | ASSUMED; cohomological, never on `codimensionCycles` |
| G4 | literal `C` has finite left fibres (S8) | OBSTRUCTED. For `x` in the centre, `π^{-1}(x) ≅ P^{c−1}`, and `h^{-1}(π^{-1}(x))` is finite over it, so has dimension `c − 1 ≥ 1` when `c ≥ 2`: `a : C → X` has positive-dimensional fibres. DOT concedes this (L13) |
| G5 | the compiler carrier: rank-drop locus `D ⊂ X×P`, finite flat over `X` (usc §3 :128-152) | ASSUMED. The structure `FiniteClosedCorrespondence` exists (FCC:72-78); no instance of this shape is constructed |
| G6 | weight: the owner records `[κ(z) : κ(right z)]`, the residue degree of the RIGHT projection, set-theoretically (FCC:120-130, Transport:54); it is not a length | CONSTRUCTED (definition). DOT's `a_*b^*` uses scheme lengths ("all multiplicities included"); the two agree only if the compiler's fibres are reduced. ASSUMED |
| G7 | point identity in the owner's form: `K.RealizesAmbientOnPoints T` (Operator:231-237) | CONSTRUCTED as a definition; a lemma producing a `RealizedCorrespondenceWord` with `cohomologyOperator = T` from it is NOT found in owner Lean (W21 §6 names it `graphRealized`, "SUPPLIED spine field") |
| G8 | honest `cl` on atoms: `cl (at x) = [W_x]` (fundamental class of the closure) | ASSUMED for the owner's free `cycleClass` (W21 §0.7, (R4) OPEN) |
| G9 | a read `r` given by pairing with an algebraic class (`⟨· ∪ [V], [X]⟩`) as a `RationalSingularCohomology →ₗ[ℚ] ℚ` term | NOT FOUND in the files I read; OPEN |

### 3. Which items OUR deliverable needs
Our deliverable: given SUPPLIED actual `B c` with `cl B ≠ 0`, `cl c ≠ 0` Hodge, produce ONE read `r` with `r (cl B) ≠ 0` and ONE word `W`
with `W (cl x) = r (cl x) • cl c` for every actual codimension-`p` point `x`.
- NEEDED: G6 (weights), G7 (word from the point spec), G8 (honest `cl` on atoms), G9 (the read as a term), and G5 **only if** the
  realizing carrier has to be a genuine left cover.
- NOT NEEDED: G1, G2, G3, G4 and the whole of S1–S8. They exist to MANUFACTURE the output class `v = π_*M^p`; in our problem
  `cl c` is supplied. DOT's default probe `θ = ∫(·)H^p` is also not usable as a general `r`: it vanishes on every primitive class,
  so `r (cl B) = 0` whenever `cl B` is primitive (for instance the natural `B = V − H` of §4 below).
- Why graph-type carriers suffice for a positive case: the point identity is exactly `RealizesAmbientOnPoints K (r.smulRight (cl c))`,
  and `graphCorrespondence` is an owner constructor whose point action is known (W21 §3, W22 T3).

### 4. Positive cases (arithmetic written out; "actual point" = a point of `V.X` of coheight `p`, i.e. the generic point `η_W` of an
irreducible closed `W ⊂ X` of codimension `p`; "actual cycle" = finite ℚ-combination of `at x = codimensionPointCycle V.X p x`).
Closed points have coheight `n`, so at `p < n` they are NOT codimension-`p` points and `c` cannot be a closed point. At `n = 2p`
the top grade `p = n` is impossible unless `p = 0`; so "c = a point" can only mean `c = at x` for a codimension-`p` point `x`.

Conventions: `H := [P¹×{pt}]` (fibre of `pr_b`), `V := [{pt}×P¹]` (fibre of `pr_a`); `H² = V² = 0`, `H·V = 1`.

**Case A: `X = P¹×P¹`, `p = 1` (PROVED-PAPER, LEAN-UNCHECKED).** `φ(a,b) := (a,0)`, `K := graphCorrespondence φ` (owner, FCC:231-244).
`c := at c₀` with `c₀ := η_{P¹×{0}}` (codimension 1), `cl c = H`. `r := ⟨· ∪ V, [X]⟩`, i.e. `r(y) = y·V`. `B := at(η_{\{a₀\}×P¹}) − at c₀`,
`cl B = V − H`.
- `cl B ≠ 0` (pair with `V`: `0 − 1 = −1`). `cl c = H ≠ 0`, Hodge of type (1,1) (algebraic). `r (cl B) = (V−H)·V = 0 − 1 = −1 ≠ 0`.
- `B` is NOT a difference of two fibres of one projection (that would have class `0`); it is a fibre of `pr_a` minus a fibre of `pr_b`.
- Point action of `K` (FCC:120-139): for `x = η_W`, the left fibre of the graph is the single point `z = (η_W, φ(η_W))`. If `W` dominates
  `P¹_a`, `φ(η_W) = c₀` (coheight 1) and the weight is `[κ(W) : κ(φ W)] = deg(W → P¹_a) = [W]·V`; if `W = {a₀}×P¹`, `φ(η_W) = (a₀,0)`
  is closed (coheight 2) and contributes `0`, and `[W]·V = V·V = 0`. So for EVERY actual codimension-1 point:
  `Φ_K(at x) = ([W_x]·V) • at c₀ = r (cl x) • c` — a cycle identity, the output point being literally constant.
- Check: `Δ` (class `H+V`): `1 ↦ 1`; `{a = b²}` (class `2H+V`): `2 ↦ 2`; `{a = 0}` (class `V`): `0 ↦ 0`. All match `deg(W → P¹_a)`.
- Word: `W := [(1, (K, r.smulRight (cl c)))]` if such a letter is realized; then `(realizedWordPair W).cohomologyOperator = r.smulRight (cl c)`
  and the identity `W (cl x) = r (cl x) • cl c` holds for every actual codimension-1 point by the line above; by linearity it holds
  for all actual codimension-1 cycles. **The word itself is the missing Lean term (G7).**

**Case B: `X = C₁×C₂`, any smooth projective curves, `p = 1`.** Identical with `φ(a,b) = (a,b₀)`. `V ≠ H` because `V·V = 0 ≠ 1 = H·V`;
`r (cl B) = −1`; same point identity (`deg(W → C₁) = [W]·V`). Note `cl B = V − H` is primitive for the polarization `H+V`
(`(V−H)(H+V) = 0`), so DOT's `θ = ∫(·)(H+V)` would give `0`: the probe must be `V` (= `c₁` of a base-point-free line bundle, so inside
the `c_m(E)`-span of usc §3).

**Case C: `X = P^n`, `n = 2p`, any `p ≥ 1` — DOT's product with `I = ∅`.** `B = X`, `π = f = g = id`, `M = H`, `d_g = 1`; `C = Δ_X`,
the literal carrier is `graphCorrespondence 𝟙` (owner). Line 12 reads `a_*b^*(x) = (∫ x H^p)·H^p`. With `c := at η_L` for a linear
`L` of codimension `p` (`cl c = H^p`), `r := ∫(·)H^p`, `B := at η_L` (`cl B = H^p`): `r (cl B) = ∫ H^n = 1 ≠ 0`.
Every actual codimension-`p` point is `η_W` for an irreducible `W` of codimension `p`; `Φ_Δ(at x) = at x` (weight `1`), and
`cl (at x) = [W] = deg(W)·H^p` while `r (cl x)·cl c = deg(W)·H^p`. Identity holds for every actual point. On `P^n` a difference of two
fibres does not exist (no fibration), and `L₁ − L₂` of two linear spaces has class `0`; `B` must be a single (or effective) cycle, or
`Q − L` with `cl B = (2^p − 1)H^p`.

**Not a positive case:** `B` = difference of two fibres of one projection on any `X`: `cl B = 0`, contradicting the hypothesis.

## Lean file
None (assignment is read-only; no Lean written).

## What remains (exact statement, every quantifier)
1. (G7, OPEN — the exact missing input for the positive cases) For `V` with `V.X ≅ P¹×P¹` and honest `H : HodgeBigradedBettiData V`,
   for `K := graphCorrespondence φ`, `c := codimensionPointCycle V.X 1 c₀`, `r : RationalSingularCohomology H.analytification 2 →ₗ[ℚ] ℚ`
   with `∀ x : CodimensionPoint V.X 1, r (H.cycleClass 1 (codimensionPointCycle V.X 1 x)) = (Scheme.Hom.residueDegree φ.hom x.1 : ℚ)`:
   `K.RealizesAmbientOnPoints (r.smulRight (H.cycleClass 1 c))` (W21 L3, LEAN-UNCHECKED), AND
   `∃ Ww : RealizedCorrespondenceWord V H 1, (realizedWordPair Ww).cohomologyOperator = r.smulRight (H.cycleClass 1 c)`.
   The second conjunct needs a lemma "point spec ⇒ realized word" that I did not find in owner Lean.
2. (G9, OPEN) a term of the read `r` itself (pairing with the class of `{pt}×P¹`) in the owner's `RationalSingularCohomology`.
3. (G8, OPEN) for the owner's FREE `cycleClass`, nothing is provable: `cl (at x) = [W_x]` is an input. All four cases are statements
   about honest Hodge data; they are INSTANCES, not the deliverable for an abstract `V.X`.
4. (general `X`, REDUCED) Given SUPPLIED `B c` and a chosen `r` with `r (cl B) ≠ 0`: the word exists iff `r` is a ℚ-combination of
   "degree functions" `x ↦ Σ_{z ∈ leftFiber x, right z = c_j} [κ(z):κ(c_j)]` over finite-left carriers of `X` (W21 §4.5 (R)). For
   a general pair `(r, c)` no such carrier is constructed anywhere in owner Lean (checklist G5), so the deliverable on an arbitrary
   original `X` stops exactly at: **a finite-left carrier on `V.X` whose point action is `x ↦ r (cl x) • cl c`.**
