# W5 — Finite-left fibres, right residue degrees, collapse, and the point identity per positive case (GLM worker 5, session 038)

Labels: PROVED-CI · LEAN-UNCHECKED · PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN.
Read: `BRIEF-038.md`, `W02-dot-finite-left.md` §4, `W3-complementary-probe.md` §5. Owner Lean quoted from the working tree.
No Lean written; integer checks run with `python3 -I` (intersection ring `ℚ[H,V]/(H²,V²)`, `HV = 1`).

## Assignment
For each positive case of W2/W3 (P¹×P¹ with `graphCorrespondence φ`, `φ(a,b) = (a,0)`; `C₁×C₂`; `P^n`, `n = 2p`, diagonal; the four graphs of
W3) compute by hand: (1) the left fibres and collapse; (2) the right residue degree `m_x` at every actual codimension-`p` point;
(3) the cycle identity `Φ_K(at x) = ([W_x]·V) • c` and the class form `T_K (cl x) = r (cl x) • cl c`; (4) is `B` of the owner's kind,
`cl B ≠ 0`, `c` Hodge, `B` primitive.

## Answer in one sentence (PROVED-PAPER for A, B, D; PROVED-PAPER for the CLASS form of C, OBSTRUCTED for the cycle form of C)
Every graph carrier has singleton left fibres over EVERY point (no left collapse ever); its residue degree at a codimension-`p` point `x` is
`m_x = [κ(x) : κ(φ x)]` when `coheight (φ x) = p` and `0` when `φ x` has coheight `> p` (contracted divisor ⇒ image `0`, W3 confirmed);
`m_x = [W_x]·V` with `V` the class of the contracted direction, so `Φ_K(at x) = ([W_x]·V) • c` is an exact CYCLE identity whenever `φ` maps
every non-contracted codimension-`p` point to the SAME point (A, B, and all four graphs of D) and only a CLASS identity for the diagonal of `P^n`.

## Exact statements relied on (file:line, quoted)
- `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78` `structure FiniteClosedCorrespondence V` — `leftFiber_finite : ∀ x : V.X, ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite`.
- `:83-88` `left := intoProduct ≫ fst V`, `right := intoProduct ≫ snd V`. `:91-93` `leftFiber K x := {z | K.left z = x}`.
- `:120-130` `targetAtomPresentation`: `by_cases hz : Order.coheight (K.right z) = p` → `Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight K.right z)` else `0`.
- `:134-139` `transition K p x := (K.leftFiberFinset x.1).sum (K.targetAtomPresentation p)`; `:143-148` `nativePointImage K p x := realizeFiniteCodimensionPresentation V.X p (K.transition p x)`.
- `:231-244` `graphCorrespondence f`: `carrier := V.X`, `intoProduct := graph V f`, `leftFiber_finite` via `({z : V.X | (graph V f ≫ fst V) z = x} : Set V.X) = {x}`. `:247-258` `left = 𝟙`, `right = f.hom`.
- `GSTNativeCodimensionCyclePresentation.lean:33-34` `CodimensionPoint X p := {x : X // Order.coheight x = p}`; `:37-48` `codimensionPointCycle` (`single x.1 (1 : ℚ)` with support in coheight `p`); `:51-52` `FiniteCodimensionPresentation X p := CodimensionPoint X p →₀ ℚ`; `:57-61` `realizeFiniteCodimensionPresentation φ := φ.sum fun x q => q • codimensionPointCycle X p x`.
- `GSTGeometricRealizationStage2D.lean:42-59` `codimensionCycles X p : Submodule ℚ (AlgebraicCycle X ℚ)` := `{Z | Z.support ⊆ {x | coheight x = p}}` (closed under `+`, ℚ-smul).
- `GSTClassicalHodgeProjectivePointTransport.lean:54-56` `pointResidueWeight f x := (Scheme.Hom.residueDegree f x : ℚ)`; `mathlib ResidueField.lean:147-149` `residueDegree f x := Module.finrank (Y.residueField (f x)) (X.residueField x)`, "default value of zero when this degree is infinite".
- `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:191-196` `graphCorrespondence_nativePointImage_eq : (graphCorrespondence f).nativePointImage p x = nativePointPushforward f.hom p x`.
- `:231-237` `RealizesAmbientOnPoints K T := ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`.
- `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76` `structure RealizedFiniteClosedCorrespondence` (`geometry`, `cohomologyOperator`, `realizes_on_points : geometry.RealizesAmbientOnPoints cohomologyOperator`); `:200-208` `WeightedRealizedCorrespondence := ℚ × RealizedFiniteClosedCorrespondence`, `RealizedCorrespondenceWord := List …`; `:168-183` `graphRealized G f`.
- `GSTSWordFusion.lean:557-564` `transferPair g c`: `cohomologyOperator := g.smulRight (H.cycleClass p c)`, `cycleOperator := (g.comp (H.cycleClass p)).smulRight c`.
- `GSTGeometricRealizationStage2G.lean:103-108` `rationalHodgeSubspace D := ((D.ppComponent).restrictScalars ℚ).comap …`; `:126` `structure HodgeBigradedBettiData V` (`hodgeBigrading`, free `cycleClass : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology analytification (2 * p)`).

## Result
Notation. `X = P¹×P¹` with coordinates `(a,b)`; `H := [P¹×{s}]` (fibre of `pr_b`; W3's `v`), `V := [{t}×P¹]` (fibre of `pr_a`; W3's `h`).
`H² = V² = 0`, `H·V = 1` (python: `(H+V)² = 2`). "Actual point" `x` = generic point `η_W` of an irreducible `W` of codimension `p`; `at x := codimensionPointCycle V.X p x`.

### 0. General lemma for graph carriers (PROVED-PAPER; used in all cases)
Let `K = graphCorrespondence φ`, `X` of finite type over ℂ, `dim X = n`.
(L1) **Left fibre.** For every point `x : V.X` (any coheight) `leftFiber K x = {x}` — the carrier is `V.X` and `left = 𝟙` (FCC:237-244). A graph
  NEVER collapses on the left; `transition p x` is a single term `targetAtomPresentation p x`.
(L2) **Residue degree.** `coheight (φ x) ≥ coheight x` (the image of `cl x` has dimension `≤ dim cl x`). If `coheight (φ x) = p` then
  `m_x := residueDegree φ x = [κ(x) : κ(φ x)] ∈ {1, 2, …}`: both fields are finitely generated over ℂ of transcendence degree `n − p`, so the
  extension is algebraic and generated by finitely many elements, hence finite. This integer is the multiplicity of `[φ(W_x)]` in `φ_*[W_x]`
  (generic-degree formula for prime cycles; so the owner's weight IS the pushforward multiplicity — no extra scheme length exists to record).
  If `coheight (φ x) > p` the atom is `0` (FCC:126-130): **a contracted prime cycle has image `0`** — W3's claim, confirmed. (If `coheight (φ x) < p`
  the extension is transcendental and `residueDegree = 0` by Mathlib's default; this case cannot occur for a graph.)
(L3) `Φ_K(at x) = nativePointImage K p x = m_x • at(φ x)` when `coheight (φ x) = p`, else `0` (FCC:120-148, Presentation:57-61).
(L4) **Cycle identity holds iff** `φ` is constant `= y₀` on `{x : coheight x = p, coheight (φ x) = p}`; then `Φ_K(at x) = m_x • at y₀` for all `x`.
  The **class form** `cl(Φ_K(at x)) = m_x • cl(at y₀)` holds as soon as `cl(at φ x) = cl(at y₀)` for every non-contracted `x` — weaker.

### 1. Case A — `X = P¹×P¹`, `p = 1`, `φ(a,b) = (a,0)`, `c := at c₀`, `c₀ = η_{P¹×{0}}` (PROVED-PAPER, LEAN-UNCHECKED)
(1) Left fibre over each of the points of `X` (generic point, curve generic points, closed points): the singleton `{x}`. Finite. No collapse.
(2) Codimension-1 points are `η_W`, `W` irreducible curve, class `αH + βV` with `α = [W]·V = deg(W → P¹_a)`, `β = [W]·H = deg(W → P¹_b)`.
  - `W` dominating `P¹_a` (every `W` except the fibres `{t}×P¹`): `φ(η_W) = (η_a, 0) = c₀` (coheight 1), `m = [ℂ(W) : ℂ(a)] = deg(W → P¹_a) = [W]·V`.
  - `W = {t}×P¹`: `φ(η_W) = (t,0)` is closed (coheight 2) ⇒ contributes `0`; `[W]·V = V² = 0`. This is the RIGHT collapse (contraction); left fibre still `{x}`.
  - Checks (W2): `Δ` (class `H+V`): `m = 1`; `{a = b²}` (`V + 2H`): `m = [ℂ(b):ℂ(b²)] = 2`; `{a = 0}` (`V`): `m = 0`. Python: `[W]·V = 1, 2, 0`. All match.
  So `m_x = [W_x]·V = r(cl x)` for EVERY codimension-1 point with `r(y) := ⟨y ∪ V, [X]⟩`.
(3) `Φ_K(at x) = ([W_x]·V) • at c₀` — exact cycle identity (`φ` is constant `c₀` on all non-contracted points, L4). Hence
  `K.RealizesAmbientOnPoints (r.smulRight (cl c))`, i.e. `(K, r.smulRight (cl c)) : RealizedFiniteClosedCorrespondence V H 1` is a letter
  directly from the definition (Algebra:67-76; no spine needed) and `W := [(1, that)]` has `cohomologyOperator = r ⊗ cl c` = `transferPair r c`.
  Weights are exactly the residue degrees `m_x` (they are the only numbers in `transition`).
(4) `B := at η_{\{t\}×P¹} − at c₀ ∈ codimensionCycles V.X 1` (difference of two `codimensionPointCycle`s; submodule, Stage2D:42-59) ✓ of the owner's
  kind (note: a negative coefficient, so NOT one of `ReducedPair`'s three shapes). `cl B = V − H`; `r(cl B) = (V−H)·V = 0 − 1 = −1 ≠ 0` ⇒ `cl B ≠ 0`;
  `cl c = H ≠ 0` (`H·V = 1`), algebraic of type (1,1) ⇒ in `rationalHodgeSubspace (hodgeBigrading 1)`; `B` is primitive for the polarization
  `H+V` (`(V−H)(H+V) = 0`), not for `H` (`H·(V−H) = 1`). So DOT's `θ = ∫(·)(H+V)` gives `θ(cl B) = 0`: the read must be `r = ⟨·∪V⟩` (a non-ample `V`, `V² = 0`).

### 2. Case B — `X = C₁×C₂` (smooth projective curves), `p = 1`, `φ(a,b) = (a,b₀)` (PROVED-PAPER)
(1) Left fibres `{x}` for all points; no left collapse. (2) Same dichotomy: `W = {t}×C₂` ⇒ `φ(η_W) = (t,b₀)` closed ⇒ `0`, and `[W]·V = 0`;
  `W` dominating `C₁` ⇒ `φ(η_W) = c₀ := (η_{C₁}, b₀)`, `m = deg(W → C₁) = [W]·V` (`W → C₁` is finite, `W` reduced hence Cohen–Macaulay so finite flat over the
  smooth curve `C₁`; the Cartier fibre `{t}×C₂` cuts `W` in a scheme of length `deg(W → C₁)`). (3) `Φ_K(at x) = ([W_x]·V) • at c₀` (cycle identity);
  `r(cl x) = [W_x]·V`; letter `(K, r ⊗ at c₀)`. E.g. `W = C₁×{b₀}`: `m = 1`, `Φ(at c₀) = at c₀`; a degree-`d` multisection: `m = d`.
(4) `V ≠ H` because `V² = 0 ≠ 1 = H·V`; `r(cl B) = −1`; `cl c = H` Hodge; `B = V − H` primitive for `H+V`, not for `H`.

### 3. Case C — `X = P^n`, `n = 2p`, `p ≥ 1`, `K = graphCorrespondence 𝟙` (diagonal), `c := at η_L`, `L` linear of codimension `p`
(1) Left fibre `{x}` for every point of `P^n`; the honest diagonal never collapses. (It is DOT's pullback `C = B ×_{P^n} X` that collapses: over a point
  of the centre `I` the left fibre of `a = π∘h` has dimension `c − 1 ≥ 1`, W2's G4.) (2) `φ = id`: `coheight(φ x) = p`, `residueDegree_id = 1` (Mathlib
  simp lemma), so `m_x = 1` for every codimension-`p` point and `Φ_Δ(at x) = at x` (FCC:191-196: `nativePointImage = nativePointPushforward 𝟙`).
(3) CYCLE identity `Φ_Δ(at x) = ([W_x]·H^p) • at η_L` is **FALSE** (OBSTRUCTED, witness `x = η_{L'}`, `L'` another linear space: left side `at η_{L'}`,
  right side `at η_L`, different supports). CLASS identity holds for every `x`: `cl(at x) = [W_x] = deg(W_x)·H^p`, and with
  `r := ⟨· ∪ H^p, [X]⟩`, `r(cl x) = deg(W_x)·∫H^{2p} = deg(W_x)`, so `r(cl x) • cl c = deg(W_x)•H^p = cl(Φ_Δ(at x))`. Hence
  `Δ.RealizesAmbientOnPoints (r.smulRight (H^p))`, i.e. the letter `(Δ, r ⊗ at η_L)` is realized — `r ⊗ H^p` agrees with `id` on `range cl = ℚ·H^p`.
  Weights: `r(cl x) = deg W_x`; the carrier weight is `1`, the degree comes entirely from `cl(at x)`, not from a residue degree.
(4) `B := at η_L` is of the owner's kind; `cl B = H^p`, `r(cl B) = 1 ≠ 0`; `cl c = H^p` is algebraic type `(p,p)` ⇒ Hodge; `B` is **NOT primitive**
  for `p ≥ 1` (`H·H^p = H^{p+1} ≠ 0` on `P^{2p}` since `p+1 ≤ 2p`); primitivity is irrelevant here because `r` is not the Lefschetz pairing.

### 4. Case D — the four graphs of W3 on `P¹×P¹`, `p = 1` (PROVED-PAPER)
| graph | `φ(a,b)` | residue degree `m_x` at `η_W` | output point (coheight 1) | letter `r ⊗ cl c` |
|---|---|---|---|---|
| (i) | `(a,c)` | `[W]·V = deg(W → P¹_a)`; `0` for `W = {t}×P¹` | `η_{P¹×{c}}` (class `H`) | `⟨·∪V⟩ ⊗ H` = `h* ⊗ v` |
| (ii) | `(c,b)` | `[W]·H = deg(W → P¹_b)`; `0` for `W = P¹×{s}` | `η_{\{c\}×P¹}` (class `V`) | `⟨·∪H⟩ ⊗ V` = `v* ⊗ h` |
| (iii) | `(a,a)` | `[W]·V`; `0` for `W = {t}×P¹` (`φ(η_W) = (t,t)` closed) | `η_Δ` (class `H+V`) | `⟨·∪V⟩ ⊗ (H+V)` |
| (iv) | `(b,b)` | `[W]·H`; `0` for `W = P¹×{s}` | `η_Δ` | `⟨·∪H⟩ ⊗ (H+V)` |
Left fibres: singletons everywhere, no left collapse. Python check of `m_x` (`[W]·V`, `[W]·H`): `Δ ↦ (1,1)`, `{a=b²} ↦ (2,1)`, `{a=0} ↦ (0,1)`,
`{b=0} ↦ (1,0)`. Differences (weights `±1` in the word): `(iii) − (i) = −(⟨·∪V⟩ ⊗ V)`, `(iv) − (ii) = −(⟨·∪H⟩ ⊗ H)`; so all four matrix units
`h*⊗h, h*⊗v, v*⊗h, v*⊗v` (W3's naming) are realized words. For each graph the output point is constant on non-contracted points, so the
CYCLE identity `Φ(at x) = m_x • at(out)` holds in all four cases (L4), hence `RealizesAmbientOnPoints` for the four letters.

### 5. Collapse summary (what "collapse" means for the residue degree)
- LEFT collapse = positive-dimensional / infinite set of points in `leftFiber x`. Happens for: the trivial/product correspondence
  `carrier = {a' = a}` ⊂ `X×X` (left fibre `{a₀}×{b₀}×P¹×P¹`, infinitely many points), any `K₁ × K₂` with one factor trivial, DOT's `C` over the centre.
  Consequence: `leftFiber_finite` is false, the object is NOT a `FiniteClosedCorrespondence`, `leftFiberFinset`/`transition` do not exist — there is
  no residue degree and no `Φ_K` at all; geometrically the push raises dimension. NOT "weight 0".
- RIGHT collapse (contraction): left fibre finite, `coheight(right z) > p`. Happens for the graph of a constant map (`φ x` closed, coheight `n ≠ p`),
  for `φ(a,b) = (a,0)` over `{t}×P¹`, for `(a,a)` over `{t}×P¹`. Consequence: `targetAtomPresentation = 0` (FCC:126-130) — the point is DROPPED, and
  this is exactly `m_x = 0 = [W_x]·V`. The carrier IS finite-left and the letter exists; its operator is `r ⊗ cl c` with `r(cl x) = 0` there.
- DEGREE collapse (`residueDegree = 0` because `κ(z)/κ(right z)` is infinite) cannot occur at a non-contracted point of a graph carrier (L2); for
  non-graph carriers it would need a positive-dimensional right fibre through `z` — no such owner carrier exists (W2 checklist: no degree-`>1` left cover).

## Lean file
None (read-only assignment).

## What remains (exact statement, every quantifier)
1. (REDUCED, G8) Every class statement above uses `cl(at x) = [W_x]` for the owner's FREE `cycleClass` of `HodgeBigradedBettiData`; it is an input:
   `∀ x : CodimensionPoint V.X p, H.cycleClass p (codimensionPointCycle V.X p x) = (fundamental class of the closure of x)`. Without it nothing is provable.
2. (REDUCED, G9) the read `r = ⟨· ∪ [V'], [X]⟩` (resp. `⟨·∪H^p⟩`) as a term of `RationalSingularCohomology H.analytification 2 →ₗ[ℚ] ℚ` is not found in owner Lean.
3. (OPEN, instantiation) `φ(a,b) = (a,0)` as a `ComplexSchemeEndomorphism` of the owner's `V.X ≅ P¹×P¹` (`GSTQuadricWorld`) and `η_{P¹×{0}}` as a
   `CodimensionPoint V.X 1` (`coheight = 1`) are not constructed here.
4. (PROVED-PAPER, general) for any `φ : X → X` with `φ` constant `y₀` (coheight `p`) on `{x | coheight x = p, coheight (φ x) = p}`: `graphCorrespondence φ`
   is a letter with `T = r ⊗ at y₀`, `r(cl x) := [κ(x):κ(φ x)]` — the cycle identity holds; when `φ` is not constant there, only the class form survives.
