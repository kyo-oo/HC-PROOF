# W25 (D.25) — Moving conductor on X: constant multiplicity, incidence obstruction, detector type selection
(GLM worker 25, 2027-01-01)

Pins: repo `58c25b32` (`glm53/universal-gst-word`), owner files read with `git show 58c25b32:<path>`: WF =
`GSTSWordFusion.lean`, FCC = `GSTClassicalHodgeFiniteClosedCorrespondence.lean`, FCCO = `…Operator.lean`, RCCA =
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean`, OW = `GSTSOriginalWord.lean`. Read and not repeated:
W18 (probe, finite-left criterion Lemmas A/B, candidate table), W20 (radical, grade raising), W22 (atom compilation,
T4 dichotomy), `research/proof-assembly/universal-strict-converse.md` (USC §2, §4). W21 and W24 are ABSENT.
Check (not a proof): `python3 -I /tmp/w25_check/check_w25.py` (6 exact-arithmetic checks). No Lean was run.
Labels: OWNER / GLM-PROPOSED (Lean, unchecked) / GLM-INFERENCE (paper) / REPO-PAPER (USC, unformalized) / OPEN.
Notation: `X = V.X` (paper: smooth projective integral over ℂ, `n = dim X`, `ω = c₁(O_X(1))`), `m := n − p`,
`E := RationalSingularCohomology H.analytification (2*p)`, `U := rationalHodgeSubspace (H.hodgeBigrading p)`,
`cl := H.cycleClass p`, `⟨x ∪ y⟩ := ∫_X x ∪ y`, `A^k(X)_ℚ` = codim-`k` cycles modulo rational equivalence.
For `q : E →ₗ[ℚ] ℚ` let `β ∈ H^{2m}(X,ℚ)` be its Poincaré dual (`q x = ⟨x ∪ β⟩`, unique) and `β_H` the `(m,m)`
Hodge component of `β` (§5.3). Atoms: `at x`, `W = {x}̄`, `[W] = cl (at x)`.

## 0. Verdict

1. **(a) A moving conductor is one conductor.** Every family `(D_t)` of codim-`m` cycles with constant rational
   equivalence class (pencil moves `D_t = D̃·H_t`, fibers of a morphism, any flat family of linearly equivalent
   cycles) has `deg (W·D_t) = ⟨[W] ∪ [D_t]⟩` independent of `t` wherever the intersection is proper. The letter is
   `g_θ ⊗ cl C`, `g_θ = ⟨· ∪ θ⟩`, `θ = [D_t]`, for every `t`. The multiplicity function `t ↦ W·D_t` is CONSTANT
   (Lemma 1). No information beyond W18's probe.
2. **(b) Sums do not reduce through the licence.** "Sum licensed ⇒ each term licensed" is FALSE (CM1); the converse
   is OWNER `licensed_join`. The reduction to a single conductor holds for RANK-ONE sums by linearity of `⟨·∪·⟩`
   (Lemma 2(iii)); a sum with non-proportional outputs is not rank one, hence outside the trap clause WF:487-488.
3. **(b)(c) Incidence obstruction, exact form.** A left-finite carrier inside `|D| × X` (so inside `D × C`, so
   every `Γ ∩ (D × X) ∩ (X × C)`) has `dim ≤ p`, reads `0` on every atom `W ⊄ |D|`, and reads `0` on ALL atoms
   when `2p < n`; it never realizes `g_D ⊗ [C]` when some atom `W ⊄ D` has `⟨[W] ∪ [D]⟩ ≠ 0` (Lemma 3). The
   item's slogan "no left-finite carrier realizes a constant-output rank-one letter for `0 < p < n`" is FALSE
   (CM2: a graph carrier; it is USC §2 with `L` a graph).
4. **(d) `p = n`.** `U = E = ℚ[pt]`, every operator is licensed (given the identity-graph letter) and the trap
   clause fails for every `q ≠ 0` (Lemma 4). The item's carrier `Γ_f ∩ (X × Z)` is NOT a letter (CM3).
5. **(d) Type selection (NEW).** On Hodge classes `q = ⟨· ∪ β_H⟩`: the non-Hodge components of `β` are invisible
   (Lemma 5). `β_H` is a REAL `(m,m)` class, not necessarily rational (CM6). The trap is `⟨u ∪ β_H⟩ = 0`
   and `⟨α ∪ β_H⟩ ≠ 0`: `β_H` separates the pivot from the missing class.
6. **(d) The item's pairing is refuted.** `⟨x ∪ cl D ∪ f^*β⟩` has degree `2n + 2m ≠ 2n` for `p < n`: identically
   `0` (F1). The two correct complementary pairings are `⟨u ∪ cl D⟩` (conductor) and `⟨u ∪ f^*β_H⟩` (graph).
7. **(d) Graph letters do not escape in general.** On `P^n` and on `P¹ × P¹` with the diagonal licence the trap
   forces `f^*β ∝ β` for every `f`, so the graph read is `q(u) = 0` (CM4, CM5). The graph read `q(f_* u)` is
   nonzero only when `f_*` lies outside the span of licensed rank-one letters (W20 Model 1 situation).
8. **Exact remaining statement (§5.5).** With native `α` (`cl c = α.val`, WF:649-650) the trap at `(u, q)` is
   escaped by a conductor letter iff some ACTUAL `D` of codimension `m` has `⟨u ∪ cl D⟩ ≠ 0` and `g_D ⊗ cl c` is
   licensed. This is W18 (P) + (O1); `β_H` enters only through `⟨α ∪ β_H⟩ ≠ 0`, which WF:650 already gives.

## 1. Target statement (owner types)

Trap (OWNER WF:480-489): `∃ α q b, q α.val ≠ 0 ∧ cl b ∈ U ∧ cl b ≠ 0 ∧ q (cl b) = 0 ∧ ∀ g y, licensed H p
(g.smulRight y) → q (g.smulRight y (cl b)) = 0`, with `native : P ≤ range cl` (WF:526-529), `hb : cl b = u`
(WF:530), `u := cl b`. Letter (OWNER RCCA:67-76): `geometry : FiniteClosedCorrespondence V` (closed subscheme of
`selfProduct V`, `leftFiber_finite` FCC:77-78), `cohomologyOperator : E →ₗ[ℚ] E`, `realizes_on_points :=
geometry.RealizesAmbientOnPoints cohomologyOperator` (FCCO:231-237: `∀ x, cl (K.nativePointImage p x) = T (cl (at x))`).
Atom action (OWNER FCC:120-148): `at x ↦ Σ_{z ∈ leftFiber x, coht (K.right z) = p} [κ(z):κ(K.right z)] · at (K.right z)`.
Word = ℚ-combination of letters (RCCA:256-262; `comp` exists RCCA:243-250 but is not in `realizedWordPair`).
`licensed A := (∃ W, (realizedWordPair W).cohomologyOperator = A) ∧ ∀ y ∈ U, A y ∈ U` (OW:19-22).

Conductor letter for an actual `D` (codim `m`) and actual `C` (codim `p`), `θ := cl_{m} D`, `γ := cl C`:
```lean
/-- The moving-conductor letter (paper §2): independent of t. -/
def conductorLetter (g : E →ₗ[ℚ] ℚ) (C : codimensionCycles V.X p) : Module.End ℚ E := g.smulRight (H.cycleClass p C)
-- escape by a conductor letter at the trap pivot:
-- ∃ (g : E →ₗ[ℚ] ℚ) (c : codimensionCycles V.X p), H.cycleClass p c = α.val ∧ g (H.cycleClass p b) ≠ 0 ∧
--   licensed H p (conductorLetter H g c)
```

## 2. (a) The classical moving construction and the constant multiplicity function

**Family.** `X ⊂ P^N`, `s_0, s_1 ∈ H⁰(X, O_X(1))` independent, `t = (t_0 : t_1) ∈ P¹`, `H_t := V(t_0 s_0 + t_1 s_1)`,
`D̃` a cycle of codimension `m − 1` (take `D̃ = X` when `m = 1`), `D_t := D̃ · H_t` (intersection with the Cartier
divisor `H_t`): codimension `m`. Universal incidence `𝒰 := {(x,t) : t_0 s_0(x) + t_1 s_1(x) = 0} ⊂ X × P¹` (a
divisor in `|pr_X^* O_X(1) ⊗ pr_P^* O(1)|`), family `𝒟 := (D̃ × P¹) ∩ 𝒰`, fibres `D_t`; outputs `C_t` any family
of codim-`p` cycles with constant class (e.g. `C_t = C`). Incidence correspondence on `X × X × P¹`:
`𝒦 := {((x,y),t) : (x,t) ∈ 𝒟, y ∈ |C_t|}`, slices `𝒦_t = D_t × C_t`.

**Lemma 1 (constant multiplicity; GLM-INFERENCE, authenticates only).** Assume `[D_t] = θ` in `A^m(X)_ℚ` for
all `t` and `[C_t] = γ`. Then for every codim-`p` cycle `W` and every `t` with `dim |W| ∩ |D_t| = 0`, `W·D_t` is a
zero-cycle of degree `deg (W·D_t) = ⟨[W] ∪ θ⟩`, a function of `[W]` only; the atom operator of the family is
`W ↦ ⟨[W] ∪ θ⟩ · C_t` and its cohomology operator is `T_t = g_θ ⊗ γ`, `g_θ := ⟨· ∪ θ⟩`, the SAME for all `t`.
*Proof.* On smooth `X` the intersection product is defined on rational-equivalence classes and is bilinear
(Fulton, *Intersection Theory*, chapters on rational equivalence and intersections on smooth varieties); for
properly intersecting cycles it is the classical intersection cycle, whose degree is the top intersection number
`⟨[W] ∪ [D_t]⟩` (projection formula [Stacks 0B0C], cited as in USC §2). `[D_t] = θ` gives the claim. For the pencil:
`[H_t] = ω` for every `t`, so `[D_t] = [D̃]·ω`. The bad set for `W` is `B_W := {t : some component of `W·D̃` lies in
`H_t`}`, finite unless `W·D̃` lies in the base locus `s_0 = s_1 = 0`; the Chow value `⟨[W][D̃]ω⟩` is defined for all
`t`. The slices `𝒦_t = D_t × C_t` have left fibre `{x} × C_t`, infinite for `p < n` (W18 row 1): the motion
produces no carrier. ∎
**Consequence.** The moving conductor is the single conductor letter `g_θ ⊗ cl C` of W18/W22; "moving" changes
neither the functional nor the output class. (Check 6.)

**Remark (pencils versus morphisms).** For `n ≥ 2` a pencil of hyperplane sections of `X ⊂ P^N` has non-empty
base locus `X ∩ H_0 ∩ H_1` of dimension `≥ n − 2` (two hyperplanes of `P^N` meet), so `(s_0 : s_1)` is a rational
map whose graph closure has positive-dimensional (infinite) left fibres over the base locus: not a carrier.
Left-finite graph carriers belong to MORPHISMS `φ : X → C` (`dim C = m`); their conductor is the pullback fibre
`φ^*[pt]` (CM2), not a hyperplane section.

## 3. (b) Sums of conductors and the incidence carrier `K(D, C)`

**Lemma 2 (sums).** (i) Each term licensed ⇒ sum licensed: OWNER `licensed_join` (OW:25-26).
(ii) Sum licensed ⇒ each term licensed: FALSE (CM1): `licensed` is `span(letter operators) ∩ {U-stable}`, and a
subspace does not contain the summands of its elements.
(iii) (GLM-INFERENCE) If `Σ_i (W·D_i)·C_i` is rank one then the `C_i` with `C_i ≠ 0` are proportional, `C_i = λ_i C`,
and `Σ_i λ_i ⟨[W] ∪ [D_i]⟩ = ⟨[W] ∪ [Σ_i λ_i D_i]⟩`: the operator IS the single-conductor letter
`g_{D'} ⊗ cl C` with the actual cycle `D' := Σ_i λ_i D_i`. If the outputs are not proportional the operator is not
of the form `g.smulRight y`, the trap clause WF:487-488 does not apply to it, and a nonzero read `q(D u)` of such a
licensed `D` contradicts nothing: it only exhibits the native Hodge class `D u ∈ U ∩ range cl` outside `ker q`
(`realizedWord_range_stable`, RCCA:265; the W20 §2.1 phenomenon). The reduction to "one conductor, one output" is
linearity of `⟨·∪·⟩`, not a property of the licence.

**Incidence carrier.** `D` of codim `m`, `C` of codim `p`, `Γ ⊂ X × X` left-finite of dimension `n`,
`K := Γ ∩ pr₁⁻¹(D) ∩ pr₂⁻¹(C) ⊂ D × C`. Dimension count in `X × X` (dimension `2n`): `dim Γ + dim (D × C) − 2n =
n + (p + m) − 2n = 0`: the intersection is EXPECTED to be a finite set; `K` is left-finite (closed in `Γ`) and a
finite `K` reads `0` on every atom (W18 row 2). Positive-dimensional components are excess: by Lemma 3 below
`dim Z ≤ p` for `Z ⊂ K`, while a component contributing to an atom `W` has `dim Z = n − p` and `pr₁ Z = W`
(W18 Lemma B). Hence contributions exist only if `2p ≥ n`, only for `W ⊂ |D|`, with `pr₂ Z = C`.
For `Γ = Γ_f` (graph of `f : X → X`): `K = {(x, f(x)) : x ∈ D, f(x) ∈ C}`, atom action
`W ↦ deg (f|_W : W → C) · [C]` if `W ⊂ |D|` and `f(W) = C`, else `0` (GLM-INFERENCE).
**Conclusion.** The incidence carrier is left-finite but is NOT a carrier for the conductor letter `(D, C)`: it
reads nothing off `|D|`, whereas `g_D(W) = ⟨[W] ∪ [D]⟩` is a global intersection number, nonzero for `W ⊄ D` in
general. This is W18 §2.4's obstruction from the dimension side.

## 4. (c) The dimension lemma, exact

**Lemma 3 (incidence obstruction; GLM-INFERENCE).** Let `0 < p < n`, `D ⊂ X` closed of codimension `m`, `C ⊂ X`
closed of codimension `p`, and `K ⊂ pr₁⁻¹(D)` closed with finite left fibres (FCC:77-78). Then:
(i) `dim K ≤ dim D = p`;
(ii) the atom action of `K` is `0` on every codim-`p` atom `W ⊄ |D|`, and on ALL codim-`p` atoms if `2p < n`;
(iii) if moreover `K ⊂ D × C`, the action on an atom `W ⊂ |D|` is `Σ_Z [κ(Z) : κ(C)] · [C]` over the irreducible
`Z ⊂ K` with `pr₁ Z = W` and `pr₂ Z = C`; each such `Z` has `dim Z = n − p`, so `2p ≥ n` is necessary;
(iv) consequently `Φ_K ≠ Φ_{g_D ⊗ [C]}` whenever some codim-`p` atom `W ⊄ D` satisfies `⟨[W] ∪ [D]⟩ ≠ 0`;
(v) a left-finite `K ⊂ pr₁⁻¹(D)` of dimension `n` exists only if `p = n`.
*Proof.* (i) `pr₁|_K` is quasi-finite, so `dim Z = dim pr₁ Z ≤ dim D` for every irreducible `Z ⊂ K` (W18 Lemma A).
(ii) A non-empty fibre over `η_W` contains `z` with `pr₁ z = η_W`, hence `η_W ∈ pr₁(K) ⊂ D` and `W ⊂ D`; for
`2p < n`, `dim W = n − p > p ≥ dim Z` contradicts `dim Z = dim pr₁ Z = dim W` (W18 Lemma B). (iii) W18 Lemma B:
`z = η_Z`, the output atom is `pr₂ Z` (of codimension `p` iff `pr₂ Z = C`), the weight is the generic degree of
`Z → pr₂ Z`. (iv) `Φ_K (W) = 0` by (ii), `Φ_{g_D ⊗ [C]} (W) = ⟨[W] ∪ [D]⟩ [C] ≠ 0`. (v) `n ≤ dim K ≤ p < n`. ∎
(Check 3, 5.) This is the item's "copies of `C` in the fibre" obstruction, stated with the hypothesis it needs.

**Why the slogan of the item is false (CM2).** `X = P¹ × P¹`, `p = 1`, `C = {0} × P¹`, `K := {c = 0, d = a} ⊂ X × X`
(the graph of `pr₁ : X → P¹_a ≅ C`). `K ≅ X`, left fibres are singletons, `dim K = 2 = n`; the fibre over `η_W`
is `(η_W, (0, a))` with `a ∈ κ(W)` the first coordinate; the read is `deg (W → P¹_a) · [C]` for `W` dominating
`P¹_a` and `0` for a vertical `W` — exactly `⟨[W] ∪ [A]⟩ · [C]` with `A = [{0} × P¹] = pr₁^*[pt]`: a constant-output
rank-one conductor letter, with conductor a FIBRE of a morphism, realized by a left-finite carrier that is not
supported on `|D| × X`. It is USC §2 with `L` = graph and `g = id`. So the conductor `D` is read through the
degrees `Z → C`, never through the support of `D`.
**Next definition (BRIEF rule 5).** A carrier for a general conductor must be a dimension-`n` multi-section
`K ⊂ X × |C|` over `X` (left-finite, `pr₂` dominant onto each component of `C`) whose atom degrees
`W ↦ Σ_Z [κ(Z):κ(C)]` are LINEAR in `[W]` with functional `⟨· ∪ [D]⟩`. Graph carriers give the pullback
conductors `D = φ^*[pt]`, `φ : X → C` a morphism (none on `P^n` for `0 < p < n`: every morphism
`P^n → C` with `dim C < n` is constant, `n ≥ 2`). For general algebraic `D` the carrier is USC §2-3 (REPO-PAPER,
W18 (O1)).

## 5. (d) Exceptions: `p = n`, graph letters, and the type of the detector

### 5.1 `p = n` (0-cycles)
Atoms are closed points (`κ(x) = ℂ`), `E = H^{2n}(X,ℚ) = ℚ[pt]`, `U = E` (type `(n,n)`), `range cl = E`.
**Lemma 4 (GLM-INFERENCE).** Given the identity-graph letter (OWNER `graphRealized`, RCCA:162-173, under the
SUPPLIED spine field `pushforward_naturality`) every operator on `E` is licensed, and for `u ≠ 0` and `q ≠ 0` the
trap clause fails. *Proof.* Operators on a line are scalars `λ·id`; `λ·id` is the word `[(λ, graphRealized G id)]`
(`f_* = id` on `H^{2n}`); take `y` with `q y ≠ 0` and `g` with `g u = 1`: `q ((g ⊗ y) u) = q y ≠ 0`. ∎
The conductor carrier at `p = n` is `K := ⊔_{y ∈ supp C} ⊔^{m(y)} (X × {y})` (`C = Σ m(y)[y]`): left fibres are
singletons, the read is `x ↦ Σ_y m(y) at(y) = C` (right residue degree `1`), the operator `T(c[pt]) = c · cl C`,
i.e. `g_0 ⊗ cl C` with `g_0 ([pt]) = 1`; `D_t = m_t X` moves only trivially (`m_t` constant, degree is invariant).
The licence holds for `D × C` precisely because `p = n` (Check 5).

### 5.2 The item's carrier `Γ_f ∩ (X × Z)` is not a letter (CM3)
`K = {(x, f(x)) : f(x) ∈ supp Z}` is left-finite, but its atom read is `x ↦ at(f(x))` if `f(x) ∈ supp Z`, else
`0`. A linear `T` must send the single class `[pt] = cl (at x)` (all closed `x`) to both `[pt]` and `0` whenever
`f⁻¹(Z) ≠ ∅, X` — which holds for every finite surjective `f` and every `0 ≠ Z ≠ X` on `X` of positive dimension.
So `K` is a `FiniteClosedCorrespondence` with no `cohomologyOperator`: not a `RealizedFiniteClosedCorrespondence`.

### 5.3 Type selection (NEW)
**Lemma 5 (GLM-INFERENCE).** Let `x ∈ H^{2p}(X,ℂ)` be of type `(p,p)` and `β = Σ_{a+b=2m} β^{a,b}` the Hodge
decomposition of `β ∈ H^{2m}(X,ℚ)`. Then `⟨x ∪ β⟩ = ⟨x ∪ β^{m,m}⟩`. `β_H := β^{m,m}` is fixed by conjugation
(real), lies in `H^{2m}(X,ℝ) ∩ H^{m,m}` = `U_{m} ⊗ ℝ` (the REAL Hodge space at grade `m`), and need not be rational.
In particular `q (cl Z) = ⟨cl Z ∪ β_H⟩` for every actual `Z`, so `q` and `q_H := ⟨· ∪ β_H⟩` agree on `range cl`.
*Proof.* `x ∪ β^{a,b} ∈ H^{p+a, p+b}`, and `∫_X` vanishes on `H^{r,s}` for `(r,s) ≠ (n,n)`; `p + a = p + b = n`
iff `a = b = m`. `β^{m,m} = \overline{β^{m,m}}` because conjugation exchanges `H^{a,b}` and `H^{b,a}` and fixes the
middle summand and `β`. Rationality fails: CM6. ∎
**Consequences for the trap.** `P ≤ range cl` (WF:526-529), so "blind on `P`" is `⟨v ∪ β_H⟩ = 0` for `v ∈ P`;
"sees `α`" is `⟨α ∪ β_H⟩ ≠ 0`. The trap at `(u, q)` is a REAL Hodge class `β_H ∈ U_m ⊗ ℝ` with `β_H ⊥ u` and
`β_H ⊄ α^⊥`. Since `q(u) = 0`, every conductor that sees `u` has `cl D ∉ ℝ·β_H` (automatic for W18's
`θ = u ∪ ω^{n−2p}` when it is defined, because `⟨u ∪ θ⟩ ≠ 0`). If `β_H` is rational and algebraic then
`g_{β_H} = q_H` is a sum of conductor functionals and is blind on `u`: the detector's own class is no probe.

### 5.4 The pairing `⟨u ∪ cl D ∪ f^*β⟩` and the "intersect with `D`, push by `f`" letter
**F1 (failed identity).** For `p < n` and `D` of codimension `m`: `deg (u ∪ cl D ∪ f^*β) = 2p + 2m + 2m =
2n + 2m ≠ 2n`, so the pairing is `0` for all `u, D, f` (Check 1). A single `(p,p)` class is paired with a SINGLE
`(m,m)` class; `cl D` and `β` are both of that type. The letter `W ↦ f_*(W · D)` lands in codimension `n`
(0-cycles), not `p`: it is not a same-grade letter for `p < n`, and `q (f_*(u ∪ cl D))` is not typed.
With a DIVISOR `D` the composite `x ↦ f_*(x ∪ cl D)` raises the grade to `p + 1` and its read needs the grade-`p+1`
detector `q'` (dual `β' ∈ H^{2(m−1)}`): `q' (f_*(u ∪ D)) = ⟨u ∪ D ∪ f^*β'⟩`; by W20 §3 this does not return to
grade `p`. The carrier `Γ_f ∩ (D × X)` (graph of `f|_D`, `dim p`) is left-finite and reads as §3: only atoms
`W ⊂ |D|`, with multiplicities `deg (f|_W)`; it has no linear cohomology operator in general (CM3': `X = P²`,
`p = 1`, `f = id`, `D` a line: read `[L]` on the atom `L`, `0` on curves of degree `≥ 2`).
**Correct pairings.** Conductor letter: `q ((g_D ⊗ cl C) u) = ⟨u ∪ cl D⟩ · ⟨cl C ∪ β_H⟩`. Graph letter
(`Γ_f`, operator `f_*`, not rank one): `q (f_* u) = ⟨f_* u ∪ β⟩ = ⟨u ∪ f^*β⟩ = ⟨u ∪ f^*β_H⟩` (projection formula;
`f^*` commutes with the Hodge projection). The licensed functionals of graph type are `q ∘ f_* = ⟨· ∪ f^*β_H⟩`;
they use no conductor.

### 5.5 Can a graph letter see a trapped pivot? (decided)
The read is `⟨u ∪ f^*β_H⟩`. If `f_*` lies in the span of licensed rank-one letters then `q (f_* u) = 0` by the trap
clause (linearity). So a nonzero read requires `f_*` outside that span. In the computable cases the read vanishes
identically: `X = P^n` (`f^*β = d^m β`, CM4); `X = P¹ × P¹` with the diagonal licence, where the trap forces
`(u, β) ∈ {(A, A), (B, B)}` up to scalars and `f^*β ∝ β` (CM5, Check 2). **Refuted as a universal escape.**
For the conductor pairing, `⟨u ∪ cl D⟩ ≠ 0` for some actual `D` is exactly W18's condition (P): free for `n ≥ 2p`
and primitive native `u` (W18 Prop. C), equivalent to a Hodge statement at grade `m` otherwise (W18 Prop. D).
**Exact remaining statement (GLM-INFERENCE).** Let `(α, q, b)` be trap data with `α.val ∈ range cl`, `cl c = α.val`.
The trap clause is refuted at `u = cl b` by a conductor letter iff
   (E) there is an actual cycle `D` of codimension `m` with `⟨u ∪ cl D⟩ ≠ 0` such that `g_D ⊗ cl c` is licensed,
where `g_D = ⟨· ∪ cl D⟩`. By W22 (T4), (E) is impossible while the trap holds; proving (E) proves the trap branch
empty. (E) is a statement about `D`, `u`, `c` only: no functional is chosen from the pivot (`g_D` is read off
`D`), no matched column, and `β_H` appears only through `⟨cl c ∪ β_H⟩ = q α.val ≠ 0` (WF:650), which is data.
What is open in (E) is the LICENCE of `g_D ⊗ cl c` (W18 (O1) = USC §1-3); by Lemma 3 no incidence carrier
supported on `|D| × X` can supply it, and by CM2 graph carriers supply it only for pullback conductors.

## 6. Paid / assumed / open
* OWNER (paid): `word_or_native_trap` (WF:480-549; `native` :526-529, blind :547-549), `transferPair` (:557-564),
  `point_adjust` (:572-595), `point_gap` (:599-619), `failure_split` (:626-678; `vc` :650); `FiniteClosedCorrespondence`
  (FCC:72-78), `targetAtomPresentation`/`transition`/`nativePointImage` (FCC:120-148), `graphCorrespondence` (FCC:231),
  `RealizesAmbientOnPoints` (FCCO:231-237), letter (RCCA:67-76), `graphRealized` (RCCA:162-173), `comp` (RCCA:243-250),
  `realizedWordPair` (RCCA:256-262), `realizedWord_range_stable` (RCCA:265), `licensed`/`licensed_join` (OW:19-26).
* GLM-INFERENCE (this item): Lemmas 1-5, §3 incidence computation, §4 next definition, §5.4 pairings, §5.5 (E).
* ASSUMED (authenticates only): intersection product on rational equivalence classes; projection formula; Poincaré
  duality over ℂ and over ℚ; Hodge decomposition and the vanishing of `∫_X` off `H^{n,n}`; functoriality of Hodge
  structures under `f^*`; proper + quasi-finite ⇒ finite (W18 Lemma A).
* REPO-PAPER (assumed, unformalized): USC §1-3 (left-finite carrier for every algebraic conductor).
* OPEN: the licence of `g_D ⊗ cl c` (E); whether `β_H` is ever irrational at an owner chart (CM6 is a real, not a
  rational, Hodge structure statement); a left-finite carrier on `P^n` for `ω^m` with `0 < p < n` other than USC's;
  the spine field `pushforward_naturality` for the honest `cl` (W22 §4).

## 7. Counter-models and failed identities
* **CM1 (sum licensed, term not).** `E = ℚ²`, `U = E`, licence `{λ·id}`. `A_1 = diag(1,0) = e₁* ⊗ e₁`,
  `A_2 = diag(0,1) = e₂* ⊗ e₂`: `A_1 + A_2 = id` licensed, `A_1` not. Trap data consistent: `u = e₁`, `q = e₂*`,
  `α = e₂`; the only licensed rank-one letter is `0`.
* **CM2 (slogan refuted; graph carrier realizes a conductor letter).** `P¹ × P¹`, `p = 1`: §4.
* **CM3 (`Γ_f ∩ (X × Z)` is not a letter).** `X = P¹`, `f = id`, `Z = [0] + [1]`: `K = {(0,0), (1,1)}`, read
  `at(0) ↦ at(0)`, `at(∞) ↦ 0`, but `cl (at 0) = cl (at ∞) = [pt]`. CM3' (graph over `D`): §5.4.
* **CM4 (`P^n`).** Every endomorphism has `f^* h = d h`, so `f^*β = d^m β` and `q (f_* u) = d^m q (u) = 0`.
* **CM5 (`P¹ × P¹`, diagonal licence = span of `f_*`, `p = 1`).** `E = ℚ A ⊕ ℚ B`, `⟨A ∪ B⟩ = 1`, `A² = B² = 0`,
  `β = β₁A + β₂B`, `q (aA + bB) = a β₂ + b β₁`. The licensed rank-one letters `⟨·∪B⟩ ⊗ A`, `⟨·∪A⟩ ⊗ B` force the
  trap to `a β₂ = b β₁ = 0`, hence `(u, β) = (aA, β₁A)` or `(bB, β₂B)`; then `f_* u = (d₂ a, d₁ b)` and
  `q (f_* u) = d₂ (a β₂) + d₁ (b β₁) = 0` for all bidegrees (Check 2). A seeing graph letter exists only outside the
  trap: `u = A + B`, `β = A − B`, bidegree `(1,2)` gives `⟨u ∪ f^*β⟩ = −1` and the trap clause fails.
* **CM6 (real Hodge, not rational).** `E_1 × E_2` non-isogenous: `h^{1,1} = 4`, `NS_ℝ` has dimension `2`, so
  `H^{1,1}_ℝ ⊋ NS_ℚ ⊗ ℝ`; `Re (dz₁ ∧ dz̄₂)` is a real `(1,1)` class in no rational Hodge line. So `β_H ∈ U_m ⊗ ℝ`
  does not imply `β_H ∈ U_m`.
* **F1.** `⟨u ∪ cl D ∪ f^*β⟩ ≡ 0` by degree (§5.4). **F2.** "A pencil of hyperplane sections gives a left-finite
  graph carrier": its base locus has dimension `≥ n − 2` (§2 remark). **F3.** "`q (f_*(u ∪ cl D))`" for `p < n`:
  not typed (left side a functional on `E`, argument in `H^{2n}`).

## 8. Candidate Lean for the integrator (GLM-PROPOSED, unchecked; Mathlib + owner names; no Lean file written)
```lean
open GSTSConstructionField.QuantaFlux.Fusion GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
  GSTPermanentDivision.S GSTNativeCodimensionCyclePresentation
variable {V : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData V) (p : ℕ)

/-- Lemma 2(iii): a sum of conductor letters with proportional outputs is ONE conductor letter. -/
theorem rank_one_sum_eq_single {E : Type*} [AddCommGroup E] [Module ℚ E] (s : Finset ι) (g : ι → (E →ₗ[ℚ] ℚ))
    (lam : ι → ℚ) (y : E) : ∑ i ∈ s, (g i).smulRight (lam i • y) = (∑ i ∈ s, lam i • g i).smulRight y := by
  ext x
  simp [LinearMap.smulRight_apply, LinearMap.sum_apply, Finset.sum_smul, smul_smul]

/-- Licence is atom agreement plus Hodge stability (OWNER `point_adjust`, WF:572-595): ONE letter `R` suffices. -/
theorem licensed_smulRight_iff_pointwise (R : RealizedFiniteClosedCorrespondence V H p) (g : E →ₗ[ℚ] ℚ) (y : E)
    (hy : ∀ v ∈ U, g v • y ∈ U) :
    licensed H p (g.smulRight y) ↔
      ∃ W : RealizedCorrespondenceWord V H p, ∀ x : CodimensionPoint V.X p,
        (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
          (g.smulRight y) (H.cycleClass p (codimensionPointCycle V.X p x)) := by
  constructor
  · rintro ⟨W, hW, -⟩; exact ⟨W, fun x => by rw [hW]⟩
  · rintro ⟨W, h⟩
    obtain ⟨W', -, eq⟩ := point_adjust H p (g.smulRight y) W R h
    exact ⟨⟨W', eq⟩, hy⟩

/-- The trap clause only depends on the restriction of `q` to `range cl` (so `q` may be replaced by `q_H`). -/
theorem trap_congr (q qH : E →ₗ[ℚ] ℚ) (b : codimensionCycles V.X p)
    (h : ∀ v ∈ LinearMap.range (H.cycleClass p), q v = qH v)
    (trap : ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) →
      q (g.smulRight y (H.cycleClass p b)) = 0) :
    ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → qH (g.smulRight y (H.cycleClass p b)) = 0 := by
  intro g y hl
  obtain ⟨W, hW⟩ := hl.1
  have hr : (g.smulRight y) (H.cycleClass p b) ∈ LinearMap.range (H.cycleClass p) := by
    rw [← hW]; exact realizedWord_range_stable W _ ⟨b, rfl⟩
  rw [← h _ hr]; exact trap g y hl

/-- Lemma 4 (`p = n` on a line): with every operator licensed the trap clause fails. -/
theorem not_trap_of_all_licensed {u : E} (hu : u ≠ 0) (q : E →ₗ[ℚ] ℚ) (hq : ∃ y, q y ≠ 0)
    (hall : ∀ A : Module.End ℚ E, licensed H p A) :
    ¬ ∀ (g : E →ₗ[ℚ] ℚ) (y : E), licensed H p (g.smulRight y) → q (g.smulRight y u) = 0 := by
  rintro trap
  obtain ⟨y, hy⟩ := hq
  obtain ⟨g, hg, -⟩ := exists_dual_map_eq_bot_of_ne hu
  have := trap g y (hall _)
  rw [LinearMap.smulRight_apply, map_smul, hg, one_smul] at this
  exact hy this
```
Integrator notes. `E`, `U` abbreviate `RationalSingularCohomology H.analytification (2*p)` and
`rationalHodgeSubspace (H.hodgeBigrading p)` (WF:474-475). `rank_one_sum_eq_single`: `LinearMap.sum_apply` /
`Finset.sum_apply` names to be confirmed. `licensed_smulRight_iff_pointwise` is W18 §4 / W22 §5 packaged: it needs
ONE letter `R` (an empty carrier with operator `0`, or `graphRealized G id` under the SUPPLIED spine field);
`hy` is spelled with `LinearMap.smulRight_apply : (g.smulRight y) v = g v • y`. `trap_congr` uses
`realizedWord_range_stable (W) : ∀ alpha ∈ range cl, op W alpha ∈ range cl` (RCCA:265-271) to move
`(g ⊗ y) (cl b)` into `range cl` before applying `h`. `exists_dual_map_eq_bot_of_ne` is the Mathlib dual
separator for `u ≠ 0` (name to be confirmed; W20 used the `Submodule` form).
Checks: `python3 -I /tmp/w25_check/check_w25.py` (degree of F1; CM5 diagonal model, 32 trap configurations;
Lemma 3 dimension table; CM3; `D × C` left-finite iff `p = n`; Lemma 1 on `P¹ × P¹`).
