# W21 (C.21) — Finite-left geometry with all point multiplicities (GLM worker 21, 2027-01-01)

Pins: repo `58c25b32` (`glm53/universal-gst-word`); owner files quoted from the working tree (= pin). Read and not
repeated: W18 (§2.2 Lemma A, §2.3 Lemma B, §2.4 candidate table, FI1), W22 (§2 atoms/normal form, T2/T3, §4(ii)).
Check (not a proof): exact intersection arithmetic of CM-A/CM-B (`python3 -I`, inline; output in §7). No Lean run.
Labels: OWNER / GLM-PROPOSED (unchecked Lean) / GLM-INFERENCE (paper) / ASSUMED classical (authenticates only) / OPEN.
Notation: `X := V.X`, `n := dim_ℂ X`, `K` a `FiniteClosedCorrespondence V`, `at x := codimensionPointCycle V.X p x`,
`π := presentationOfNativeCycle V.X p`, `cl := H.cycleClass p`, `w f z := (Scheme.Hom.residueDegree f z : ℚ)`,
`W_x := {x}̄`, `Φ_K(at x) := K.nativePointImage p x`. Paper parts assume `X` integral; the owner's
`SmoothProjectiveComplexScheme` (GSTProjectiveOverC.lean:75-79) has NO integrality or connectedness field.

## 0. Verdict
1. **(a)** The owner's multiplicity on a carrier point `z` is the RESIDUE-FIELD DEGREE OF THE RIGHT PROJECTION
   `w (K.right) z` (it becomes the coefficient of the target atom; it is never a length). The left fiber itself has
   multiplicity one (FCC:31-34). Constructors at the pin are NOT graphs only (§1.2), but every one of them is a graph,
   a transposed graph, a pair of closed immersions, or a relabelling of these; no owner term builds a carrier that
   is a nontrivial finite cover on the left.
2. **(b)** Finite-left ⟺ `dim Z = dim pr₁ Z` for every irreducible closed `Z ⊂ K` (W18 Lemma A). New (Lemma A′):
   the fiber over an atom `x` is in bijection with `{Z ⊂ K irreducible closed : pr₁ Z = W_x}`, and every such `Z`
   has `dim Z = n − p`.
3. **(c)** Exact image formula: `Φ_K(at x) = Σ_{Z ⊂ K, pr₁ Z = W_x, dim pr₂ Z = n−p} [κ(Z) : κ(pr₂ Z)] • at (pr₂ η_Z)`.
   The weight is the generic degree of the RIGHT projection on `Z`; the generic degree of `Z → W_x` (the item's
   `Z_i ×_X W → W`) never enters. Weights are positive integers whenever they count; nilpotents are invisible.
4. **(c)** The item's semicontinuity premise is FALSE at grades `0 < p < n` (CM-A): the total multiplicity
   `s_K(x) = Σ_z e_z(x)` is not constructible and is neither upper nor lower semicontinuous on the atoms. It holds
   only at grade `n`, where `s_K` is the set-theoretic fiber count of `pr₁|_K` (W18 FI1).
5. **(d)** The item's NON-EXISTENCE verdict for the constant-output letter at `0 < p < n` is FALSE. CM-B uses the
   OWNER constructor `graphCorrespondence`: `X = P¹ × P¹`, `p = 1`, `φ = (a, b) ↦ (a, 0)`, `c = at (η_{P¹×{0}})`,
   `g = ⟨· ∪ [F], [X]⟩`, `F = {pt} × P¹`: `Φ_{Γ_φ}(at x) = deg(φ|_{W_x}) • c = g (cl (at x)) • c` for every atom,
   as a cycle identity, with `dim supp c = 1 > 0`. The item's proof slips at `K ⊆ X × {c_j}` (§4.3).
6. **(d)** What the geometry forces (Lemma D): every surviving fiber point has right image among the finitely
   many `c_j`; the coefficients are `n_j(x) = Σ_{z ∈ fiber(x), pr₂ z = c_j} [κ(z) : κ(c_j)] ∈ ℤ_{≥0}`. So a
   SINGLE carrier realizes `x ↦ g(cl x) • c` only if `g (cl (at x)) • γ_j ∈ ℤ_{≥0}` for all atoms `x` and all `j`;
   a WORD (ℚ-combination, RCCA:204-262) has no sign or integrality constraint. Exact condition: (R) in §4.5.
7. **(e)** `p = n`: `graphCorrespondence (constant endomorphism at c_j)` IS the carrier `X × {c_j}`; its atom
   action is `at ↦ at (c_j)` with multiplicity 1 (cycle coefficients and nilpotents invisible); the word
   `Σ_j γ_j K_j` realizes `x ↦ c`. `p = 0` (`X` integral): one atom; every letter `g ⊗ cl c` is licensed by a
   one-letter word (§5). Honest statement about `cl`: for the owner's FREE `cl` neither descent nor factorization
   (§4.5 (R4)) is decidable from the axioms.

## 1. (a) Owner definitions and constructors
### 1.1 Definitions (OWNER, quoted)
| name | file:line | content |
|---|---|---|
| `FiniteClosedCorrespondence V` | FCC:72-78 | `carrier : Scheme`, `intoProduct : carrier ⟶ selfProduct V`, `closedImmersion : IsClosedImmersion intoProduct`, `leftFiber_finite : ∀ x : V.X, {z : carrier \| (intoProduct ≫ fst V) z = x}.Finite` |
| `left`, `right` | FCC:83-88 | `intoProduct ≫ fst V`, `intoProduct ≫ snd V` |
| `leftFiber K x` | FCC:91-93 | `{z \| K.left z = x}` (set of points) |
| `leftFiberFinset K x` | FCC:102-104 | `(K.leftFiber_finite x).toFinset`; `mem_leftFiberFinset` :106-111 |
| `targetAtomPresentation p z` | FCC:120-130 | `if hz : coheight (K.right z) = p then single ⟨K.right z, hz⟩ (pointResidueWeight K.right z) else 0` |
| `transition p x` | FCC:134-139 | `(K.leftFiberFinset x.1).sum (K.targetAtomPresentation p)`; `transition_eq_fiber_sum` :183-189 (`rfl`) |
| `nativePointImage p x` | FCC:143-148 | `realizeFiniteCodimensionPresentation V.X p (K.transition p x)` |
| `nativeOperator p` | Operator:113-120 | `e ∘ Finsupp.linearCombination ℚ (K.transition p) ∘ e⁻¹`, `e := compactCyclePresentationLinearEquiv V.X p` |
| `nativeOperator_point` | Operator:124-137 | `K.nativeOperator p (at x) = K.nativePointImage p x` |
| `graphCorrespondence f` | FCC:231-244 | carrier `V.X`, `intoProduct := graph V f`, `closedImmersion := inferInstance`, singleton left fibers |
| `RealizesAmbientOnPoints K T` | Operator:231-237 | `∀ x, cl (K.nativePointImage p x) = T (cl (at x))` |
| `pointResidueWeight f x` | GSTClassicalHodgeProjectivePointTransport.lean:54-56 | `(Scheme.Hom.residueDegree f x : ℚ)` (`Module.finrank (κ (f x)) (κ x)`, W22 §2(ii)) |

**Multiplicity used.** On a fiber point `z` with `coheight (K.right z) = p` the owner records `w (K.right) z`, the
residue-field degree of the RIGHT projection at `z`: a field degree, used as the ℚ-coefficient of the target atom
`at (K.right z)` inside the realized cycle (FCC:21-22, 126-129). It is not a length and not a coefficient of an
`AlgebraicCycle` carried by the carrier; the left fiber is "reduced/set-theoretic multiplicity one" (FCC:31-34).
Points with `coheight (K.right z) ≠ p` contribute `0` (FCC:169-179).

### 1.2 Every construction of a `FiniteClosedCorrespondence` in owner files (structure literals)
1. `graphCorrespondence f` — FCC:231-244: graph of ANY `ComplexSchemeEndomorphism V` (`hom : V.X ⟶ V.X`,
   `over_base`, GSTClassicalHodgeAnalytificationFunctoriality.lean:36-39).
2. `pairCorrespondence V A σA f g hf hg hfB hgB` — GSTBlockPairCorrespondenceAbstract.lean:415-424: `carrier := A`,
   `intoProduct := pairMap σA V.structureMap f g …` for two CLOSED IMMERSIONS `f, g : A ⟶ V.X` over ℂ from a
   separated source; finite fibers because `f` is a closed immersion (`pairMap_leftFiber_finite`, :385). Strictly
   more general than a graph (e.g. `A = D ⊂ X`, `f = g = D ↪ X` gives `Δ_D ⊂ X × X`).
3. `SchemeFiniteClosedCorrespondence.toFiniteClosedCorrespondence` — GSTClassicalHodgeSchemeFiniteCorrespondenceFirewall.lean:50-67:
   from `SchemeFiniteClosedCorrespondence V` (:39-44: `left_isFinite : IsFinite (intoProduct ≫ fst V)`), the raw
   route "any closed subscheme finite over the first factor". NO raw instance exists at the pin: the only
   `SchemeBiFiniteClosedCorrespondence` literals are `strictGraph f hf` (GSTClassicalHodgeStrictGraphCorrespondence.lean:36-47,
   graph of a FINITE endomorphism), its `.transpose` (Firewall:117-135; `diagonalStrictCarrier`,
   GSTClassicalHodgeBranchPacketPlaneRealization.lean:519-522; `finiteGraphStrictCarrier`, :781-785).
4. `BiFiniteClosedCorrespondence.transpose` — GSTClassicalHodgeFiniteClosedCorrespondenceTranspose.lean:108-125
   (`intoProduct ≫ selfProductSwapIso`), `transposeBiFinite` :168-172; `toBiFiniteClosedCorrespondence` Firewall:90-104.
5. `precompose K` — GSTNativeGraphPrecompose.lean:69-: same carrier, `intoProduct ≫ inverseTwistIso f g hfg hgf`
   (relabelling by a pair of inverse automorphisms).
Fields only (no construction): RCCA:67-76 (`geometry`), GSTClassicalHodgeOneSidedFiniteCorrespondenceKrylovFinale.lean:56-57.
Words: `RationalClosedCorrespondenceCycle` Operator:295-297, `correspondenceCycleNativeOperator` :300-304.

## 2. (b) Finite-left criterion (paper)
Lemma A (W18 §2.2, GLM-INFERENCE): TFAE (a) every left fiber is finite; (b) every irreducible closed `Z ⊂ K` has
`dim Z = dim pr₁ Z`; (c) `pr₁|_K` is quasi-finite; for projective `X` these imply `IsFinite (pr₁|_K)` (proper +
quasi-finite). Consequence: `dim K ≤ n`; a component with `dim Z = n` has `pr₁ Z = X` (it dominates `X`); components
of smaller dimension lie over proper closed subsets and act only on atoms inside them.
Lemma A′ (GLM-INFERENCE). `K.leftFiber x = {z ∈ K \| K.left z = x}` is the point set of `K ×_X Spec κ(x)` and is in
bijection with `{Z ⊂ K irreducible closed \| pr₁ Z = W_x}` via `z ↦ {z}̄`; each such `Z` has `dim Z = n − p` and
`z = η_Z`. Proof: `pr₁` is closed (`X` projective), so `pr₁ {z}̄ = W_x`; Lemma A gives the dimension; a second fiber
point `z'` on `Z` would give `{z'}̄ ⊊ Z` with `pr₁ {z'}̄ = W_x`, contradicting `dim {z'}̄ = n − p = dim Z`. Conversely
`η_Z ↦ x` for every `Z` with `pr₁ Z = W_x`. So the grade-`p` action of `K` is carried by its `(n−p)`-dimensional
subvarieties that are generically finite over their `pr₁`-images (for a graph: the slices `Γ_{f|_W}`).

## 3. (c) The multiplicity function
**Exact formula.** By `nativeOperator_point`, `transition_eq_fiber_sum`, FCC:126-130 and W22 T2 (`π (realize φ) = φ`):
`Φ_K(at x) = Σ_{z ∈ K.leftFiberFinset x.1, coht (K.right z) = p} w (K.right) z • at (K.right z)`.
Interpreted (Lemma B of W18, restated with the new part): with `Z` ranging over the set of Lemma A′,
`Φ_K(at x) = Σ_{Z : dim pr₂ Z = n − p} e_Z • at (η_{pr₂ Z})`, `e_Z := [κ(η_Z) : κ(η_{pr₂ Z})]`.
Proof of the filter: `Y := pr₂ Z` has `dim Y ≤ dim Z = n − p`, hence `coht (η_Y) ≥ p`, with equality iff `dim Y = n − p`
(`X` catenary, finite type over ℂ). FCC:126-130 keeps exactly these terms. For them `κ(η_Z)/κ(η_Y)` is finite (equal
transcendence degree over ℂ, finite type), so `e_Z ∈ ℤ_{≥1}`; the discarded terms would cast `⊤ ↦ 0` (W22) anyway.
**Generic degrees.** `e_Z` is the generic degree of `pr₂|_Z : Z → pr₂ Z` (generically finite because `dim Z = dim pr₂ Z`).
The generic degree of the item's map `Z ×_X W_x → W_x` is `δ_Z := [κ(η_Z) : κ(η_W)]`, the degree of `pr₁|_Z`; the
owner uses `e_Z`, never `δ_Z`. For a graph both are read from one field: `κ(η_Z) = κ(η_W)`, `δ = 1`,
`e = [κ(W) : κ(f W)] = deg f|_W` (W22 T3). `e_Z` is the number of geometric points of the generic fiber of `Z → pr₂ Z`
because `κ(η_Z)/κ(η_Y)` is separable (char 0) — "integers" needs no reducedness hypothesis: the generic fiber
`Spec κ(η_Z)` is a field; non-reducedness of the LEFT fiber is invisible to `transition` (multiplicity one).
**Total multiplicity.** `s_K(x) := Σ_z e_z(x) = Σ_j` of the coefficients of `π (Φ_K (at x))`; `0 ≤ s_K(x) ≤ d · d′`
if `K` is bi-finite, flat of left degree `d` and right degree `d′` on the relevant points (each `e_z` is at most the
length of the `pr₂`-fiber over `pr₂ z`; the fiber of `pr₁` over `x` has at most `d` points).
**Semicontinuity — the item's premise corrected.** *Grade `n` (closed points):* every fiber point `z` is closed with
`κ(z) = κ(pr₂ z) = ℂ`, so `e_z = 1` and `s_K(x) = # K.leftFiber x`, the set-theoretic fiber count of `pr₁|_K`. On the
locus where `pr₁|_K` is finite flat of degree `d` this count is `≤ d`, equals `d` on the (open, dense for `K_red ≠ ∅`
dominating `X`) étale locus, and is constructible and lower semicontinuous there (ASSUMED classical: geometric point
count of the fibers of a finite flat morphism); it drops exactly where fibers are non-reduced, and `transition` sees
the drop (W18 FI1: `2 → 1`). *Grades `0 < p < n`:* FALSE (CM-A, §7). A constructible subset of `X` containing a
non-closed point contains a closed point (it contains an open of that point's closure); `{s_K ≥ 2}` of CM-A contains
`η_{P¹×{c}}` and no closed point. So `s_K` is not constructible, hence neither semicontinuous, on the atoms.

## 4. (d) The constant-output letter at `0 < p < n`
### 4.1 Dimension Lemma D (GLM-INFERENCE)
Hypotheses: `X` integral, `K` finite-left, `0 < p < n`, `c = Σ_{j=1}^s γ_j • at (c_j)` with `γ_j ≠ 0`,
`coht c_j = p`, `C_j := {c_j}̄` (`dim C_j = n − p > 0`), and `∀ x atom, ∃ λ, Φ_K (at x) = λ • c`. Then:
(i) every `z ∈ K` with `coht (pr₁ z) = p` and `coht (pr₂ z) = p` has `pr₂ z ∈ {c_1, …, c_s}` (it contributes
`e_z > 0` to the coefficient of `at (pr₂ z)`, and `at (y)` has support `{y}`);
(ii) for such `z`, `Z := {z}̄ ⊂ K` is irreducible closed with generic point `z`, `dim Z = n − p`, `pr₁ Z = W_{pr₁ z}`,
`pr₂ Z = C_j`; `pr₁|_Z` and `pr₂|_Z` are generically finite of generic degrees `δ_z = [κ(z) : κ(pr₁ z)]` and
`e_z = [κ(z) : κ(c_j)]` (Lemma A′ applied to `z`);
(iii) the image `q` of `z` in `X × X` is a point with `pr₁ q = pr₁ z`, `pr₂ q = c_j`, `κ(q) = κ(z)`. The points of
`X × X` with these two projections are the points of `Spec (κ(pr₁ z) ⊗_ℂ κ(c_j))`; their closures are the irreducible
closed subsets of `W_{pr₁ z} × C_j` of dimension between `n − p` and `2(n − p)`. A finite-left `K` meets this set
only in points `q` with `dim {q}̄ = n − p` ("graph-type": `κ(pr₁ z)` and `κ(c_j)` generate a field of transcendence
degree `n − p` inside `κ(q)`), never in a point whose closure is `W_{pr₁ z} × C_j` (`dim 2(n−p) > n − p`);
(iv) `Φ_K (at x) = Σ_j n_j (x) • at (c_j)`, `n_j (x) := Σ_{z ∈ K.leftFiberFinset x.1, K.right z = c_j} w (K.right) z ∈ ℤ_{≥0}`;
so `Φ_K (at x) = g (cl (at x)) • c` forces `n_j (x) = g (cl (at x)) • γ_j ∈ ℤ_{≥0}` for all atoms `x` and all `j`;
(v) `K_j := K ∩ pr₂⁻¹ (C_j)` is finite-left (closed subscheme of `K`); the surviving points lie in `⋃_j K_j`, each the
generic point of an `(n−p)`-dimensional component of `K_j ×_X W_x` dominating `C_j`.
### 4.2 What is NOT forced (the item's argument, corrected)
"`K ⊆ X × {c_j}`" is false: `{c_j}` is a non-closed point, `X × {c_j}` is no subscheme, and the surviving points
`(x, c_j)` (atom `x`) are not a closed subset of `X × X`. "`pr₂` is the constant map to `c_j`" is false: `pr₂|_Z` is
a generically finite cover of `C_j` (degree `e_z ≥ 1`). "`K = X × C_j` is forced" is false: the closures of the
surviving points have dimension `n − p`, not `2n − p`, and `X × C_j` has infinite left fibers (`dim C_j > 0`).
### 4.3 CM-B — a constant-output letter realized by an owner carrier at `0 < p < n`
`X = P¹_a × P¹_b` (`n = 2`), `p = 1`, `φ := (a, b) ↦ (a, 0)` (a `ComplexSchemeEndomorphism V`),
`K := graphCorrespondence φ` (FCC:231-244), `c_j := η_{P¹ × {0}}`, `c := at (c_j)` (`dim C_j = 1 > 0`),
`F := {pt} × P¹`, `g (y) := ⟨y ∪ [F], [X]⟩`. By W22 T3, `Φ_K (at x) = [κ(W_x) : κ(φ x)] • at (φ x)` if `coht (φ x) = 1`,
else `0`. For a curve `W` dominating `P¹_a`: `φ x = c_j`, weight `deg (pr_a|_W)`; for `W = {a = c}`: `φ x` is closed,
`Φ = 0`. Honest `cl`: `deg (pr_a|_W) = [W] · [F]` (the general fiber of `W → P¹_a` has that many points) and
`[{a = c}] · [F] = 0`; so `Φ_K (at x) = g (cl (at x)) • c` for EVERY atom, as a cycle identity. Check: classes
`(α, β) = α[P¹×{pt}] + β[{pt}×P¹]`, `g = α`: `Δ = (1,1) ↦ 1`, `{a = b²} = (2,1) ↦ 2`, `{a = 0} = (0,1) ↦ 0`.
### 4.4 Verdict
Constant-output letters are NOT obstructed at `0 < p < n`. The realizable ones are those whose coefficient function
`a_j(x) = g (cl (at x)) γ_j` is a "degree function" (a ℚ-combination of generic degrees of generically finite maps
`Z → C_j` with `Z` inside a finite-left carrier); this is exactly what W18 §2.4/§4 and USC §2-3 (REPO-PAPER) construct
(`L ×_{P^m} Z`, output `[Z]`, coefficient `s_W(L)`). The trap of WF:484-488 is escaped by such a letter only if the
licence and `g (cl b) ≠ 0`, `q (cl c) ≠ 0` hold (W18 §1); W22 §5 T4 shows the trap pivot itself forbids this.
### 4.5 Remaining statement (R) (GLM-INFERENCE, exact)
Fix `0 < p < n`, `g : E →ₗ[ℚ] ℚ`, `c = Σ_j γ_j at (c_j)`, `a_j (x) := g (cl (at x)) • γ_j`. Then
`licensed H p (g.smulRight (cl c))` iff (i) `cl c ∈ U ∨ g|_U = 0`, and (ii) there are finite-left carriers `K_i`,
`q_i ∈ ℚ`, such that (α) each `K_i`'s point action descends along `cl` (OWNER `PreservesFiniteClassRelations cl
(K_i.transition p)`, GSTClassicalHodgeNativePointRelationDescent.lean:333-338, i.e. a linear `T_i` with
`T_i (cl (at x)) = cl (Φ_{K_i} (at x))` exists), and (β) `Σ_i q_i cl (Φ_{K_i} (at x)) = g (cl (at x)) • cl c` for
all atoms `x`. ((β) + (α) ⇒ the word: adjust one letter's operator by `D − A`, which kills `range cl` — this is
`point_adjust`, WF:572-595.) Sufficient for (β) with no kernel: the CYCLE identity `a_j (x) = Σ_i q_i n_j^{(i)} (x)`
(`n_j^{(i)}` as in D(iv)). (R4, OPEN) For the owner's free `cl` neither (α) nor the factorization is decidable from
the axioms; for honest Hodge data the factorization is the unformalized USC §1-3 content, of which CM-B is a case.

## 5. (e) The two grades outside `0 < p < n`
**`p = n`.** Atoms are closed points; `c = Σ_j γ_j [c_j]`, `c_j` closed. `K_j := graphCorrespondence (const_{c_j})`
with `const_{c_j} := V.structureMap ≫ c_j` (`c_j : Spec ℂ → V.X` the ℂ-point; `over_base` holds by
`c_j ≫ V.structureMap = 𝟙`) has carrier `X`, left projection `𝟙`, right projection `const_{c_j}`, image
`X × {c_j} ⊂ X × X`. Atom action (W22 T3): `Φ_{K_j} (at x) = [κ(x) : κ(c_j)] • at (c_j) = at (c_j)` for every closed
`x` (`κ(x) = κ(c_j) = ℂ`). Multiplicities: every fiber point of any finite-left `K` over a closed `x` is closed with
`e_z = 1`, so `Φ_K (at x) = Σ_{z ∈ fiber(x)} at (pr₂ z)` (set-theoretic image multiset). Hence the carrier
`X × supp (c)` (reduced, or with the non-reduced structure of an integral `c`) realizes `Σ_j [c_j]`, NOT `c`: the
coefficients `γ_j` are invisible. The word `Σ_j γ_j K_j` (`graphCorrespondenceCycle`-based, Operator:318-321)
realizes `x ↦ c`. For the letter `x ↦ g (cl (at x)) • c`: honest `cl` gives `cl (at x) = [pt]` for all closed `x`,
so the coefficient is constant and the word `Σ_j (g [pt]) γ_j K_j` realizes it — every probe works at grade `n`.
For a free `cl` the coefficient `x ↦ g (cl (at x)) γ_j` must be a ℚ-combination of fiber-count functions
`n_j (x) = #{z ∈ fiber(x) : pr₂ z = c_j}` (a single carrier: nonnegative integers, §3 grade-`n` constraint).
**`p = 0`.** `X` integral: the only atom is `η_X`, `c = γ • at (η_X)`. `Δ := graphCorrespondence (𝟙)` has
`Φ_Δ (at η) = at (η)`; `K₀ := graphCorrespondence (const_{x₀})` has `Φ_{K₀} (at η) = 0` (`pr₂ z = x₀` closed,
`coht = n ≠ 0`). With `q := g (cl (at η)) • γ`: if `q ≠ 0` the letter `(Δ, T/q)` (`T := g.smulRight (cl c)`)
satisfies its point spec and `[(q, (Δ, T/q))]` has operator `T`; if `q = 0` the letter `(K₀, T)` satisfies its spec
and `[(1, (K₀, T))]` has operator `T`. So at `p = 0` every constant-output letter is licensed, and
`licensed H p (g.smulRight (cl c)) ↔ cl c ∈ U ∨ g|_U = 0`. Reducible `X` (not excluded by GSTProjectiveOverC.lean:75-79):
atoms `η_i` of components `X_i`; by (ii)-type reasoning a surviving `z` over `η_i` with `pr₂ z = η_k` needs
`dim X_i = dim X_k` and a generically finite cover `Z ⊂ X_i × X_k` of that dimension inside a finite-left carrier;
components of different dimensions are unreachable from each other at grade `0`.

## 6. Paid / assumed / open
* OWNER (quoted): §1.1 table; `graphCorrespondence`, `pairCorrespondence`, `toFiniteClosedCorrespondence`,
  `transpose`, `precompose`, `strictGraph`; `graphCorrespondence_nativeOperator_eq_pushforward` (Operator:202-224);
  `cycleClass_nativeOperator` under a supplied point spec (Operator:277-288); `point_adjust` (WF:572-595).
* GLM-INFERENCE (this item): Lemma A′, the generic-degree reading of §3, Lemma D, (R), §5.
* GLM-PROPOSED (unchecked): §8.
* ASSUMED classical (authenticates only): `coht y = n − dim {y}̄`; dimension theorem for fibers of finite-type
  morphisms; finite + equal transcendence degree ⇒ finite field extension; closed immersion induces an isomorphism
  of residue fields; geometric fiber counts of finite flat morphisms are constructible and lower semicontinuous;
  intersection numbers on a surface depend only on the class (`[W] · [F]`, `cl (at x) = [pt]`).
* OPEN: (R4) for the free `cl`; a Lean term for a carrier that is a nontrivial left cover (none exists at the pin, §1.2);
  the Mathlib fact that the constant map at a closed ℂ-point is a `ComplexSchemeEndomorphism` and that its
  residue degree at closed points is `1`.

## 7. Counter-models and failed identities
* **CM-A (semicontinuity fails at `0 < p < n`).** `X = P¹ × P¹`, `p = 1`, `f = (a, b) ↦ (a², b)`, `K = graphCorrespondence f`
  (finite flat of degree 2; `d = 1`, `d′ = 2`). `s_K (η_W) = deg f|_W = gcd (2α, β)` for a primitive curve class
  `(α, β)`: `2` iff `β` even (`(1,0) ↦ 2`, `(1,2) ↦ 2`, `(3,2) ↦ 2`), `1` iff `β` odd (`(1,1) ↦ 1`); `s_K (x) = 0`
  for closed `x` (`coht (f x) = 2 ≠ 1`); `s_K (η_X) = 0`. `{s_K ≥ 2}` contains `η_{P¹×{c}}` and no closed point:
  not constructible. Check: 0 violations for `0 ≤ α, β ≤ 6` primitive of "`β` even ⟺ `gcd (2α, β) = 2`".
* **CM-B (§4.3).** The item's "no finite-left carrier realizes the constant-output letter as a cycle identity for
  `0 < p < n`" is false; the carrier is an owner `graphCorrespondence`.
* **FI1 (the item's step).** "Fiber over every `W` lies in `W × {c_j}` ⇒ `K ⊆ X × {c_j}` ⇒ `pr₂` constant ⇒
  `K = X × C_j` ⇒ infinite fibers." The first clause is true for the surviving fiber points (D(i)); each later
  clause is false (§4.2). Next definition: the degree functions of D(iv)/(R).
* **FI2 (the item's step).** "`Σ_z e_z(x)` is constructible and lower semicontinuous on the good locus" — true at
  grade `n` (fiber counts), false at grades `0 < p < n` (CM-A). Next definition: at these grades only the bound
  `s_K ≤ d d′` and the factorization (R) survive.
* **FI3.** "The carrier `X × c` realizes `x ↦ c` at `p = n`": it realizes `Σ_j [c_j]` (coefficients invisible, FCC:31-34);
  `c` itself needs the word `Σ_j γ_j K_j`.

## 8. Candidate Lean for the integrator (GLM-PROPOSED, unchecked; no Lean file written)
```lean
open GSTClassicalHodgeFiniteClosedCorrespondence GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTNativeCodimensionCyclePresentation GSTClassicalHodgeProjectivePointTransport
variable {V : SmoothProjectiveComplexScheme}

/-- L1. Coefficient form of the atom action (OWNER up to `simp`). If `simp` stalls, go through
`targetAtomPresentation_eq_single` / `_eq_zero` with `split`. -/
theorem nativePointImage_eq_fiber_combination (K : FiniteClosedCorrespondence V) (p : ℕ)
    (x : CodimensionPoint V.X p) : K.nativePointImage p x =
      ∑ z ∈ K.leftFiberFinset x.1, (if h : Order.coheight (K.right z) = p then
        pointResidueWeight K.right z • codimensionPointCycle V.X p ⟨K.right z, h⟩ else 0) := by
  rw [nativePointImage, transition_eq_fiber_sum]
  simp [realizeFiniteCodimensionPresentation, realizePresentationLinear,
    realizeFiniteCodimensionPresentation_single, targetAtomPresentation]

-- L2 (Lemma D(i)) — statement for the integrator, NO proof attempted (route below). `hpos` isolates two facts
-- about the weight that are not Lean-proved here: the cast of `residueDegree` is nonnegative, and it is
-- positive on points of coheight `p` (paper, §3).
-- theorem constant_output_forces_right_images (K : FiniteClosedCorrespondence V) (p : ℕ)
--     (c : codimensionCycles V.X p)
--     (hc : ∀ x : CodimensionPoint V.X p, ∃ q : ℚ, K.nativePointImage p x = q • c)
--     (hpos : ∀ z : K.carrier, 0 ≤ pointResidueWeight K.right z ∧
--       (Order.coheight (K.right z) = p → 0 < pointResidueWeight K.right z))
--     {x : CodimensionPoint V.X p} {z : K.carrier} (hz : z ∈ K.leftFiberFinset x.1)
--     (hco : Order.coheight (K.right z) = p) :
--     presentationOfNativeCycle V.X p c ⟨K.right z, hco⟩ ≠ 0
-- Route: `nativePointImage`, `presentation_realizeFiniteCodimensionPresentation`, `transition_eq_fiber_sum`,
-- `Finset.sum_apply`, `Finset.single_le_sum (fun z' _ => (hpos z').1) hz`, `targetAtomPresentation_eq_single p z hco`,
-- `(hpos z).2 hco` give a nonzero coefficient of the image at `⟨K.right z, hco⟩`; then `hc x`, linearity of
-- `presentationOfNativeCycle` and `mul_eq_zero` transfer it to `c`.

/-- L3 (CM-B type). A graph realizes a constant-output letter when the right image of every atom is the fixed
atom `c₀` and the probe reads the residue degree. Proof through OWNER lemmas only (unchecked). -/
theorem graph_realizes_constant_output (H : HodgeBigradedBettiData V) (p : ℕ)
    (f : GSTClassicalHodgeAnalytificationFunctoriality.ComplexSchemeEndomorphism V) (c₀ : CodimensionPoint V.X p)
    (hf : ∀ x : CodimensionPoint V.X p, f.hom x.1 = c₀.1)
    (g : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ)
    (hg : ∀ x : CodimensionPoint V.X p, g (H.cycleClass p (codimensionPointCycle V.X p x)) =
      (Scheme.Hom.residueDegree f.hom x.1 : ℚ)) :
    (graphCorrespondence f).RealizesAmbientOnPoints (H := H) (p := p)
      (g.smulRight (H.cycleClass p (codimensionPointCycle V.X p c₀))) := by
  intro x
  have hcod : Order.coheight (f.hom x.1) = p := by rw [hf x]; exact c₀.2
  have hpt : (⟨f.hom x.1, hcod⟩ : CodimensionPoint V.X p) = c₀ := Subtype.ext (hf x)
  rw [← nativeOperator_point (graphCorrespondence f) p x, graphCorrespondence_nativeOperator_eq_pushforward,
    smoothProjectiveNativePushforward_point, nativePointPushforward_eq f.hom p x hcod, hpt, map_smul,
    pointResidueWeight, ← hg x, LinearMap.smulRight_apply]
```
Integrator notes: L1 is the definitional unfolding of `transition` (FCC:134-139, 183-189). L2 is a statement
only (its hypotheses `hpos` are the paper facts of §3; nothing else is needed). L3 uses `nativeOperator_point`
(Operator:124-137), `graphCorrespondence_nativeOperator_eq_pushforward` (Operator:202-224),
`smoothProjectiveNativePushforward_point` (GSTClassicalHodgeProjectivePointTransport.lean:219-231),
`nativePointPushforward_eq` (:141-151); its hypotheses `hf`, `hg` are what CM-B verifies on paper (`φ x = c₀`
for every atom, `g (cl (at x)) = deg (φ|_{W_x})`). To license the letter one still needs
`graphRealized`-type descent of the graph's point action (W22 §4(ii), SUPPLIED spine field) and `cl c ∈ U`.
Checks: inline `python3 -I` (§7 CM-A/CM-B).
