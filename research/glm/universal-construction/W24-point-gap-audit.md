# W24 cross-audit — point agreement, the constant-output letter, and what `licensed` needs (GLM worker 24, 2027-01-01)

Independent re-audit of `research/glm/session-037/W24-point-gap-audit.md`. Branch `glm53/universal-gst-word`
(HEAD 136ef5b9); the audited block of `GSTSWordFusion.lean` in the working tree is byte-identical to Astra's
c4c5875a and d1aaaedf. No Lean was run: every Lean item below is GLM-PROPOSED (unchecked).

## (a) What `licensed` really requires

OWNER, `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76` (three fields; nothing follows the last):
```lean
67 structure RealizedFiniteClosedCorrespondence
71   geometry : FiniteClosedCorrespondence V
72   cohomologyOperator :
73     RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
74       RationalSingularCohomology H.analytification (2 * p)
75   realizes_on_points :
76     geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator
```
OWNER, `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237`:
```lean
231 def RealizesAmbientOnPoints (K : FiniteClosedCorrespondence V)
233     (T : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] …) : Prop :=
235   ∀ x : CodimensionPoint V.X p,
236     H.cycleClass p (K.nativePointImage p x) =
237       T (H.cycleClass p (codimensionPointCycle V.X p x))
```
OWNER, `GSTClassicalHodgeAtomicSpan.lean:129-136` (span of the point classes, `pointCycleClassSpan`, `:48-51`):
```lean
129 theorem smoothProjective_cycleClass_range_eq_atomic_span
133     LinearMap.range (H.cycleClass p) =
134       pointCycleClassSpan p (H.cycleClass p) := by
135   letI : CompactSpace V.X := smoothProjectiveCompactSpace V
136   exact cycleClass_range_eq_pointCycleClassSpan p (H.cycleClass p)
```
OWNER, `GSTSOriginalWord.lean:19-22`; a word is `List (ℚ × RealizedFiniteClosedCorrespondence V H p)`
(`…Algebra.lean:201-208`) and `realizedWordPair` sums `q • R.operatorPair` (`:256-262`):
```lean
19 def licensed (A : Module.End ℚ (RationalSingularCohomology H.analytification (2*p))) : Prop :=
20   (∃ W : RealizedCorrespondenceWord V H p, (realizedWordPair W).cohomologyOperator = A) ∧
21   ∀ y ∈ rationalHodgeSubspace (H.hodgeBigrading p),
22     A y ∈ rationalHodgeSubspace (H.hodgeBigrading p)
```
OWNER, `GSTSWordFusion.lean:572-587` (statement `:572-580`; the letter and the whole point proof `:582-587`):
```lean
572 theorem point_adjust (D : Module.End ℚ E)
575     (matchOn : ∀ x : CodimensionPoint V.X p,
576       (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) =
577         D (H.cycleClass p (codimensionPointCycle V.X p x))) :
578     ∃ W' : RealizedCorrespondenceWord V H p,
579       (realizedWordPair W').cycleOperator = (realizedWordPair W).cycleOperator ∧
580       (realizedWordPair W').cohomologyOperator = D := by
582   let S : RealizedFiniteClosedCorrespondence V H p :=
583     ⟨R.geometry,R.cohomologyOperator + (D - A),by
585       rw [R.realizes_on_points x,LinearMap.add_apply,LinearMap.sub_apply]
```
OWNER, `GSTSWordFusion.lean:599-619` (statement `:599-606`; nil case `:611-616` uses the atomic-span theorem):
```lean
599 theorem point_gap (D : Module.End ℚ E) (b : codimensionCycles V.X p)
601     (absent : ∀ W : RealizedCorrespondenceWord V H p,
602       (realizedWordPair W).cohomologyOperator ≠ D)
604     ∃ x : CodimensionPoint V.X p,
605       (realizedWordPair W).cohomologyOperator (H.cycleClass p (codimensionPointCycle V.X p x)) ≠
606         D (H.cycleClass p (codimensionPointCycle V.X p x)) := by
612       rw [smoothProjective_cycleClass_range_eq_atomic_span V H p]
618     obtain ⟨W',_,eq⟩ := point_adjust H p D (a :: w) a.2 h
```
**Conclusion (GLM-INFERENCE, paper proof from the quotes).** By the atomic-span theorem, `realizes_on_points`
for a letter `(K, T)` is exactly `T (cl b) = cl (K.nativeOperator p b)` for every cycle `b` (evaluate on the
point generators, where `nativeOperator` is `nativePointImage`, and extend linearly). Hence
`licensed H p A` holds iff `A = Σ qᵢ Tᵢ` where each `Tᵢ` agrees on `range cl` with `cl ∘ nativeOperator Kᵢ`
for an actual finite closed correspondence `Kᵢ`, and `A (U) ⊆ U`. The CYCLE side is therefore pinned on
`range cl`: `A|range cl = Σ qᵢ (cl ∘ nativeᵢ)`. The cohomological side off `range cl` is free, chosen letter by
letter; `licensed` touches it only through `A (U) ⊆ U`. That is the content of `point_adjust` (any `D` agreeing
with a word on all point classes is a word operator) and `point_gap` (its converse), i.e. *`D` is a word operator
iff `D` agrees with some word operator on every point class.* For the constant-output letter
`A = g.smulRight (cl c)` the pinned part is `A (cl b) = g (cl b) • cl c`, so it is licensed iff some word `W`
satisfies `cl (cycleOp W b) = g (cl b) • cl c` for all `b` (cycle agreement modulo `ker cl`) and
`g y • cl c ∈ U` for `y ∈ U` (automatic when `cl c ∈ U`). The owner uses the Hodge clause exactly so at `:674-675`.

## (b) The multiplicity condition

OWNER, `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78`:
```lean
72 structure FiniteClosedCorrespondence (V : SmoothProjectiveComplexScheme) where
74   carrier : Scheme
75   intoProduct : carrier ⟶ selfProduct V
76   closedImmersion : IsClosedImmersion intoProduct
77   leftFiber_finite : ∀ x : V.X,
78     ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite
```
OWNER, `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean`: `targetAtomPresentation` (`:120-130`) is
`Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight K.right z)` when `Order.coheight (K.right z) = p` and `0`
otherwise (lemma `:173-174`); `transition p x = (K.leftFiberFinset x.1).sum (K.targetAtomPresentation p)` (`:134-139`);
`nativePointImage K p x := realizeFiniteCodimensionPresentation V.X p (K.transition p x)` (`:143-148`).
`pointResidueWeight f x = (Scheme.Hom.residueDegree f x : ℚ)` (`GSTClassicalHodgeProjectivePointTransport.lean:54-56`).
`codimensionCycles X p = {Z : AlgebraicCycle X ℚ | Z.support ⊆ {x | Order.coheight x = p}}`
(`GSTGeometricRealizationStage2D.lean:42-46`): `c` is a finite ℚ-combination of coheight-`p` points.

**(b1) Exact atom coefficient (GLM-PROPOSED; OWNER definitions plus linearity of `realizeFiniteCodimensionPresentation`).**
For `x, P : CodimensionPoint X p`:
`coeff_P (nativePointImage K p x) = Σ_{z ∈ leftFiberFinset x.1, K.right z = P.1} residueDegree K.right z`.
The weight depends on `z`, not only on `P`: for non-closed `P` it is a function-field degree and is unbounded.
NOT CHECKED: the definition of `Scheme.Hom.residueDegree` at a non-closed point was not located.

**(b2) What constant output forces (GLM-INFERENCE).** Let `0 < p < n` and let `z` be a point of the carrier with
`K.right z = P`, `coheight P = p`, `K.left z = x`, `coheight x = p`.
1. `z` is not closed: `right` is locally of finite type and sends closed points to closed points; `P` is not closed.
2. `Z := closure {z}` is irreducible with generic point `z`, so `dim Z ≥ 1`.
3. `left` is finite. The carrier is closed in the projective `X × X`, hence projective, so `left` is proper;
   its fibres are finite sets by `:77-78`, so it is quasi-finite; a proper quasi-finite morphism of finite
   presentation is finite (Zariski's Main Theorem). Hence `dim Z = dim left (Z)` and `x` is the generic point of `left (Z)`.
4. Therefore `left (Z) = closure {x}` and `dim Z = n − p`. `right` is closed (closed immersion, then the second
   projection, closed because `X` is projective), so `right (Z)` is closed irreducible, contains `P`, hence contains
   `Y_P := closure {P}`, and `dim right (Z) ≤ n − p = dim Y_P` forces `right (Z) = Y_P`.
So closedness forces an irreducible closed `Z ⊆ carrier` of dimension `n − p` inside `closure {x} × Y_P`, dominant
onto both factors: a multisection, with finite left fibres. It does not force `X × Y_P ⊆ carrier`.

**(b3) The sketched inference is false.** "Atom images `= g (cl pt_x) • c` ⇒ `K ⊆ X × closure c` ⇒ left fibres of
dimension `dim c`" needs `K = X × |c|`. A constant atom image needs, for each live `x` and each `P ∈ supp c`, ONE
point of the fibre over `(x, P)`, the generic point of one multisection. Points of `X × X` are not pairs: the
closure of a point with projections `(x, P)` has dimension `n − p`, not `2 (n − p)`.

Counter-model (GLM-INFERENCE; smallest found). `X = ℙ¹ × ℙ¹` (`n = 2`), `p = 1`, `c = [ℙ¹ × {b₀}]` (dimension
`n − p = 1 > 0`), `f (a, b) = (b, b₀)`, `K` the graph of `f` (carrier `≅ X`, left fibres singletons, closed because
`X` is separated), `g` any functional with `g F_a = 1`, `g F_b = 0`, where `F_a = [{a₀} × ℙ¹]`, `F_b = [ℙ¹ × {b₀}]`.
For `x` the generic point of an irreducible curve `D` of class `α F_a + β F_b`: if `α ≥ 1` then `D → ℙ¹` by the second
projection is surjective of degree `α`, `f x = (η, b₀)` is the generic point of `ℙ¹ × {b₀}` (coheight 1) and the
residue degree is `α`; if `α = 0` then `f x` is closed and the atom is `0`. By (b1),
`nativePointImage K 1 x = α • c = g (cl pt_x) • c` for EVERY codimension-1 point `x`. So a finite-left carrier inside
`X × closure c` has singleton left fibres: the proposed contradiction for `0 < p < n` does not exist. Furthermore
`(K, g.smulRight (cl c))` is a `RealizedFiniteClosedCorrespondence`, and `g (cl c) = g F_b = 0`, the shape
`failure_split` calls absent (`gc : g (H.cycleClass p c) = 0`, `:660-662`), is here realized by a genuine letter.
Its cycle operator is the truncated pushforward `D ↦ deg (D → ℙ¹) • c`; no multiplicity bound holds, because the
coefficients are residue degrees.
Consistency with the owner: `failure_split` obtains its witness only after `(word_or_native_trap …).resolve_left fail`
(`:645-646`) and then through `licensed` and the trap (`:671-677`), not through geometry. In the counter-model the
licensed letter forces every trap detector to vanish on `range cl = H² (X, ℚ)`, so the trap's first disjunct (a cyclic
certificate) holds there; no conflict.

**Exception `p = n` (as requested).** Then `c` is a 0-cycle, `Y_P = {P}`, and `X × c` (the disjoint union over
`P ∈ supp c` of the graphs of the constant maps `x ↦ P`) is closed in `X × X` with left fibres of cardinality
`|supp c|`: finite. Closedness forces nothing infinite because the multisection of (b2) is `X × {P}` itself. The
statement is correct, but it is not an exception: (b3) realizes constant output at `p < n` as well.

Still true (GLM-PROPOSED): `(g ∘ cl).smulRight c` is a word cycle operator only if it is a signed ℚ-sum of truncated
pushforwards by actual correspondences. Which `g` arise for a given `c` is OPEN; the counter-model gives
`g = pairing with a fibre class`.

## (c) Comparison with session-037's W24

| # | Claim of the note | Verdict | Evidence |
|---|---|---|---|
| 1 | Point agreement constrains an operator only on `range cl`; off-range action is free (`D − A`, `g`) | AGREED | `:67-76` three fields; `:582-587` proves only the point field |
| 2 | For Hodge `α ∉ range cl`, point data determines `q (T α)` iff `α ∈ range cl` | AGREED (paper check; its Lean unchecked) | holds even inside licensed pairs: `T + f.smulRight α`, `f` vanishing on `range cl`, is licensed and changes `q (T α)` |
| 3 | `E`, `U` are the notations of `:476-477` | DISAGREED (line numbers) | they are at `:474-475` in working tree, d1aaaedf, c4c5875a; `:476` is blank |
| 4 | Quotes of `transferPair :557-560`, `point_adjust :572-580`, `point_gap :599-606`, `failure_split :626-642` | AGREED | verbatim match with the working tree |
| 5 | `point_gap` + `point_adjust` = "`D` word operator iff it point-agrees with some word operator" | AGREED | `:611-616`, `:617-619` |
| 6 | `failure_split` witness `g` pinned by `g (cl b) = 1`, `g (cl c) = 0`; `absent` via `licensed` + trap | AGREED | `:655-662`, `:671-677` |
| 7 | Gap already in the structure: one geometry, several operators | AGREED | `:582-583` reuses `R.geometry` |
| 8 | `word_hodge` is an off-range assertion (`KrylovFinale.lean:56-58`) | AGREED | lines read: `cohomologyOperator alpha.1 ∈ rationalHodgeSubspace` |
| 9 | Only importer is `GSTSUniversalRead.lean`; no consumer outside | AGREED, with update | importer list confirmed; `GLMProposed/GLMS37W23.lean`, `GLMS37W24.lean` now mention the names (abstract, no import) |
| 10 | `GLMS37W24.lean` 144 lines, `import Mathlib` only; `exists_dual_map_eq_bot_of_notMem` at `GSTRelativeGramTrace.lean:103` | NOT CHECKED (Lean) | file exists, 144 lines; the Mathlib name occurs at `:103` |
| 11 | Slice audit table (S12 modules) | NOT CHECKED | out of scope |
| 12 | Conclusion on the constant-output letter | SAME on the off-range point; it did not ask realizability | the note treats `transferPair` as abstract and derives "absent" from `fail` + trap; it makes no geometric claim, so nothing in it conflicts with (b3) |

The note did not reach a different conclusion about the constant-output letter: it says its off-range action is
free and that `failure_split`'s witness is absent under `fail`. It never states whether the cycle operator is
realizable; (b3) shows it can be.

## (d) `point_adjust` / `point_gap` between d1aaaedf and c4c5875a

Unchanged. `diff` of the block from `def transferPair` through the line before `theorem failure_split` is empty;
the anchors sit at the same lines in both (`transferPair :557`, `point_adjust :572`, `point_gap :599`,
`failure_split :626`); `git diff --stat c4c5875a -- GSTSWordFusion.lean` is empty, so the working tree equals
c4c5875a for the whole file. d1aaaedf ("Cancel the two native coefficients directly in point_adjust") is the last
change to the block; c4c5875a ("Construct one physical S bank …") did not touch it.

## (e) Candidate Lean statement for the integrator (GLM-PROPOSED, Mathlib only, unchecked)

```lean
variable {C E : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup E] [Module ℚ E]

/-- One letter: a native cycle operator and a cohomology operator realising it through `cl`
    (`RealizesAmbientOnPoints` after `smoothProjective_cycleClass_range_eq_atomic_span`). -/
structure Letter (cl : C →ₗ[ℚ] E) where
  native : C →ₗ[ℚ] C
  op : E →ₗ[ℚ] E
  realizes : ∀ b, op (cl b) = cl (native b)

/-- Signed rational sum of letters (`realizedWordPair`). -/
def IsWordOperator (cl : C →ₗ[ℚ] E) (A : E →ₗ[ℚ] E) : Prop :=
  ∃ W : List (ℚ × Letter cl), A = ∑ q in W, q.1 • q.2.op

/-- Abstract licence (`GSTSOriginalWord.lean:19-22`). -/
def Licensed (cl : C →ₗ[ℚ] E) (U : Submodule ℚ E) (A : E →ₗ[ℚ] E) : Prop :=
  IsWordOperator cl A ∧ ∀ y ∈ U, A y ∈ U

/-- (a) A letter is determined by its restriction to `range cl`. -/
theorem Letter.of_rangeAgree {cl : C →ₗ[ℚ] E} (L : Letter cl) {t : E →ₗ[ℚ] E}
    (h : ∀ y ∈ LinearMap.range cl, t y = L.op y) : Letter cl :=
  ⟨L.native, t, fun b => by rw [h _ ⟨b, rfl⟩, L.realizes b]⟩

/-- (a) `point_adjust`: range agreement with a word operator gives a word operator. -/
theorem isWordOperator_of_rangeAgree {cl : C →ₗ[ℚ] E} [Nonempty (Letter cl)] {A D : E →ₗ[ℚ] E}
    (hA : IsWordOperator cl A) (h : ∀ y ∈ LinearMap.range cl, D y = A y) :
    IsWordOperator cl D

/-- (a) The constant-output letter is licensed iff its cycle action is a word action modulo `ker cl`. -/
theorem licensed_smulRight {cl : C →ₗ[ℚ] E} {U : Submodule ℚ E} [Nonempty (Letter cl)]
    (g : E →ₗ[ℚ] ℚ) (c : C) :
    Licensed cl U (g.smulRight (cl c)) ↔
      ((∃ W : List (ℚ × Letter cl), ∀ b,
          cl ((∑ q in W, q.1 • q.2.native) b) = g (cl b) • cl c) ∧
       ∀ y ∈ U, g y • cl c ∈ U)
```
Proof shapes: the first by `rw`; the second by prepending `(1, ⟨L.native, L.op + (D - A), _⟩)` and `(-1, L)` to
the list realising `A`; the third: forward from the realising list and `Letter.realizes`, backward from the second
clause and `isWordOperator_of_rangeAgree`. In-repo companion (owner names, coefficient API to be adapted):
`theorem nativePointImage_coeff (K : FiniteClosedCorrespondence V) (p : ℕ) (x P : CodimensionPoint V.X p) :
(K.nativePointImage p x) P.1 = ∑ z ∈ K.leftFiberFinset x.1 with K.right z = P.1, pointResidueWeight K.right z`.

## Paid / assumed / open
PAID (OWNER): the quoted structure, predicate, atomic-span theorem, `licensed`, `point_adjust`, `point_gap`,
`failure_split`, `word_or_native_trap`. ASSUMED (standard, authenticating only): proper quasi-finite is finite;
locally finite type maps send closed points to closed points; closed projections; residue degree equals the
function-field degree at a non-closed point (NOT CHECKED in the repo); the intersection numbers on `ℙ¹ × ℙ¹`.
OPEN: which `g` arise for a given `c`; the gap between on-the-nose and modulo-`ker cl` cycle agreement; whether the
counter-model can be built from the owner's `graphCorrespondence` (`…Operator.lean:181-191`).
