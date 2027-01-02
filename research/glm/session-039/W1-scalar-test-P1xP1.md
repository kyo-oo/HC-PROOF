# W1 — The scalar test on P¹×P¹ worked on actual graphs (paper, with owner definitions quoted)

## Assignment
Assignment 1 (session 039): work out `scalarTest z q R` on `X = P¹×P¹`, `p = 1`, bank `(z 0, z 1) = (h-curve, v-curve)`
from the owner's definitions (`graphCorrespondence`, `targetAtomPresentation`, `pointResidueWeight`, `nativeOperator`);
compute the matrices of the four candidate graphs, the scalar for general `q i = a i • h* + b i • v*`, the
dichotomy, the hypothesis "cl B outside ℚy", and pay the geometry (which Lean instances exist).

## Answer in one sentence (PROVED-PAPER; the "id-or-swap dichotomy" as stated is FALSE — corrected below)
On the bank `(h, v)` the four graphs have matrices `M_id = [[1,0],[0,1]]`, `M_(a,c) = [[1,0],[0,0]]`,
`M_swap = [[0,1],[1,0]]`, `M_(b,c) = [[0,1],[0,0]]`; the scalar is `tr(M_f · Q)` with `Q = [[a0,b0],[a1,b1]]`,
i.e. `a0 + b1` (id), `a0` ((a,c)), `b0 + a1` (swap), `a1` ((b,c)); id and swap are BOTH silent on a 2-plane of
nonzero `q` (e.g. `q 0 = v*, q 1 = -h*` for every `y`), so they do not form a dichotomy, but the two rank-one
projections plus id and swap do (only `q = 0` is missed by every rank-one graph), and the letter for the id case already
exists in Lean as `diagonalRealized`.

## Exact statements relied on (file:line, quoted)
* `GSTClassicalHodgeFiniteClosedCorrespondence.lean:72-78` — `structure FiniteClosedCorrespondence (V) where
  carrier : Scheme; intoProduct : carrier ⟶ selfProduct V; closedImmersion : IsClosedImmersion intoProduct;
  leftFiber_finite : ∀ x : V.X, ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite`.
* `:120-130` — `targetAtomPresentation K p z := by_cases hz : Order.coheight (K.right z) = p;
  · exact Finsupp.single (⟨K.right z, hz⟩ : CodimensionPoint V.X p) (pointResidueWeight K.right z); · exact 0`.
* `:134-139` `transition K p x := (K.leftFiberFinset x.1).sum (K.targetAtomPresentation p)`;
  `:143-148` `nativePointImage K p x := realizeFiniteCodimensionPresentation V.X p (K.transition p x)`.
* `:152-179` — `targetAtomPresentation_eq_single` (coheight `= p` ⇒ `Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight K.right z)`)
  and `targetAtomPresentation_eq_zero` (coheight `≠ p` ⇒ `0`).
* `:231-244` — `graphCorrespondence (f : ComplexSchemeEndomorphism V) : FiniteClosedCorrespondence V where
  carrier := V.X; intoProduct := graph V f; closedImmersion := inferInstance; leftFiber_finite := …` (left fibre `= {x}`).
* `GSTClassicalHodgeProjectivePointTransport.lean:54-56` — `pointResidueWeight (f : X ⟶ Y) (x : X) : ℚ :=
  (Scheme.Hom.residueDegree f x : ℚ)`; `:60-87` — `pointPushforwardPresentation` with `_eq_single` / `_eq_zero`.
* `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:95-100` — `presentationOperator K p :=
  Finsupp.linearCombination ℚ (K.transition p)`; `:113-120` — `nativeOperator K p :=
  (compactCyclePresentationLinearEquiv V.X p).toLinearMap.comp ((K.presentationOperator p).comp
  (compactCyclePresentationLinearEquiv V.X p).symm.toLinearMap)`; `:124-129` `nativeOperator_point :
  K.nativeOperator p (codimensionPointCycle V.X p x) = K.nativePointImage p x`;
  `:160-198` — `graphCorrespondence_targetAtom_eq_pointPushforward`, `graphCorrespondence_transition_eq_pointPushforward`,
  `graphCorrespondence_nativePointImage_eq : (graphCorrespondence f).nativePointImage p x = nativePointPushforward f.hom p x`;
  `:231-237` — `RealizesAmbientOnPoints K T := ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) =
  T (H.cycleClass p (codimensionPointCycle V.X p x))`.
* `GSTNativeGraphPrecomposeGeometry.lean:123` — `theorem automorphism_degree_one (x : X) : f.residueDegree x = 1` (for an
  automorphism with inverse); Mathlib's `Scheme.Hom.residueDegree f x = finrank_{κ(f x)} κ(x)` (Mathlib not in the sandbox;
  the shape is confirmed by the repo proof `:129-132` `dsimp only [Scheme.Hom.residueDegree]; finrank_eq_one_iff_of_nonzero' (1 : X.residueField x)`).
* `GSTNativeCodimensionCyclePresentation.lean:33-41` — `CodimensionPoint X p := {x : X // Order.coheight x = p}`;
  `codimensionPointCycle V.X p x := ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℚ), _⟩` (the unit cycle at ONE point).
* `GSTSUniversalRead.lean:28-31` (Astra, `git show cad235bd`): `structure Bank (z : Fin n → Z) : Prop where
  physical : ∀ i, z i ∈ pulseSet V p ∧ ReducedPair V p (z i); determines : ∀ P : Submodule ℚ E, (∀ i, H.cycleClass p (z i) ∈ P) →
  LinearMap.range (H.cycleClass p) ≤ P`. `GSTSNativeFlux.lean:113-116` — `ReducedPair z := z = 0 ∨ ∃ x, z = codimensionPointCycle V.X p x ∨
  ∃ y, x ≠ y ∧ z = codimensionPointCycle V.X p x + codimensionPointCycle V.X p y`. `GSTNativeActualPulseRange.lean:28-30`:
  `genuine_atom_mem : codimensionPointCycle V.X p x ∈ pulseSet V p`.
* `GSTClassicalHodgeDiagonalIdentityCorrespondence.lean:45-67` — `diagonal_realizes_identity_on_points :
  (graphCorrespondence (ComplexSchemeEndomorphism.id V)).RealizesAmbientOnPoints (LinearMap.id)` and
  `diagonalRealized : RealizedFiniteClosedCorrespondence V H p`.

## Result (paper; every number written out)

**Bank.** `z 0 := codimensionPointCycle V.X 1 ⟨η_H, _⟩` (generic point of `P¹×{s}`, ONE point, coheight 1),
`z 1 := codimensionPointCycle V.X 1 ⟨η_V, _⟩` (generic point of `{t}×P¹`). A single generic point IS allowed:
`ReducedPair` admits `z = codimensionPointCycle … x` (second disjunct) and `genuine_atom_mem` puts it in `pulseSet`.
`cl z 0 = h`, `cl z 1 = v`, `E = ℚh ⊕ ℚv`, so `Bank` needs `n = 2`.

**Graph receipt (owner).** For `f : ComplexSchemeEndomorphism V`, left fibre over `x` is `{x}` (`:237-244`, `Operator:143-156`),
right projection is `f.hom` (`:254-258`), and `graphCorrespondence_nativePointImage_eq` gives
`nativePointImage p x = nativePointPushforward f.hom p x = realize (pointPushforwardPresentation f.hom p x)`, where
`pointPushforwardPresentation f p x = Finsupp.single ⟨f x, hcod⟩ (residueDegree f x : ℚ)` if `coheight (f x) = p`, else `0`.
So `cl (nativeOperator p (z i)) = m_i • cl (codimensionPointCycle … ⟨f x_i, _⟩)` with `m_i = [κ(x_i) : κ(f x_i)]` (RIGHT residue
weight only; no left multiplicity is inserted: the left fibre is a singleton with weight 1), and `m_i = 0` (term absent) when
`f x_i` is a closed point (coheight 2 ≠ 1).

| graph | `x_0 = η_H` ↦ | `m_0` | `x_1 = η_V` ↦ | `m_1` | `M_f` on `(h,v)` (columns = images of `h`, `v`) |
|---|---|---|---|---|---|
| (a) `f = id` | `η_H`, coheight 1 | `1` (iso of fields; `automorphism_degree_one`) | `η_V` | `1` | `[[1,0],[0,1]]` |
| (b) `f(a,b) = (a,c)`, `c ∈ P¹` closed | `η_H` (curve `P¹×{c}`, class `h`) | `1` (`ℂ(s) ≅ ℂ(s)`) | closed point `(t,c)` | `0` (`_eq_zero`) | `[[1,0],[0,0]]` |
| (c) `f(a,b) = (b,a)` | `η_V` (class `v`) | `1` (automorphism) | `η_H` (class `h`) | `1` | `[[0,1],[1,0]]` |
| (d) `f(a,b) = (b,c)` | closed point `(s,c)` | `0` | `η_H` (`P¹×{c}`, class `h`) | `1` | `[[0,1],[0,0]]` |

Here `M_f` is defined by `cl(nativeOperator 1 z_j) = Σ_k (M_f)_{k j} • (h, v)_k`; e.g. `M_(b) z 0 = h`, `M_(b) z 1 = 0`.

**Scalar (trace form).** With `q 0 = a 0 • h* + b 0 • v*`, `q 1 = a 1 • h* + b 1 • v*`, let `Q = [[a0,b0],[a1,b1]]` (`q i = Σ_k Q_{i k} (·,k)`).
`scalarTest z q (graph f) = Σ_i q_i (cl (nativeOperator 1 (z i))) = Σ_i Σ_k Q_{i k} (M_f)_{k i} = Σ_{i,k} Q_{i k} (M_f)_{k i} = tr(Q M_f) = tr(M_f Q)`.
Explicitly: `= a 0 (M_f)_{0 0} + b 0 (M_f)_{1 0} + a 1 (M_f)_{0 1} + b 1 (M_f)_{1 1}`. Hence
`(a) a 0 + b 1`, `(b) a 0`, `(c) b 0 + a 1`, `(d) a 1`. Nonzero iff: (a) `a 0 + b 1 ≠ 0`; (b) `a 0 ≠ 0`; (c) `b 0 + a 1 ≠ 0`; (d) `a 1 ≠ 0`.

**Dichotomy — correction.** "id or swap is nonzero for every `(a,b) ≠ 0`" is FALSE: both vanish iff `a 1 = - b 0` and
`b 1 = - a 0`, a 2-plane of `Q` containing nonzero tuples, e.g. `q 0 = v*, q 1 = - h*` (`a 0 = 0, b 0 = 1, a 1 = -1, b 1 = 0`):
scalars `0 + 0 = 0` and `1 + (-1) = 0`. TRUE statements (PROVED-PAPER):
* (D1) The four rank-one projections `(a,c)`, `(b,c)`, `(c,a)`, `(c,b)` read off `a 0, a 1, b 0, b 1` (`M_(c,a) = [[0,0],[1,0]]`,
  `M_(c,b) = [[0,0],[0,1]]`). So a tuple is missed by EVERY rank-one graph iff `a 0 = b 0 = a 1 = b 1 = 0`, i.e. `q = 0`, i.e. `B = 0`.
* (D2) `{id, swap, (a,c), (b,c)}` suffices: all four scalars vanish iff `q = 0`.
* (D3) Two graph families suffice: `(a,b) ↦ (a, g(b))` and `(a,b) ↦ (g(b), a)` with `deg g = d` give `M = diag(1,d)`, `[[0,1],[d,0]]`,
  scalars `a 0 + d b 1`, `d b 0 + a 1`; vanishing for `d = 1` and `d = 2` forces `b 1 = a 0 = b 0 = a 1 = 0`.
* (D4) For fixed `y ≠ 0`, the tuples missed by BOTH id and swap with `cl B ∉ ℚy` are `{s (h*, -v*) + r (v*, -h*) : 2αβ s + (α²+β²) r ≠ 0}`,
  nonempty (take `s = 0, r = 1`); `q 0 = v*, q 1 = -h*` gives `cl B = β h - α v ∉ ℚy` for every `y`.

**(3) The hypothesis.** `y = α h + β v ≠ 0`, `q i y = α a i + β b i`, `cl B = (α a 0 + β b 0) h + (α a 1 + β b 1) v`.
`cl B ∈ ℚ y  ⟺  β (α a 0 + β b 0) - α (α a 1 + β b 1) = αβ (a 0 - b 1) + β² b 0 - α² a 1 = 0`.
So "cl B outside ℚy" ⟺ `αβ (a 0 - b 1) + β² b 0 - α² a 1 ≠ 0`; it implies `q ≠ 0` (so D1/D2 apply) but does NOT imply
`a 0 + b 1 ≠ 0` nor `b 0 + a 1 ≠ 0` (D4). Special cases: `y = h` ⟺ `a 1 ≠ 0`; `y = v` ⟺ `b 0 ≠ 0`.
That all of `H²(P¹×P¹)` is Hodge is a fact of the variety (`H^{2,0} = H^{0,2} = 0` by Künneth, `h^{1,1} = 2`), but in the owner's
language `y` is "Hodge" only relative to a chosen `H : HodgeBigradedBettiData V` (`y ∈ rationalHodgeSubspace (H.hodgeBigrading 1)`);
neither that `H` nor the equality `rationalHodgeSubspace … = ⊤` exists in Lean for this `X`.

**(4) Pay the geometry — what exists / is missing in Lean.**
* EXISTS: `quadricWorld 1 : SmoothProjectiveComplexScheme` (`GSTQuadricWorld.lean:121-124`), the split quadric surface in `P³`,
  i.e. `P¹×P¹` under the Segre identification; `ComplexSchemeEndomorphism.id V` (`…Functoriality.lean:47`);
  `quadricRulingInvolution m : ComplexSchemeEndomorphism (quadricWorld m)` with `quadricRulingInvolution_sq`
  (`GSTQuadricRulingInvolution.lean:427-436`, an involution exchanging the rulings, so it plays the role of (c));
  `quadricHodgeDataC m [NeZero m]` (`GSTQuadricRulingWordRouteC.lean:395`); `diagonalRealized` (letter (a), any `V H p`).
* MISSING: (i) `P¹×P¹` as a literal product `projectiveSpace 1 ×ˢ projectiveSpace 1` with `SmoothProjectiveComplexScheme`
  (only the Proj-of-quadric form exists, and no theorem `quadricWorld 1 ≅ P¹×P¹`); (ii) the endomorphisms `(a,c)`, `(b,c)`, `(c,a)`, `(c,b)`
  and the degree-`d` shears as `ComplexSchemeEndomorphism`; (iii) the point receipts `coheight η_H = 1`, `residueDegree` of each graph at
  `η_H`, `η_V` (only `automorphism_degree_one` is proved, for automorphisms); (iv) `cl z 0 = h`, `cl z 1 = v` and `h ≠ 0`, `v ≠ 0`, `h ≠ v`
  under `quadricHodgeDataC 1`; (v) a `RealizesAmbientOnPoints` operator for the swap graph; (vi) the identification of
  `quadricRulingInvolution 1` with `(a,b) ↦ (b,a)`.

## Lean file
None (assignment is paper; no Lean was written — no toolchain in the sandbox).

## What remains (exact statements)
1. `∀ q : Fin 2 → (E →ₗ[ℚ] ℚ), q ≠ 0 → ∃ R : RealizedFiniteClosedCorrespondence V H 1, scalarTest z q R ≠ 0` — PROVED-PAPER via
   (D1)/(D2) with `R` the graph of a projection; in Lean only the case `a 0 + b 1 ≠ 0` is closed today, by `R := diagonalRealized`.
2. `∀ (α β a 0 b 0 a 1 b 1 : ℚ), αβ (a 0 - b 1) + β² b 0 - α² a 1 ≠ 0 → ∃ i < 4, scalar of {id, swap, (a,c), (b,c)} at i ≠ 0` — paper (D2);
   Lean needs items (ii)–(v) above.
3. The BOSS-side claim "id or swap always hits" must be replaced by (D2) or (D3); witness of failure: `q 0 = v*, q 1 = -h*`, any `y ≠ 0`.
