# W2 — Products: graph letters on `C₁×C₂`, a union-of-graphs carrier, `(a²,b²)`, and `(P¹)⁴`

## Assignment
Assignment 2 (session 039): on a product, generalize the graph choice / a finite-left carrier with EXACT right
residue weights. (1) `C₁×C₂`, `p = 1`; (2) `P¹×P¹`: union-of-graphs carrier and `(a,b) ↦ (a²,b²)`; (3) `(P¹)⁴`, `p = 2`;
(4) Lean inventory. Report only (no Lean written; no toolchain in the sandbox).

## Answer in one sentence (PROVED-PAPER; arithmetic CHECKED with `python3 -I`; LEAN-UNCHECKED)
On every product the graph letters are matrix units / scalar matrices on the bank with scalar
`Σ i, q i (f_* (cl z i))`; the naive union carrier `Γ_id ∪ Γ_σ` on `P¹×P¹` is finite-left but is NOT a letter (it has
no cohomological operator: over the diagonal its fibre is ONE point of weight 1, so `Φ(Δ) = Δ` while
`Φ(H)+Φ(V)` has class `2(h+v)`); the word `graph id + graph σ` is the correct letter (matrix `[[1,1],[1,1]]`); the
graph of `(a,b) ↦ (a²,b²)` IS an owner endomorphism and its operator on `(h,v)` is exactly `2·Id` (not `4·Id`),
because the owner's grade-1 residue weights are `1` on a general curve and `2` only on `f`-stable curves.

## Exact statements relied on (file:line, quoted)
* `GSTClassicalHodgeFiniteClosedCorrespondence.lean:73-78`: `structure FiniteClosedCorrespondence (V) where carrier : Scheme`,
  `intoProduct : carrier ⟶ selfProduct V`, `closedImmersion : IsClosedImmersion intoProduct`,
  `leftFiber_finite : ∀ x : V.X, ({z : carrier | (intoProduct ≫ fst V) z = x} : Set carrier).Finite`.
* `:91-93` `leftFiber K x : Set K.carrier := {z | K.left z = x}`; `:120-130` `targetAtomPresentation`: `by_cases hz : Order.coheight (K.right z) = p`
  · `Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight K.right z)` · `0`; `:141-148` `nativePointImage` := realize of the fibre sum.
* `GSTClassicalHodgeProjectivePointTransport.lean:54-55` `pointResidueWeight f x := (Scheme.Hom.residueDegree f x : ℚ)`.
* `GSTClassicalHodgeFiniteClosedCorrespondence.lean:231-244` `graphCorrespondence (f : ComplexSchemeEndomorphism V)`:
  `carrier := V.X`, `intoProduct := graph V f`; `:247-258` `left = 𝟙`, `right = f.hom`.
* `GSTClassicalHodgeAnalytificationFunctoriality.lean:36-39` `structure ComplexSchemeEndomorphism V where hom : V.X ⟶ V.X`,
  `over_base : hom ≫ V.structureMap = V.structureMap`.
* `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:113-122` `nativeOperator K p` (linear, `nativeOperator_point` = point image);
  `:231-235` `RealizesAmbientOnPoints K T : ∀ x, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (at x))`.
* `GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:67-76` `RealizedFiniteClosedCorrespondence` (fields `geometry`, `cohomologyOperator`, `realizes_on_points`).
* Session 038 `W5-finite-left-fibres.md` §0 (L1–L3): graph fibre is the singleton `{x}`; weight `m_x = [κ(x) : κ(f x)]`; contracted ⇒ atom `0`.
* Mathlib (from memory, NOT checkable here — no toolchain): `Scheme.residueField x = Frac (R/p)` for `x = p`; `residueDegree` = field degree, `0` if infinite.

## Result

### Notation
`scalarTest z q R := ∑ i, q i (H.cycleClass p (R.geometry.nativeOperator p (z i)))`. For a graph `K_f = graphCorrespondence f`:
`Φ_f(at x) = m_x • at (f x)` if `coheight (f x) = p`, else `0` (W5 L3), and `cl Φ_f(at x) = cl (f_* [W_x])` (proper pushforward, linear on classes).
Conventions: `h = [H]`, `H = C₁×{c₂}` (resp. `P¹×{0}`), `v = [V]`, `V = {c₁}×C₂` (resp. `{0}×P¹`); `h·v = 1`, `h·h = v·v = 0`; `⟨αh+βv⟩ := α, β` coordinates.
Write `q_{i,h} := q i (cl h)`, `q_{i,v} := q i (cl v)`, bank `z 0 = h`, `z 1 = v`.

### (1) `X = C₁×C₂`, `p = 1` (PROVED-PAPER)
* Bank. `{h, v, D}` with `cl D = h+v`: independent as CYCLES (three distinct prime divisors), but `cl D = cl h + cl v`, so the class
  range `A = ℚh ⊕ ℚv` has `dim A = 2` and the pulse bank is `{h, v}`; `D` carries no new class. (`g₁ g₂ ≠ 0` is not needed for this.)
* Endomorphisms: `f₂(a,b) = (a,c₂)`, `f₁(a,b) = (c₁,b)` (both with `over_base` trivial: morphisms of ℂ-schemes); swap `σ` needs `C₁ ≅ C₂`.
  Projections are NOT endomorphisms (wrong target). Factor endomorphisms `u ∈ End(C₁)` give `(u(a), c₂)`, etc.
* Weights. For an irreducible curve `W`, `f₂(W) ⊂ H`; if `W` dominates `C₁` then `f₂|_W : W → C₁ = H` is the projection, so
  `m_W = deg(W → C₁) = [W]·v = β`; if `W = {t}×C₂` (class `v`) then `f₂(W) = {(t,c₂)}` is closed (coheight 2) ⇒ atom `0 = β`. So `Φ_{f₂}(at x) = β_x • at η_H` EXACTLY as cycles, and `T_{f₂}(cl x) = ⟨cl x ∪ v, [X]⟩ • h`. Symmetrically `T_{f₁}(cl x) = ⟨cl x ∪ h⟩ • v`.
* Matrices on `(h, v)` (columns = images): `f₂ : [[1,0],[0,0]]`, `f₁ : [[0,0],[0,1]]`, `id : [[1,0],[0,1]]`, `σ : [[0,1],[1,0]]`;
  with `C₁ ≅ C₂` also `g(a,b) = (σ⁻¹b, c₂)`: `T(cl x) = ⟨cl x ∪ h⟩ • h`, matrix `[[0,1],[0,0]]` (`T(v) = h`), and `g'(a,b) = (c₁, σ a)`: `T(cl x) = ⟨cl x ∪ v⟩ • v`, matrix `[[0,0],[1,0]]` (`T(h) = v`). These are the four matrix units `E_hh, E_hv, E_vh, E_vv`.
* Scalar of a letter with matrix `M`: `Σ i, q i (T (cl z i)) = M₁₁ q_{0,h} + M₂₁ q_{0,v} + M₁₂ q_{1,h} + M₂₂ q_{1,v}`.
  Concretely: `f₂` gives `q_{0,h}`; `f₁` gives `q_{1,v}`; `id` gives `q_{0,h} + q_{1,v}`; `σ` gives `q_{0,v} + q_{1,h}`.
* Trichotomy (bank `(h,v)`, `q` arbitrary):
  (I) `q_{0,h} ≠ 0` or `q_{1,v} ≠ 0` — detected by a projection graph (`f₂` resp. `f₁`), scalar as above.
  (II) `q_{0,h} = q_{1,v} = 0` and (`q_{0,v} ≠ 0` or `q_{1,h} ≠ 0`): if `C₁ ≅ C₂`, detected by `σ` unless `q_{0,v} + q_{1,h} = 0`, in which
       case by the mixed unit `(a,b) ↦ (σ⁻¹ b, c₂)` (scalar `q_{1,h}`) or `(c₁, σ a)` (scalar `q_{0,v}`). So with `C₁ ≅ C₂` every `q` that is
       nonzero on `ℚh ⊕ ℚv` is detected (all four units are graph letters). If `C₁ ≇ C₂`: no projection/swap graph detects; needs ANOTHER letter
       (any letter whose operator kills `h` and `v` gives scalar `0` on this `q`).
  (III) `q` vanishes on `ℚh ⊕ ℚv` (`q_{0,h} = q_{0,v} = q_{1,h} = q_{1,v} = 0`): scalar `0` for EVERY graph letter — no graph can detect.

### (2a) `X = P¹×P¹`, union carrier `C := Γ_id ∪ Γ_σ`, `σ(a,b) = (b,a)` — OBSTRUCTED (witness) as a single letter
* Carrier: closed subscheme `V(I_id ∩ I_σ) ⊂ X×X` (the disjoint union `Γ_id ⊔ Γ_σ` is NOT a closed immersion: `I_id + I_σ ≠ (1)` since the components meet along `L = {(t,t,t,t)} ≅ P¹`). Left fibres: `x = (a,b)`, `a ≠ b`: two points; `x = (t,t)`: one point. Finite-left ✓.
* Point image. Over `η_W`, `W ≠ Δ`: fibre `{(η_W,η_W), (η_W, ση_W)}`, right weights `[ℂ(W):ℂ(W)] = 1`, so `nativePointImage = [W] + [σW]`.
  Over `η_Δ`: the fibre is the SINGLE point `z₀ = (η_Δ,η_Δ)` (generic point of `L`), `κ(z₀) = Frac(ℂ[a,s,u,v]/(s,u,v)) = ℂ(a) = κ(η_Δ)`, extension trivial, weight `1`: `nativePointImage p η_Δ = [Δ]`, NOT `2[Δ]`. The brief's "`[x] + [σx]`" fails exactly on the fixed locus of `σ`.
* Witness: `cl(at η_H) + cl(at η_V) = h + v = cl(at η_Δ)`, but `cl Φ(at η_H) + cl Φ(at η_V) = 2(h+v) ≠ h+v = cl Φ(at η_Δ)`. So NO linear `T` satisfies `RealizesAmbientOnPoints` for `C`: `C` is a `FiniteClosedCorrespondence` (INSTANCE) but not a `RealizedFiniteClosedCorrespondence`. Detects no `q`.
* Correct letter: the WORD `R_id + R_σ` (`WeightedRealizedCorrespondence`, two owner graph letters): `T(h) = h+v`, `T(v) = h+v`, matrix `[[1,1],[1,1]]`, trace `2`, `T(D) = 2(h+v)`; scalar `(q_{0,h}+q_{0,v}+q_{1,h}+q_{1,v})`. Detected iff `q 0 (h+v) + q 1 (h+v) ≠ 0`. Difference `R_id − R_σ`: `[[1,−1],[−1,1]]`, scalar `q 0 (h−v) + q 1 (h−v)`.

### (2b) `X = P¹×P¹`, `f(a,b) = (a²,b²)` (`[x:y] ↦ [x²:y²]` on each factor) — PROVED-PAPER
* `f` is a morphism of ℂ-schemes, finite flat of degree `4` (`f^* O(1,1) = O(2,2)`); `Γ(X,O_X) = ℂ` makes `over_base` automatic, so `f` IS a `ComplexSchemeEndomorphism V` whenever `V.X` is the ℂ-scheme `P¹×P¹` (the ℂ-scheme instance is the missing Lean input, not the algebra). Not a "self-map only".
* Grade `p = 1` weights. No curve is contracted (`f({t}×P¹) = {t²}×P¹`). For `W` irreducible: `m_W = [ℂ(W) : ℂ(f(W))]`.
  - `W = H`, `V`, `Δ`, `{b = a²}` (curves with `f(W) = W`, stable under `(a,b) ↦ (−a,−b)` on the relevant coordinate): `m_W = 2`.
  - General `W`, e.g. `{b = a + a²}`: `f(W) = {(u², φ(u)²)}`, and `u = (b' − a' − a'²)/(2a') ∈ ℂ(f(W))`, so `ℂ(f(W)) = ℂ(u)`, `m_W = 1` and `f(W)` has class `2h + 4v` (= twice the class `h+2v` of `W`).
  The weight `4` (`[ℂ(a,b):ℂ(a²,b²)]` at the generic point) NEVER enters at `p = 1` (coheight `0 ≠ 1`). The numbers `4, 2, 1` are the
  point counts of the fibres of `f` over closed points `(a₀,b₀)`, `a₀b₀ ≠ 0` / `a₀b₀ = 0` / `(0,0)` — relevant only to the TRANSPOSE carrier at `p = 2`, where each of those points has right weight `1`.
* Exact operator. Pullback of Cartier divisors: `f^* h = [div(b²)] = 2h`, `f^* v = 2v`; `f_* f^* = (deg f)·id = 4·id`; hence `T_f(h) = 2h`, `T_f(v) = 2v`, `T_f(D) = 2(h+v)`: matrix `2·Id = [[2,0],[0,2]]`, trace `4`. (Linearity holds through rational equivalence only: on cycles `f_*[W] = m_W[W']` with `W' ≠ W` for general `W`.)
* Scalar: `2 q_{0,h} + 2 q_{1,v}`. Detected iff `q_{0,h} ≠ 0` or `q_{1,v} ≠ 0` — the same dichotomy as `id` (case (I) of §1); `f` detects nothing new on this bank.

### (3) `X = (P¹)⁴`, `p = 2`, bank `(z 0, z 1, z 2) = (h₁h₄, h₁h₂, h₁h₃)`, read `q = ⟨·, h²⟩`, `h = h₁+h₂+h₃+h₄` (CHECKED)
* Independence: `h₁h₄, h₁h₂, h₁h₃` are three distinct prime surfaces with distinct monomial classes ⇒ independent in cycles and in classes
  (but `dim A = 6`: the full pulse bank is all six `h_i h_j`; this is a sub-bank).
* Six graphs `K_U = graphCorrespondence φ_U` (`U ⊂ {1,2,3,4}`, `|U| = 2`; `φ_U` keeps coordinates `U`, places them in positions `3,4`, fixes the others): `T_U(at η_{S_ij}) = δ_{{i,j},U} • at x_c`, `cl c = h₃h₄`, weight `1` (`φ_U|_{S_U}` is an isomorphism onto `S₃₄`; other `S_{ij}` map to a curve/point ⇒ `0`). So `T_U(cl x) = ⟨cl x, h_U⟩ • h₃h₄`, a matrix unit.
* Pairing: `⟨h_i h_j, h_k h_l⟩ = 1` if `{i,j} ∩ {k,l} = ∅`, else `0`; `h² = 2 Σ_{i<j} h_i h_j`; `q(h₃h₄) = ⟨h₃h₄, h²⟩ = 4`; `q(h₁h₄) = q(h₁h₂) = q(h₁h₃) = 4`.
* Scalar of each single graph with this `q`: `Σ i, q (T_U (cl z i)) = δ_{U ∈ {14,12,13}} · 4`. So `K_{14}, K_{12}, K_{13}` give `4`; `K_{23}, K_{24}, K_{34}` give `0`.
  General `q`: scalar of `K_U` = `q k (h₃h₄)` if `U = {1,4},{1,2},{1,3}` (with `z k = h_U`), else `0`. The six graphs detect exactly the `q` with some `q i (h₃h₄) ≠ 0`, `i ≤ 2`.
* Word `W = 2 Σ_U K_U` (session 038 W8): `T_W(cl x) = ⟨cl x, h²⟩ h₃h₄`; scalar `4 · (q 0 (h₃h₄) + q 1 (h₃h₄) + q 2 (h₃h₄))`; with `q = ⟨·,h²⟩` and `q i (h₃h₄) := q(h₃h₄) = 4`: `48`.

### (4) Lean inventory
* Exists: `FiniteClosedCorrespondence` (FCC:73), `graphCorrespondence` (FCC:231), `ComplexSchemeEndomorphism` (id, comp; AnalytificationFunctoriality:36-56), `RealizedFiniteClosedCorrespondence` (Algebra:67), `RealizesAmbientOnPoints` (Operator:231), `nativeOperator`/`nativePointImage`/`targetAtomPresentation`, `WeightedRealizedCorrespondence`/`RealizedCorrespondenceWord` (Algebra:200-208), `graphRealized G f` (Algebra:168-183), `selfProduct/fst/snd` (ProjectiveSelfCorrespondences:44-52).
* Missing to instantiate the letters: (a) a `V : SmoothProjectiveComplexScheme` with `V.X ≅ P¹×P¹`, `(P¹)⁴`, `C₁×C₂` over ℂ (INSTANCE, not found); (b) the endomorphisms `f₁, f₂, σ, φ_U, (a²,b²)` as `ComplexSchemeEndomorphism V` (need `over_base`); (c) a `HodgeBigragedBettiData V H` on these `V` and the Hodge classes `cl h, cl v, cl h_i h_j`; (d) for graphs, the operator `T` (pushforward on `E`) and the proof `graphRealized` applies (`RealizesAmbientOnPoints` via `graphCorrespondence_nativePointImage_eq` + `nativePointPushforward` class formula) — not located for non-`P¹` products; (e) the union carrier: nothing to instantiate — obstructed (§2a).

## Lean file (if any)
None (assignment: report only).

## What remains (exact statement, every quantifier)
1. (PROVED-PAPER, LEAN-UNCHECKED) For every `f : ComplexSchemeEndomorphism V` with `V.X` smooth projective of dim `2`, `p = 1`, every `x` with `coheight x = 1` and `coheight (f x) = 1`: `(graphCorrespondence f).nativePointImage 1 x = [κ(x) : κ(f x)] • at (f x)`, and the linear map `T_f` on `E` with `T_f (cl at x) = cl (f_* [W_x])` exists (`f_*` = pushforward on `H²`) — the instance of `f_*` as a Lean `LinearMap` on `RationalSingularCohomology` is NOT in the repo.
2. (OBSTRUCTED, witness §2a) There is no `T` with `(C, T).RealizesAmbientOnPoints` for the union carrier `C = V(I_id ∩ I_σ)` on `P¹×P¹`; Mathlib's `residueField` at the non-generic point `z₀` must be checked (`Frac (R/q)`, weight `1`).
3. (REDUCED to the instance (a)+(c)) Each letter in §1, §2b, §3 is a `RealizedFiniteClosedCorrespondence V H p` as soon as (a), (b), (c), (d) of §4 are supplied; the scalars are then the ones written above.
