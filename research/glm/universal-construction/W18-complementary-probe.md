# W18 (C.18) — An actual complementary probe for the primitive pivot (GLM worker 18, 2027-01-01)

Pins: HEAD `58c25b32`; Astra pin `d1aaaedf` is byte-identical to HEAD for `GSTSWordFusion.lean` (WF),
`GSTSOriginalWord.lean` (OW), `GSTClassicalHodgeFiniteClosedCorrespondence.lean` (FCC), `…Operator.lean` (FCCO),
`GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean` (RCCA) (`git diff --stat` empty). DOT `c928fd72`
0953 §1. `research/proof-assembly/universal-strict-converse.md` (USC, 223 lines, markdown, NOT Lean).
Checks (not proofs): `python3 -I /tmp/w18_check/check_w18.py` (1-6), `check_w18b.py` (7). Read and not repeated: W02 (B3), W04 (§4-§7),
W10, W13, session-037 W17 (pivot), session-037 W19 (lower-grade descent). Labels: OWNER / GLM-PROVED /
GLM-PROPOSED (unchecked Lean) / GLM-INFERENCE (paper) / REPO-PAPER (USC, unformalized) / OPEN.
Notation: `X = V.X`, `n = dim_ℂ X`, `m := n − p`, `E := RationalSingularCohomology H.analytification (2*p)`,
`U := rationalHodgeSubspace (H.hodgeBigrading p)`, `A_q := range (H.cycleClass q) ∩ U_q` (native Hodge classes
of grade q), `cl := H.cycleClass p`, `[W] := cl (codimensionPointCycle V.X p x)` for `W = {x}̄`, `ω = c₁(O(1)|_X)`.

## 0. Verdict

1. **Escape (exact).** The trap of WF:484-488 is escaped by a licensed rank-one letter `g ⊗ y` with
   `g (cl b) ≠ 0` and `q y ≠ 0`. In the native branch (`α.val ∈ range cl`, WF:647) take `y = cl c`, `cl c = α.val`:
   `q (cl c) = q α.val ≠ 0` is literally WF:650. The whole escape is the existence of a LICENSED `g` with
   `g (cl b) ≠ 0` (§4). GLM-INFERENCE from OWNER lines.
2. **License = point agreement (OWNER).** By `point_adjust` (WF:572-595) and `point_gap` (WF:599-619):
   `D` is the cohomology operator of a word iff some word agrees with `D` on every point class `[W]`. Since
   `range cl = span ℚ {[W]}` (GSTClassicalHodgeAtomicSpan.lean:129-134), a letter `(K, T)` constrains `T` only
   on `range cl`; the values of `T` off `range cl` are free (RCCA:67-76). So "licensed" is a statement about
   the restriction of `T_θ` to the native classes only.
3. **Finite-left criterion (GLM-INFERENCE, §2).** `leftFiber_finite` (FCC:77-78) holds iff every irreducible
   closed `Z ⊂ K` has `dim Z = dim pr₁ Z` (iff `pr₁|_K` is quasi-finite; for `K ⊂ X × X` closed over projective
   `X` this is `IsFinite`). For such `K` the point action is the SCORE `Φ_K([W]) = Σ_Z e_Z [pr₂ Z]` over the
   components `Z` of `K ×_X W` (Lemma B). Candidates: `D × C` has INFINITE left fibers for `p < n`; the image
   of `C ×_X D` is left-finite but reads `0` on every codim-p atom; any carrier inside `pr₁⁻¹(D)` reads `0` for
   `W ⊄ D`; the auxiliary incidence `K = L ×_{P^m} Z` (USC §2) is left-finite and reads `s_W(L)·[Z]`. No
   candidate built from `D` and `C` alone has score `W·D`.
4. **The probe is algebraic at no cost for `n ≥ 2p` (GLM-INFERENCE, §3).** `θ := u ∪ ω^{n−2p}` is the class of
   the algebraic cycle `b · H^{n−2p}` of codimension `n − p` whenever `u = cl b` (true in the trap, WF:530), of
   type `(n−p, n−p)`, degree `2(n−p)`. `∫ u ∪ θ = ∫ u² ω^{n−2p}`, which is nonzero with sign `(−1)^p` when `u` is
   primitive (`u ∪ ω = 0`); for non-primitive `u` it can vanish (isotropic example, §6). No ChartHodgeStatement at
   grade `n − p` is needed for primitive native `u`.
5. **Relation to `ChartHodgeStatement V H (n−p)` (§3.3).** For native `u ≠ 0`: a probe exists iff
   `u ∉ (A_{n−p})^⊥` (Poincaré orthogonality). `ChartHodgeStatement V H (n−p)` implies a probe for every native
   `u`; failure of the probe for some native `u` implies `¬ ChartHodgeStatement V H (n−p)`. For `n ≥ 2p` and
   primitive `u` neither is needed. For `n < 2p` the complementary grade is LOWER and only the ChartHodge route
   is available (§3.4).
6. **Remaining Lean statement (§7):** a structure `ComplementaryProbe V H p` (probe class, license, sees) and
   `certificate_or_missing_of_probe`: probe data ⇒ certificate or a non-native Hodge class. Two open obligations:
   (O1) the finite-left compiler in owner types (REPO-PAPER USC §1-3, not Lean; the raw determinantal carrier
   does NOT suffice, §6), (O2) `sees` (HR sign rule; non-primitive case).
7. **Failed identity (§6).** "The rank-drop carrier itself computes `∫ [W] c_m(E)`". The owner's score is
   set-theoretic (multiplicity one per fiber point, FCC:31-34); the cycle count is length-weighted. They differ on
   the discriminant. USC §1-2 repairs this by collision recycling; that repair is the unformalized content.

## 1. Target statement (owner types)

Trap (OWNER, WF:484-488): `∃ α q b, q α.val ≠ 0 ∧ cl b ∈ U ∧ cl b ≠ 0 ∧ q (cl b) = 0 ∧ ∀ g y, licensed H p (g ⊗ y) →
q ((g ⊗ y) (cl b)) = 0` with `⊗ := LinearMap.smulRight`, `P := span ℚ (range (C.hodgeOrbit ·.val))` (WF:497),
`q` the separator at `(P, α.val)` (WF:545, `exists_linearFunctional_separating_submodule`,
GSTClassicalHodgeAtomicAnnihilator.lean:36-42), `u := cl b` with `u ∈ P` (`hb : cl b = u`, WF:530, from
`native : P ≤ range cl`, WF:526-529). Letter (OWNER, RCCA:67-76):
```lean
structure RealizedFiniteClosedCorrespondence (V) (H) (p) where
  geometry : FiniteClosedCorrespondence V
  cohomologyOperator : E →ₗ[ℚ] E
  realizes_on_points : geometry.RealizesAmbientOnPoints (H := H) cohomologyOperator
```
`RealizesAmbientOnPoints K T := ∀ x : CodimensionPoint V.X p, cl (K.nativePointImage p x) = T (cl (pt x))`
(FCCO:231-237). Word = ℚ-linear combination of letters (RCCA:204-208, `realizedWordPair` :256-262 uses only
`add`/`smul`; `comp` :243-250 exists but is not in the word algebra). `licensed H p A := (∃ W, (realizedWordPair
W).cohomologyOperator = A) ∧ ∀ y ∈ U, A y ∈ U` (OW:19-22).

Escape lemma (GLM-INFERENCE). With the trap data: if `α.val ∈ range cl`, `cl c = α.val`, `g (cl b) ≠ 0` and
`licensed H p (g ⊗ cl c)`, then `q ((g ⊗ cl c) (cl b)) = g (cl b) * q α.val ≠ 0`, contradicting WF:487-488.
Proof: `(g ⊗ y) x = g x • y`, `q` linear, `q (cl c) = q α.val` (WF:650 `vc`). The only non-formal ingredient is
the license of `g ⊗ cl c`.

## 2. (a) Conditions on θ and the finite-left license

### 2.1 Degree and type of θ
`g_θ (x) := ∫_X x ∪ θ` is nonzero on `E = H^{2p}` only if `deg θ = 2n − 2p = 2m` (codimension `m = n − p`). The
conditions on `θ`: (i) `∫_X u ∪ θ ≠ 0` (the probe sees the pivot); (ii) output `c` with `q (cl c) ≠ 0`;
(iii) `g_θ ⊗ cl c` is licensed. For (iii) through the compiler `θ` must be an ALGEBRAIC class (§2.4). Nothing in
(iii) forces `θ` to be of type `(m, m)`; the natural `θ` of §3 is.

### 2.2 Lemma A (finite-fiber criterion; GLM-INFERENCE)
Let `K` be a closed subscheme of `X ×_ℂ X`. TFAE: (a) `∀ x ∈ X, {z ∈ K | pr₁ z = x}` is finite;
(b) for every irreducible closed `Z ⊂ K`, `dim Z = dim pr₁ (Z)`; (c) `pr₁|_K` is quasi-finite. For `X`
projective (so `pr₁|_K` proper) (c) is equivalent to `IsFinite (pr₁|_K)` (proper + quasi-finite ⇒ finite).
Proof. (b)⇒(a): the fiber over `x` is the point set of `K ×_X Spec κ(x)`; if infinite it has a component `Z'` with
`dim Z' ≥ 1` over `κ(x)`, and the closure `Z` of its generic point in `K` has `pr₁ (Z) = {x}̄` with
`dim Z > dim pr₁ Z` (fiber-dimension inequality). (a)⇒(b): a `Z` with `dim Z > dim pr₁ Z` has a positive-
dimensional generic fiber, hence infinitely many points over the generic point of `pr₁ Z`. (a)⇔(c) is the
definition of quasi-finite (finite point set in each fiber). Owner form: `SchemeFiniteClosedCorrespondence`
(GSTClassicalHodgeSchemeFiniteCorrespondenceFirewall.lean:39-44, `left_isFinite : IsFinite (intoProduct ≫ fst V)`)
forgets to `FiniteClosedCorrespondence` by `toFiniteClosedCorrespondence` (:51-67, `IsFinite.finite_preimage_singleton`).
Consequence: a `FiniteClosedCorrespondence` has `dim K ≤ n`, and each component dominating `X` has dimension `n`.

### 2.3 Lemma B (score formula; GLM-INFERENCE)
Let `K` satisfy Lemma A, `x` a codim-p point, `W = {x}̄`. Then
`K.leftFiberFinset x = {η_Z | Z ⊂ K irreducible closed, pr₁ (Z) = W}`,
and with `e_Z := [κ(η_Z) : κ(η_{pr₂ Z})]` (`pointResidueWeight`, GSTClassicalHodgeProjectivePointTransport.lean:54-56
= `Scheme.Hom.residueDegree`, Mathlib pin `ResidueField.lean:147-149`):
`Φ_K([W]) := cl (K.nativePointImage p x) = Σ_{Z : pr₁ Z = W, coht (pr₂ η_Z) = p} e_Z · [pr₂ Z]`.
Proof. For `z` in the fiber, `Z := {z}̄` has `pr₁ (Z) = W` (the image of `η_Z` is `η_W`, Lemma A), `dim Z = n − p`,
and `z = η_Z` (a second point `z' ≠ η_Z` of the fiber on `Z` would have `dim {z'}̄ < dim Z` yet `pr₁ {z'}̄ = W`).
Each `e_Z` is the generic degree of `Z → pr₂ Z` (finite by `e_Z < ∞`). Points with `coht (pr₂ z) ≠ p` contribute
`0` (FCC:126-130). Nilpotents of `K` are invisible (FCC:31-34 says so). So the owner's point action is the
set-theoretic score: each component of the generic fiber counts once, weighted by a FIELD degree, never by a length.

### 2.4 Candidates (dimension count and score)
| candidate | `dim` | left fiber over `η_W` (W codim p) | verdict |
|---|---|---|---|
| `D × C` (`D` codim `m`, `C` codim `p`) | `p + (n−p) = n` | `{η_W} × C` if `W ⊂ D`: all points of `C`, infinite for `p < n`; empty otherwise | NOT left-finite for `p < n` (only `p = n` works) |
| image of `C ×_X D` in `X × X` (either order) | `≥ 0`, expected `0` | empty: all its points lie over CLOSED points of `X` | left-finite, but `Φ = 0` on every codim-p atom (`p < n`) |
| any carrier `L ⊂ pr₁⁻¹(D) ⊂ X × P^m` (e.g. graph of `D → P^m`) | `≤ n` | empty if `W ⊄ D`; `D ×_X κ(W)` of dim `2p − n` if `W ⊂ D` | reads `0` for `W ⊄ D`; infinite fibers for `p > n/2`; useless |
| `K = L ×_{P^m} Z` (USC §2), `L ⊂ X × P^m` left-finite, `g : Z → P^m` finite surjective, `Z` integral codim `p` | `n` | `(c, j)`, `c ∈ L_x` dominating `P^m`, `j` a component of `κ(c) ⊗_{κ(P)} κ(Z)` | LEFT-FINITE, `Φ_K([W]) = s_W(L)·[Z]`, `s_W(L) = Σ_{c ↠ P} [κ(c):κ(P)]` |

Why `W · D` is not reachable from `D` alone: `W · D = deg (W ∩ D)` is a global intersection number on `W`; the
fiber over `η_W` sees only the generic fiber of `K → X`, and the generic fiber of `D → X` over `η_W` is empty
unless `W ⊂ D`. The score `s_W(K) = W · D` for ALL `W` needs a carrier whose fiber count varies with `W` in the
right way; USC §3 obtains it from the rank-drop locus of `r − m + 1` sections of `pr_X^* E ⊗ pr_P^* O(k)` on
`X × P^m` (`r ≥ m`, `E` globally generated), whose generic fiber over `η_W` has length-weighted count
`∫_X [W] c_m(E)` (Thom–Porteous + projection formula, USC:157-166). With `K = L ×_{P^m} Z` the output is
`[Z]` for every `W`; summing over `Z = C_i` with multiplicities `n_i` gives `(∫ [W] θ)·cl c` for
`θ = c_m(E)`, `c = Σ n_i [C_i]`. USC:174-181: the `c_m(E)` span the algebraic classes of codimension `m` over ℚ.
Verdict: NO natural candidate exists from `D, C_i`; EXISTENCE of a left-finite word is REPO-PAPER (§5).

### 2.5 The output side is paid (OWNER)
In the native branch: `obtain ⟨c, hc⟩ := native` (WF:649), `vc : q (cl c) ≠ 0` by `rw [hc]; exact see` (WF:650),
`inside : cl c ∈ U` (WF:652). So `y := cl c` satisfies `q y ≠ 0` and `y ∈ U` (needed for the second conjunct of
`licensed`). The whole escape reduces to: `∃ g, g (cl b) ≠ 0 ∧ licensed H p (g ⊗ cl c)`.

## 3. (b) Is θ algebraic, and what does nonvanishing cost?

### 3.1 Bookkeeping (correction of the item's arithmetic)
`u` has degree `2p`, type `(p,p)`. A Poincaré partner of `u` has degree `2n − 2p`, type `(n−p, n−p)`. The
polarized form `Q(x,y) = (−1)^p ∫_X x ∪ y ∪ ω^{n−2p}` (sign `(-1)^{k(k-1)/2}`, `k = 2p`) uses the class
`ω^{n−2p}` of COHOMOLOGICAL degree `2(n−2p)` (the item wrote `n − 2p`): `4p + 2(n−2p) = 2n` (CHECK 5). It exists
only for `n ≥ 2p` and pairs `(p,p)` with `(p,p)`. The bare pairing `∫ x ∪ y` on `(p,p) × (p,p)` is `0` by degree
unless `n = 2p`. So the "complementary class" is `θ := u ∪ ω^{n−2p}`: degree `2p + 2(n−2p) = 2(n−p)`, type
`(p + (n−2p), p + (n−2p)) = (n−p, n−p)`. For real rational `u`, `ū = u`.

### 3.2 Proposition C (algebraic at no cost; GLM-INFERENCE)
Let `n ≥ 2p`, `u = cl b`, `b : codimensionCycles V.X p`, and let `H` be the hyperplane divisor. Then
`θ := u ∪ ω^{n−2p} = cl (b · H^{n−2p})` is the class of an algebraic cycle of codimension `p + (n − 2p) = n − p`.
If in addition `u` is primitive (`u ∪ ω = 0`, equivalent to `L^{n−2p+1} u = 0` by hard Lefschetz for `n ≥ 2p`),
then `(−1)^p ∫_X u ∪ u ∪ ω^{n−2p} > 0`; in particular `∫_X u ∪ θ ≠ 0`, with sign `(−1)^p`.
Proof. Algebraicity: `ω = c₁(H)` is the class of the hyperplane cycle and the cycle class map is multiplicative on
cycle products (`b · H^{n−2p}` is a genuine codimension-`(n−p)` cycle; in the repo this is the G0-D-type law
`L^j A_{p−j} ⊆ A_p` cited by session-037 W19 (R3), `classical-unimplemented`). Sign: Hodge–Riemann bilinear
relation on primitive `(p,p)` classes: `i^{p−q} (−1)^{k(k−1)/2} ∫ α ∧ ᾱ ∧ ω^{n−k} > 0` with `(p,q) = (p,p)`,
`k = 2p`, `k(k−1)/2 = p(2p−1) ≡ p (mod 2)`. CHECK 1, 2, 6: sign `(−1)^p` on `(P¹)²` and `(P¹)^{2p}`, `p ≤ 3`.
Decision on the item's question: HR definiteness produces the Hodge class `θ = u ω^{n−2p}` with `∫ u θ ≠ 0`;
in the trap `u` is NATIVE (WF:530) and `ω` is algebraic, so this `θ` is algebraic automatically. HR alone
(applied to a non-native primitive Hodge `u`) would produce a NON-algebraic `θ`; that case does not arise for the
trap pivot. No `ChartHodgeStatement` at grade `n − p` is used.

### 3.3 Non-primitive `u`; the exact probe condition and `ChartHodgeStatement V H (n − p)`
For `n ≥ 2p` the Lefschetz decomposition `u = Σ_i ω^i u_i` (`u_i` primitive of grade `p − i`) is orthogonal for
`B(x,y) := ∫ x ∪ y ∪ ω^{n−2p}` (cross terms `i < j` vanish because `u_i ω^{n−2p+2i+1} = 0`), and
`B(u,u) = Σ_i B(u_i, u_i)` with `sign B(u_i,u_i) = (−1)^{p−i}`: a sum with alternating signs, which can be `0`
while `u ≠ 0` (§6 CM2: `u = 2F₁` on `E × E`). So for a non-primitive pivot the self-probe `θ = u ω^{n−2p}`
can fail, and the probe condition is the general one:
(P) `∃ θ ∈ A_{n−p}` (native classes of grade `n − p`) with `∫_X u ∪ θ ≠ 0`, equivalently `u ∉ (A_{n−p})^⊥`
for the Poincaré pairing between `U_p` and `U_{n−p}`.
Proposition D (GLM-INFERENCE). (i) The Poincaré pairing `U_p × U_{n−p} → ℚ` is perfect: Poincaré duality is an
isomorphism of rational Hodge structures `H^{2p} ≅ H^{2n−2p}{}^∨(−n)`, and `x ↦ ∫ x ∪ (·)` sends `H^{p,p}` onto the
dual of `H^{n−p,n−p}` (all other types integrate to `0`). (ii) `ChartHodgeStatement V H (n − p)` (GSTStratificationGate.lean:115-118:
`rationalHodgeSubspace (H.hodgeBigrading (n-p)) ≤ LinearMap.range (H.cycleClass (n-p))`) implies (P) for every native
`u ≠ 0`. (iii) Failure of (P) for some native `u ≠ 0` implies `¬ ChartHodgeStatement V H (n − p)`.
Proof. (ii) by (i) some `θ ∈ U_{n−p}` pairs with `u`; the hypothesis makes it native. (iii) `u ⊥ A_{n−p}` with
`u ≠ 0` forces `A_{n−p} ⊊ U_{n−p}`, again by (i). The converse of (iii) is false (a proper `A_{n−p}` can be
nondegenerate against `A_p`). For `n ≥ 2p`, primitive native `u`, Proposition C gives (P) without (ii).

### 3.4 `n < 2p`
Then `ω^{n−2p}` does not exist and `∫ u ∪ u = 0` by degree (`4p > 2n`, CHECK 5): no self-pairing at all. The
complementary grade `n − p` is LOWER (`n − p < p`). Hard Lefschetz gives `u = ω^{2p−n} v` with a unique
`v ∈ U_{n−p}` (`v = Λ^{2p−n} u`, a Hodge class, NOT algebraic in general), and for `θ` of degree `2(n−p)`:
`∫_X u ∪ θ = ∫_X v ∪ θ ∪ ω^{2p−n} =: B'(v, θ)`. `B'` is the Poincaré pairing transported along the Lefschetz
isomorphism `L^{2p−n} : U_{n−p} ≅ U_p`, hence perfect on `U_{n−p} × U_{n−p}`, but indefinite (CHECK 7, §6 CM3), so
`θ = v` is not guaranteed either. The probe (P) is then exactly
a lower-grade statement on the same `X`: a native `θ` of grade `n − p` with `B'(v, θ) ≠ 0`; it is implied by
`ChartHodgeStatement V H (n − p)` (Proposition D(ii)) and by nothing cheaper that we can prove. This is item 19
(session-037 W19: the lower components must be actual; hypothesis not removable).

## 4. (c) From point agreement to the letter; what `point_adjust` buys and what it does not
`point_adjust` (WF:572-595): from a word `W` and `matchOn : ∀ x, W.cohomologyOperator [W_x] = D [W_x]` it builds
`(1, S) :: (-1, R) :: W` with `S := ⟨R.geometry, R.cohomologyOperator + (D − A), proof⟩` for ANY letter `R`; the
proof uses only `R.realizes_on_points x` and `matchOn x`. So it builds a word with operator `D` from ANY word that
agrees with `D` on point atoms; it does NOT build a geometry for `D`: the `geometry` of `S` is `R`'s and is
irrelevant. What must still be supplied geometrically is a word whose point action is `Φ = [W] ↦ (∫ [W] θ)·cl c`:
by Lemma B, `Σ_j q_j Φ_{K_j}([W]) = (∫ [W] ∪ θ)·cl c` for all `W`. USC §2-3 supplies one letter per
`(c_m(E_j), C_i)`, hence the word `Σ_{i,j} n_i λ_j K_{E_j, C_i}` for `θ = Σ_j λ_j c_m(E_j)`, `c = Σ_i n_i [C_i]`.
Then `T_θ := g_θ ⊗ cl c` is licensed (first conjunct by `point_adjust`, second by `cl c ∈ U`), and
`T_θ u = (∫ u ∪ θ)•α ∉ P`. This closes the trap in the native branch, CONDITIONAL on USC §1-3.

## 5. Paid / assumed / open
* OWNER (paid, CI green per Astra's pin): `word_or_native_trap` (WF:480-549), `transferPair` (:557-564),
  `point_adjust` (:572-595), `point_gap` (:599-619), `failure_split` (:626-678); `FiniteClosedCorrespondence`
  (FCC:72-78), `nativePointImage` (FCC:143-148), `RealizesAmbientOnPoints` (FCCO:231-237),
  `RealizedFiniteClosedCorrespondence` (RCCA:67-76), `realizedWordPair` (RCCA:256-262), `licensed` (OW:19-22),
  `smoothProjective_cycleClass_range_eq_atomic_span` (AtomicSpan:129-134), `SchemeFiniteClosedCorrespondence`
  (Firewall:39-67), `ChartHodgeStatement` (Gate:115-118).
* GLM-INFERENCE (this item): escape lemma §1, Lemma A, Lemma B, the candidate table §2.4, Proposition C,
  Proposition D, §3.4. Checks 1-7 are arithmetic confirmations on `(P¹)^k`, not proofs.
* REPO-PAPER (ASSUMED, unformalized): USC §1 (collision recycling: one reduced left-finite carrier `L` with
  `s_W(L) = Σ_i s_W(B_i)` for all `W`), §2 (weight levels of a finite flat carrier; `K = L ×_P Z` left-finite with
  output `s_W(L)[Z]`), §3 (rank-drop carrier finite flat; `∫ [W] c_m(E)` = length-weighted count; `c_m(E)` span).
  Also assumed: the upper-semicontinuity of `w(c)` (`strict-homogeneous-multiplicity-realization.md` §1, not read here).
* ASSUMED classical (authenticates only): Poincaré duality, hard Lefschetz, Hodge–Riemann bilinear relation,
  Thom–Porteous, projection formula, proper + quasi-finite ⇒ finite, fiber-dimension inequality.
* OPEN: (O1) a Lean term of `FiniteLeftCompiler` (§7) for the algebraic probe class — this is USC §1-3; (O2) `sees`:
  the HR sign rule in owner terms (no cup product or polarization class exists in the repo: 0 hits for `cupProduct`
  in `GST*.lean`), and (P) for non-primitive native `u`; (O3) `n < 2p` (§3.4); (O4) the G0-D law `cl (b · H^j) =
  cl b ∪ ω^j` needed to call `θ` a cycle class in the repo's vocabulary.

## 6. Counter-models and failed identities
* CM1 (`D × C`): `X = P¹ × P¹`, `p = 1`, `D = F₁`, `C = F₂`. `K = F₁ × F₂`; the left fiber over `(0,t) ∈ F₁` is
  `{(0,t)} × F₂ ≅ P¹`, infinite. The identity "cup with `[F₁]` and integrate, output `[F₂]`" is NOT realized by
  `D × C`. Next definition: a carrier finite over `X` (USC §2).
* CM2 (isotropic non-primitive pivot): `X = E × E` or `P¹ × P¹`, `p = 1`, `ω = F₁ + F₂`, `u = 2F₁ = (F₁ − F₂) +
  (F₁ + F₂)`. `u ≠ 0`, `u ∪ ω = 2F₁F₂ ≠ 0` (not primitive), `∫ u² ω^{0} = 0` (CHECK 3, `λ = 1`): the self-probe
  `θ = u` fails. The probe exists at another `θ`: `θ = F₂`, `∫ u θ = 2 ≠ 0`. So "native `u ≠ 0` ⇒ `θ = u ω^{n−2p}`
  works" is false; primitivity (or (P)) is needed.
* CM3 (`n < 2p`, the Lefschetz preimage is isotropic): `X = (P¹)³`, `n = 3`, `p = 2`, `ω = h₁+h₂+h₃`,
  `v = h₁ ∈ U₁`, `u = ω v = h₁h₂ + h₁h₃` (native). `∫ u ∪ v = 0` while `∫ u ∪ h₂ = 1` (CHECK 7). `B'` on `U₁`
  is the matrix with zero diagonal and unit off-diagonal: perfect, indefinite, `h₁` isotropic. So the probe
  `θ = Λ^{2p−n} u` fails; the probe (P) still holds here because grade `n − p = 1` is Hodge (Lefschetz (1,1)).
* FI1 (failed identity, the unformalized content of the compiler): "the rank-drop carrier `D_E` itself has
  `s_W(D_E) = ∫_X [W] c_m(E)` for all `W`". On `X = P¹`, `D = V(t₁² − s t₀²) ⊂ P¹ × P¹` (finite flat of degree 2
  over `X`): over generic `s` the fiber has `2` reduced points, over `s = 0` (the discriminant `4s`) ONE double
  point. Owner score `s_W(D)`: `2` then `1`; cycle count: `2` then `2` (CHECK 4). The owner's `nativePointImage`
  counts set-theoretically (FCC:31-34), so the raw carrier disagrees on the discriminant component, and
  `point_adjust` needs agreement on ALL points. The repair is USC §1-2 (unfold lengths `w(c)` into levels
  `{w ≥ j}`, then merge into one reduced carrier by collision recycling); it is not a natural construction.
* FI2: "the HR form pairs `(p,p)` with itself using `H^{n−2p}` of degree `n − 2p`" — the class has degree
  `2(n−2p)`; with the wrong degree the total is `n + 2p ≠ 2n`.

## 7. (d) Candidate Lean statements (GLM-PROPOSED, unchecked; owner types, Mathlib only; no file written)
```lean
open GSTClassicalHodgeFiniteClosedCorrespondence GSTClassicalHodgeFiniteClosedCorrespondenceOperator
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra GSTPermanentDivision.S
open GSTNativeCodimensionCyclePresentation

/-- A genuine finite closed correspondence computes the probe functional `g` on every codim-p point atom with
output the fixed cycle `Z`: exactly the `realizes_on_points` field of the letter `g ⊗ cl Z`. -/
def RealizesProbe (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (g : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) (Z : codimensionCycles V.X p)
    (K : FiniteClosedCorrespondence V) : Prop :=
  K.RealizesAmbientOnPoints (H := H) (g.smulRight (H.cycleClass p Z))

/-- One realized probe letter is licensed once its output is Hodge (`by simp`: `1 • R + 0 = R`). -/
theorem licensed_of_realizesProbe {g Z} (hZ : H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    {K} (h : RealizesProbe V H p g Z K) : licensed H p (g.smulRight (H.cycleClass p Z)) :=
  ⟨⟨[(1, ⟨K, _, h⟩)], by simp [realizedWordPair]⟩,
    fun y _ => show g y • H.cycleClass p Z ∈ _ from Submodule.smul_mem _ (g y) hZ⟩

/-- (O1) OPEN, REPO-PAPER USC §1-3: the finite-left compiler for a class `probe` of functionals
(the intended members: `x ↦ ∫ x ∪ cl D`, `D` of codimension `n − p`). -/
def FiniteLeftCompiler (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ)
    (probe : (RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) → Prop) : Prop :=
  ∀ g, probe g → ∀ Z : codimensionCycles V.X p,
    ∃ K : FiniteClosedCorrespondence V, RealizesProbe V H p g Z K

/-- Complementary-probe data at chart `(V,H,p)`. -/
structure ComplementaryProbe (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : ℕ) where
  probe : (RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ) → Prop
  license : ∀ g, probe g → ∀ Z : codimensionCycles V.X p,
    H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p) → licensed H p (g.smulRight (H.cycleClass p Z))
  -- (O2) every nonzero native Hodge class is seen by some probe (Proposition C; Proposition D(ii))
  sees : ∀ u : RationalSingularCohomology H.analytification (2*p),
    u ∈ rationalHodgeSubspace (H.hodgeBigrading p) → u ∈ LinearMap.range (H.cycleClass p) → u ≠ 0 →
    ∃ g, probe g ∧ g u ≠ 0

/-- With complementary-probe data, Astra's trap cannot occur in its native branch: either the cyclic certificate
exists, or the trap detector sees a NON-native Hodge class (the Hodge statement fails at the chart). -/
theorem certificate_or_missing_of_probe
    [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)] (P : ComplementaryProbe V H p)
    (a : codimensionCycles V.X p) (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (hz : H.cycleClass p a ≠ 0) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic) ∨
      ∃ α : ClassicalHodgeFiber V H p, α.val ∉ LinearMap.range (H.cycleClass p) := by
  classical
  rcases word_or_native_trap H p a ha hz with cert | ⟨α, q, b, see, hb, nz, blind, trap⟩
  · exact Or.inl cert
  by_cases native : α.val ∈ LinearMap.range (H.cycleClass p)
  · obtain ⟨c, hc⟩ := native
    obtain ⟨g, hg, gu⟩ := P.sees (H.cycleClass p b) hb ⟨b, rfl⟩ nz
    have h1 : q ((g.smulRight (H.cycleClass p c)) (H.cycleClass p b)) ≠ 0 := by
      simp only [LinearMap.smulRight_apply, map_smul, smul_eq_mul, ← hc]
      exact mul_ne_zero gu see
    exact absurd (trap g _ (P.license g hg c (by rw [hc]; exact α.property))) h1
  · exact Or.inr ⟨α, native⟩

/-- Corollary: probe data + Hodge at the chart ⇔ certificate for every live native seed (⇐ by the theorem, → by
W04 Lemma 1: `P = U` forces `U ≤ range cl`). -/
theorem certificate_of_probe_of_chartHodge [FiniteDimensional ℚ (ClassicalHodgeFiber V H p)]
    (P : ComplementaryProbe V H p) (h : ChartHodgeStatement V H p) (a : codimensionCycles V.X p)
    (ha : H.cycleClass p a ∈ rationalHodgeSubspace (H.hodgeBigrading p)) (hz : H.cycleClass p a ≠ 0) :
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.seedCycle = a ∧ C.IsKrylovCyclic := by
  rcases certificate_or_missing_of_probe P a ha hz with cert | ⟨α, out⟩
  · exact cert
  · exact absurd (h α.property) out
```
`FiniteLeftCompiler V H p probe` implies `ComplementaryProbe.license` through `licensed_of_realizesProbe`.
The proof of `certificate_or_missing_of_probe` is the escape lemma of §1 (the `simp only` line needs `q (cl c)`
rewritten to `q α.val` before `mul_ne_zero gu see`; the integrator must compile it). What is NOT in the repo and
must be supplied for (O2): the polarization class `ω = c₁(O(1)|_X)` as an owner object, a cup product and
integration on `RationalSingularCohomology`, the G0-D law `cl (b · H^j) = cl b ∪ ω^j`, and the HR sign rule; with
them `sees` is Proposition C for primitive `u` and Proposition D(ii) under `ChartHodgeStatement V H (n − p)`.
