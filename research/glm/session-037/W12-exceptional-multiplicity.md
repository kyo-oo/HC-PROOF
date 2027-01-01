# W12 — Compute the actual exceptional multiplicity  (GLM session 037)

## Assignment
Question: is DOT's exceptional multiplicity (Segre-class pushforward `σ_*F^k`, weight `w_{p−c+l}`-law, navigation
factor `m^{p−c}`) exact, what does Lean track of it, what is the B.12 ledger, and does slice S20 feed the target.
Files: `research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md` §2 (`:13`, `:23-36`); W06's report;
`GSTUniversalResolvedSupportHodge.lean:2638-2648`; `GSTUniversalChowRetractToTarget.lean:413-500, 880-940`;
the ten S20 modules; `/tmp/w12_check.py` (new, scratch). No Lean file (the elementary law is W06's).

## Answer in one sentence
The exceptional multiplicity is exact and strictly positive: recomputed from the Chern class `c(N)=(1+h)^r(1-h)`
through the Segre inversion and the pushforward law `σ_*F^k=(−1)^{k−1}s_{k−a}(N)` by two independent methods on all
1330 triples `2≤p≤20`, it equals `w_{p,c,l}` with 0 mismatches, and the weight identity now has a three-line proof;
but it only weights `q([W])` for a SUPPLIED prime `W`, so B.12 is REDUCED to a q-visible `W` on arbitrary `X`.
Label: REDUCED

## Exact statements relied on (file:line, quoted)
`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md`:
* `:13` "Strict reduced-fiber licence of literal C not automatically paid (branch lengths/image collapse); use standard
  existing actual auxiliary-P finite-left compiler with θ=H^p and full actual V to realize same rank-one strict word."
* `:23` "Residual regular center T=P^{l−1}_{κ(η_W)} in E, codim a=p−l+1, normal Chern (1+h)^r(1−h) (linears O(1)^r, y
  trivial, E-normal O(−1)), E|T=−h. Blow T, F exception, E_J=E+F. σ_*F^k=0 for k<a, else (-1)^{k−1} i_*s_{k−a}(N)"
* `:24-27` "coeff_W(E_J^p−E_I^p)=(-1)^{p−1} Σ_{k=a}^p binom(p,k)[h^{k−a}](1+h)^(−r)(1−h)^(−1)
  =(-1)^{p−1}[z^{l−1}](1+z)^{p−r}/(1−z) =(-1)^{p−1} w_{p,c,l}, w=Σ_{j=0}^{l−1} binom(p−c+l,j)>0."
* `:28` "Thus Q(J)−Q(I)=−w q([W]). … Checked p=3,c=2,l=2 gives 3 E F² + F³ push +4[W]"
* `:30` "Thus exact Q difference −e(Q) w q[W]." · `:35` "Exact Q(J(m))−Q(I)=−Σ_i m_i^{p−c} q([W_i])."
* `:36` "1→2 changes only component factor 2^{p−c}−1; cardinal superincreasing integer weights single shot (plus baseline
  if I not blind)." · `:36` "This is source extraction from ACTUAL conormal rank-jump bank, not universal acquisition of bank."
Owner Lean: `GSTUniversalResolvedSupportHodge.lean:2644` `(hExceptional : push (exceptional^c) = sign*center)`;
`GSTUniversalChowRetractToTarget.lean:420` "these declarations do NOT construct the blowup in Mathlib"; `:889-890`
"The existence of the blowup and these geometric Gysin maps is still an external scheme-theoretic instantiation";
`:539-540` "The true geometric blowup Gysin comparison maps remain a separate instantiation obligation."

## Result
**1. The pushforward law (derived, not assumed).** `σ : B'=Bl_T B → B`, `T` regular of codimension `a`, `N=N_{T/B}`,
`F` exceptional, `π : F=P(N)→T`, `H=c_1(O_F(1))` (so `O(F)|_F=O_F(−1)`, `F|_F=−H`). The self-intersection formula for
the Cartier divisor `F` gives `F^k = i_{F*}((−H)^{k−1}∩[F])` for `k≥1`; hence `σ_*F^k = π_*((−H)^{k−1}∩[F])`, which is
`0` for `k<a` (dimension) and `(−1)^{k−1} s_{k−a}(N)∩[T]` for `k≥a` by the definition `s_j(N)=π_*(H^{a−1+j}∩[F])` of
the Segre class (`s(N)=c(N)^{-1}`). This is exactly DOT `:23`. The owner's doc comment above `proper_blowup_mixed_push`
quotes only the case `k=c` (`s_0=1`).
**2. The Chern class `c(N)=(1+h)^r(1−h)` re-checked in the chart.** In the bad-pivot chart `B` has coordinates
`(u_good, u_bad, x_c, y)`, `E_I={x_c=0}`, `T={u_good=x_c=y=0}`, and I verified `J·O_B = x_c·(u_good,x_c,y)` with both
inclusions (so `K=I_T`, a regular ideal). Passing to the other bad chart `x_2↔x_3` the normal frames change by
`∂_{u_1} ↦ u_2^{-1}∂_{u'_1}`, `∂_{x_3} ↦ u_2 ∂_{x_2}`, `∂_y ↦ ∂_y`: the `r` linear directions are `O(+1)^r`, the
`E`-normal direction `O(−1)`, the `p−c` `y`-directions trivial. So `c(N)=(1+h)^r·1^{p−c}·(1−h)` has rank
`r+(p−c)+1=p−l+1=a` (checked on every triple), confirming DOT's signs. (A conormal argument that gives `O(−1)^r`
is wrong: `u_good=x_good/x_c` generates an `O(−1)`-line in the CONORMAL.)
**3. Which divisor `E_J` is.** `J·O_{B'} = σ^*(O(−E_I)⊗I_T) = O(−σ^*E_I−F)`, so `E_J = σ^*E_I + F = E' + 2F`
(`E'` the strict transform; `σ^*E_I=E'+F` since `E_I` is smooth along `T`). DOT's `E_J=E+F` is correct with `E` the
TOTAL transform. Then `E_J^p − σ^*E_I^p = Σ_{k≥1} C(p,k) σ^*E_I^{p−k}·F^k` and, by the projection formula and
`E_I|_T=−h`, `σ_*(σ^*E_I^{p−k}F^k) = (−1)^{k−1}(−h)^{p−k}s_{k−a}(N)∩[T] = (−1)^{p−1}[z^{k−a}]s(N)·[pt_T]`, because
`h^{p−k}·h^{k−a}=h^{p−a}=h^{l−1}` is the point class of `T=P^{l−1}`. Hence
`coeff_W(σ_*E_J^p − E_I^p) = (−1)^{p−1} Σ_{k=a}^p C(p,k)[z^{k−a}](1+z)^{−r}(1−z)^{−1}` — DOT's first form, and
`Q(J)−Q(I) = (−1)^p·coeff_W·q([W]) = −w·q([W])`. Notation flag: with `E` read as the strict transform `E'` one has
`E'|_F=H−h` and the same example gives `+1[W]` instead of `+4[W]`; DOT's formula fixes the total-transform reading.
**4. Proof of the weight identity (W06 left it open).** Put `S(z)=(1+z)^{−r}(1−z)^{−1}`. Since `[z^{k−a}]S=[z^{p−a}](z^{p−k}S)`
and `[z^{k−a}]S=0` for `k<a`, `Σ_{k=a}^p C(p,k)[z^{k−a}]S = [z^{p−a}] S(z)·Σ_{k=0}^p C(p,k)z^{p−k} = [z^{l−1}](1+z)^{p−r}/(1−z)`.
Expanding `(1+z)^{p−r}/(1−z)` gives `Σ_{j≤l−1} C(p−r,j) = Σ_{j<l} C(p−c+l,j) = w_{p,c,l}` (`l−1<p−c+l`). This proves
the coefficient identity for all `r≥0`, `l≥1`, `p≥l−1`; it does not touch the geometric step 3.
**5. Two-method check (Tier-0 evidence; `/tmp/w12_check.py`, 25 s).** Method A: sympy `expand` of `c(N)`, `series` of
`1/c(N)` (the Segre class is computed by INVERTING the Chern polynomial, not from the closed form). Method B: pure-Python
binomial expansion of `(1+h)^r`, of `(1−h)`, the trivial factors as `(1+0h)^{p−c}=[1,0,…]`, convolution, recursive
inversion `s_n=−Σ_{i=1}^n c_i s_{n−i}`. Each method then forms `push_k`, assembles `Σ_k C(p,k)(−1)^{p−k}push_k`, and
tests it against `(−1)^{p−1}w`. Verbatim output (9 lines):
```
Triples 2<=p<=20, 1<=c<p, 1<=l<=c: 1330;  rank(r+1+(p-c)=a): 1330/1330
[A sympy: expand c(N), series 1/c(N)] pipeline == (-1)^(p-1) w, direct == w, dQ == -w: 1330/1330
[B pure Python: binomial convolution + recursive inversion]                  : 1330/1330
[route 3] pi_*(H^(a-1+j)) from H^a+c_1H^(a-1)+...+c_a=0 equals s_j h^j (j<l)   : 1330/1330
mismatches: 0 []
positivity of the multiplicity w on this range: 1330/1330 (min 1, max 1048555 at (20, 19, 19))
   terms E^(3-k)F^k -> [W]-coefficient: 3E^2F^1->0, 3E^1F^2->1, 1E^0F^3->1;  total 4 = w_(3, 2, 2);  Q(J)-Q(I)=(-1)^3*4 q[W] = -4 q[W]
navigation 1->2: (2^d-1)+1 = 2^d for d=p-c in 1..18: True; literal powers m^d superincreasing (m<12): {1: False, 2: False, 3: False}, first failure m: {1: 3, 2: 5, 3: 6}
exact ints throughout; sympy 1.14.0
```
Route 3 is a consistency check of the Segre definition against the projective-bundle relation (algebraically the same
recursion as B, so not independent of it). My first run had a bug (trivial factors expanded as `(1+h)^{p−c}`) and
rightly failed 1140 triples; the fixed script is the one reported. Evidence, not a proof substitute.
**(ii)** `p=3,c=2,l=2`: `a=2`, `r=0`, `N=O⊕O(−1)`, `s(N)=1/(1−h)`; `σ_*F=0`, `σ_*F²=−[T]`, `σ_*F³=h[T]`;
`3E²F↦0`, `3EF²↦3[W]`, `F³↦1[W]`, total `+4[W]=+w_{3,2,2}`, and `Q(J)−Q(I)=−4q([W])`. Matches DOT `:28`.
**(iii)** DOT's sentence `:36` asserts, inside `Q(J(m))−Q(I)=−Σ_i m_i^{p−c}q([W_i])` (`:35`), that raising one cardinal
`m_i` from 1 to 2 replaces the `i`-th weight `1^{p−c}=1` by `2^{p−c}`, i.e. adds `(2^{p−c}−1)` copies of `q([W_i])`,
and touches no other component; the second clause claims the weights are superincreasing so one reading decodes all
`q([W_i])`. The arithmetic `(2^d−1)+1=2^d` holds for `d=1..18`. FLAG: the literal weights `m^{p−c}` (`m=1,2,3,…`) are
NOT superincreasing for any `d≥1` (`d=1`: `3=1+2` at `m=3`; `d=2`: `25<30` at `m=5`; `d=3`: `216<225` at `m=6`), so
"superincreasing" needs a chosen sequence of cardinals, not `m_i=i`; DOT does not give one.

## Lean file
None written. `GLMProposed/GLMS37W06.lean` (W06, ABSTRACT-LEAN-UNCHECKED) already carries the elementary laws
(`w_pos`, `w_succ`, `w_one`, `w_top`, `w_example_p3_c2_l2`, the sign laws, `nav_weight_pos`). Not formalised anywhere:
the coefficient identity of step 4 and every geometric statement of steps 1–3.

## Lean status of exceptional multiplicities (task 2)
| multiplicity | where it exists | in owner Lean? |
|---|---|---|
| `σ_*F^c=(−1)^{c−1}[S]` (only `k=c`, i.e. `s_0=1`) | DOT `:23`; doc comment above `:2638` | only as the HYPOTHESIS `hExceptional : push (exceptional^c) = sign*center` (`:2644`) with `sign` a free ring element; `proper_blowup_mixed_push` (`:2638-2648`) is the two-line ring consequence `push (pull source * exceptional^c) = sign * (source*center)`; `hExceptional` occurs in NO other module (grep: 0) — never instantiated by a blow-up |
| `σ_*F^k=(−1)^{k−1}s_{k−a}(N)` for `k>a`, Segre classes `s_j`, `j≥1` | DOT `:23` | no (no Segre class, no Chern class of a normal bundle, no `codim`-`a` pushforward anywhere in the file) |
| `E_J=σ^*E_I+F`, `coeff_W(E_J^p−E_I^p)=(−1)^{p−1}w_{p,c,l}` | DOT `:24-27` | no |
| Hilbert–Samuel multiplicity `e(Q)` of a parameter ideal at an lci point | DOT `:30` | no (W06: no Lean object named `length`, `mult`, `Hilbert`, `multiplicity` in the two modules it audited; grep of the two files here: `Hilbert` only in prose, `:1550`, `:1981`) |
| navigation weights `m_i^{p−c}` | DOT `:34-35` | only W06's uncompiled `nav_weight_pos : 0 < m^k` |
| Gysin maps | — | SUPPLIED FIELDS: `SchemeBlowupGysin` (`:447-480`: `native`, `betti`, `readout`, `cycleClass_natural`, `readout_hodge`, `reconstruct`; sources indexed by `Option (Fin (c−1))` — an index type, not a multiplicity) and `SchemeExceptionalCenterRetract` (`:897-924`: `exceptionalNative`, `exceptionalBetti`, `centerRecoverNative`, `centerRecoverBetti`, four compatibility fields); `:420`, `:889-890`, `:539-540` say the blow-up and these maps are not constructed |
Conclusion: Lean tracks NO exceptional multiplicity beyond the supplied `hExceptional`; `e(Q)`, the Segre classes
`s_{k−a}(N)` and `m_i^{p−c}` exist only in DOT's paper.

## Places that supply the wanted cycle under another name
`GSTClassicalHodgeBasisCycleBridge.lean:82-90` — `structure HodgeBasisCycleBridge V H p` with fields
`basisCycle : HodgeBasisIndex V H p → codimensionCycles V.X p` and `basisCycle_spec : H.cycleClass p (basisCycle i) =
(hodgeBasis V H p i).1`; `hodge_class_has_cycle_of_basis_bridge` (`:133-141`) then gives `∃ Z, H.cycleClass p Z = alpha`
for every `alpha ∈ rationalHodgeSubspace`. This IS the chart Hodge statement at `(V,p)`, supplied as a structure
field — a reduction, not a supplier (BRIEF F5 stands). Otherwise none found.

## Ledger for B.12 (task 3)
* The multiplicity is exact and positive: `w_{p,c,l}>0` (W06: 4495 triples; here: 1330 triples through the Segre
  pushforward), `e(Q)w>0` (DOT `:30`, `e(Q)` not computed), `m_i^{p−c}>0` (W06 `nav_weight_pos`). So sign and size
  never obstruct: `Q(J)−Q(I)=−w·q([W])≠0` iff `q([W])≠0`.
* Therefore B.12 is `REDUCED` to: *for every smooth projective `X`, every `p`, and every detector `q` with
  `q(α)≠0` for some rational Hodge class `α` at `(X,p)`, there exists a grade-`p` prime `W` (inside the supplied
  lower-grade centre `C`, with the conormal rank jump of `l`, or anywhere) with `q([W])≠0`.* The multiplicity law
  converts such a `W` into a genuine `q`-visible exceptional cycle `π_*E_J^p` with a known nonzero reading.
* `HODGE-STRENGTH`: that surviving statement is the acceptance target of BRIEF F1 restricted to prime cycles, hence
  implies `ChartHodgeStatement V H p` (F1 equivalence), i.e. the rational Hodge statement at `(X,p)`. The weight law
  adds no strength and removes none.
* DOT's caveat `:13`, meaning for multiplicities: the weighted pushforward `V=π_*M^p` and the identity
  `a_*b^*(x)=d_g^p(∫_X xH^p)·π_*M^p` (`:12`, "All multiplicities included") are cohomological identities; the GST word
  needs a REDUCED-fibre correspondence, and the licence that the literal reduced `C` realises it is not automatic:
  components of `C` may be non-reduced (branch lengths) or map to smaller-dimensional images in `X` (image collapse),
  so the integer weight read off `V` need not be the multiplicity of any component of the reduced `C`. DOT's remedy is
  to realise the same rank-one word through the finite-left compiler with `θ=H^p` and the actual `V`. For B.12: the
  exceptional multiplicity is a multiplicity of a PUSHFORWARD CLASS; its realisation as a reduced-cycle multiplicity
  is a separate, unpaid licence. (My reading of the sentence; DOT gives no proof here.)

## Slice audit (S20, 1959 lines; none of the ten modules mentions `ChartHodgeStatement`, `GSTHypothesis`,
`NativeGSTSingleFoldOrbitLaw` or `RealizedCorrespondenceKrylovCertificate`; no `sorry`/`admit`/`native_decide`/`axiom`)
| module | lines | role | feeds the target? | hidden hypothesis / defect flag |
|---|---|---|---|---|
| GSTClassicalHodgeBasisCycleBridge | 146 | `HodgeBasisCycleBridge`, `hodge_class_has_cycle_of_basis_bridge` | Only conditionally | the bridge is a SUPPLIED structure equating basis Hodge classes with cycle classes — the Hodge statement as a field; circular if cited as supply; `maxHeartbeats 30000000` (`:26`) |
| GSTClassicalHodgeCodimensionZeroFundamentalCycle | 146 | canonical codim-0 cycle summing generic points (`finite_coheight_zero`, `codimensionZeroFundamentalCycle`, `cycleClass_codimensionZeroFundamentalCycle` `:106`) | No (codimension 0 only) | none beyond `maxHeartbeats`/`maxRecDepth` |
| GSTClassicalHodgePrincipalSectionNoetherian | 140 | Noetherian / finite-component package for the principal section at a point (`principalSectionAt_strict_cut_crown`) | No | none |
| GSTClassicalHodgeProjectiveSelfCorrespondences | 217 | diagonal and graphs as closed immersions in `X ×_ℂ X`, projection identities, `twist` | No (carriers only) | none |
| GSTClassicalHodgeSchemeCodimensionStalk | 99 | `stalk_dimension_eq_coheight`, codimension-point/stratum dictionary | No | none |
| HodgeDeRhamBridge | 346 | "dictionary" binding Hodge/de Rham to a triadic/dyadic combinatorial universe (`DeRhamLayer j=3^j`, `BettiLayer j=2^j`, `finite_hodge_characterization`) | No | NAMING flag: "Hodge", "de Rham", "cycle-class injection" (`:167`) name statements about `HappyCell`/`ontDensity`; no `RationalSingularCohomology`, no cycle class (0 keyword hits); side hypotheses `hC : C<4`, `hd : d<3`, `hN`, `hHappy` |
| GSTAnalyticAbsorption | 412 | analytic layer of the HC universe: model plane a manifold, flow `x↦x/3^k` smooth, circle `ℝ/ℤ`, Haar, Fourier | No | NAMING flag: "analytic" is the triadic model, not complex geometry (0 keyword hits) |
| GSTClassicalHodgePrincipalSectionDescent | 105 | `cutSupport`, `descendSet`, `strict_closed_descent` | No | none |
| GSTClassicalHodgeKrullPrincipalCut | 94 | Krull principal ideal theorem (`principal_height_eq_one`, `minimalPrime_over_principal_height_one`) | No | none |
| GSTClassicalHodgeProperCutCodimensionOne | 254 | finiteness of coheight-one points of proper closed cuts (`finite_principal_cut_coheight_one`) | No | explicit topological side hypotheses `hS`, `hC` (not Hodge) |
S20 is the classical cutting engine plus two HC-universe absorption modules; it reaches the target only through the
supplied `HodgeBasisCycleBridge`.

## Repair notes
None assigned.

## What remains
1. GEOMETRIC (DOT, paper-level; steps 1–3 above re-derived by hand, not formalised): for smooth projective `X`, a
   regular immersion `C` of codimension `c<p`, a grade-`p` prime `W⊂C_reg` with conormal corank `l`, the ideals
   `I⊃J` of DOT `:22` and `σ : Bl_T(Bl_I X)→Bl_I X`: `coeff_W(σ_*E_J^p−E_I^p)=(−1)^{p−1}w_{p,c,l}` with
   `w_{p,c,l}=Σ_{j<l}C(p−c+l,j)`. The algebraic identity is proved (step 4); the global patching ("require actual coherent
   global preimage and bank", `:23`) is DOT's.
2. THE SURVIVING ACQUISITION (HODGE-STRENGTH, OPEN): `∀ X` smooth projective, `∀ p`, `∀ q` linear with `q(α)≠0` for some
   `α` rational Hodge at `(X,p)`: `∃ W ⊂ X` grade-`p` prime with `q([W])≠0`. Nothing in the repo or in DOT's §2
   constructs `W`; `:36` "not universal acquisition of bank".
3. NONREDUCED LENGTH `e(Q)` (OPEN, no formula; W06 item 2) and the reduced-fibre licence of `:13` (OPEN).
4. The "superincreasing" clause of `:36` needs a concrete cardinal sequence or a correction.
