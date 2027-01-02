# W3 — One genuine finite-left carrier on an arbitrary X: sheets, right weights, and the target-sensitive scalar (GLM worker 3, session 039)

Labels: PROVED-CI · LEAN-UNCHECKED · PROVED-PAPER · REDUCED (to a named input) · OBSTRUCTED (witness) · OPEN.
Read: `BRIEF-039.md`; session 038 `W02-dot-finite-left.md`, `W5-finite-left-fibres.md`, `W6-realize-signed-word.md`; DOT `research/proof-assembly/gst-auto-runs/2027-01-01-1053-ist.md`
(newest, commit `8fd49970`), `…-1023-ist.md`, `…-0953-ist.md` (and `c928fd7` = 09:53 quoted in W02); `research/proof-assembly/universal-strict-converse.md` (usc) §2–§3;
`research/glm/universal-construction/W10-conormal-rank-jump.md` (read only). Owner Lean quoted from the working tree. No Lean written. No git writes.
Time-stamped: written inside the 18-minute window; the two arithmetic checks were done by hand (intersection rings `ℚ[H,V]/(H²,V²)`, `HV = 1` and `ℚ[h₁..h₄]/(h_i²)`).

## Assignment
(1) identify the owner's D-fold in Lean and its licence; (2) name DOT's genuine finite-left carrier, its left fibres (sheets) and the right residue
weight per sheet, with the point image and each number marked CONSTRUCTED / ASSUMED on the original `V.X`; (3) compute `S(R) = Σ i, q i (cl (R.geometry.nativeOperator p (z i)))`
on a concrete `X` with the session-038 W8 bank `{h₁h₄, h₁h₂, h₁h₃}` at `p = 2`, sheet by sheet with all cancellations; (4) for which `q` is `S(R) ≠ 0`.

## Answer in one sentence (PROVED-PAPER on honest cycle classes; REDUCED on the original `V.X` to the carrier's existence)
DOT's only genuine finite-left carrier is `universal-strict-converse.md` §2–§3's `K = D ×_P Z ⊂ X × Z ⊂ X×X` (determinantal rank-drop cover `D → X`,
auxiliary `P`, target `Z`); it realizes exactly `T = r ⊗ cl(Z)`, `r(y) = ⟨y · c_m(E), [X]⟩`, every right residue weight is a POSITIVE integer and
`nativePointImage p (η_W) = ⟨[W], c_m(E)⟩ • at(η_Z)`, so on `X = (P¹)⁴`, `p = 2`, with `E = O(1,1,1,1)^{⊕2}` and `Z = {pt}×P¹×P¹×{pt}` the scalar is
`S(R) = 2 · (q₁ + q₂ + q₃)(h₁h₄)` — zero set a HYPERPLANE in `q`-space, nonzero for the occurring `q` with `q₁ = h₁h₂* + h₁h₄*`, `q₂ = q₃ = 0` (`S = 2`).

## Exact statements relied on (file:line, quoted)
* D-fold, `GSTPersistentDFoldCore.lean:43-48`: `structure Program (I : Type u) (D : Type v) (A : Type w) (B : Type x) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] (cl : A →ₗ[ℚ] B) where` / `nativeFold : D → Module.End ℚ A` / `bettiFold : D → Module.End ℚ B`. `:70-71` `nativeStep d x := (x.1, x.2.2, P.nativeFold d x.2.2 + x.2.1 + P.birth d x.1)`; `:73-74` `bettiStep` with `bettiFold`/`bettiBirth`; `:79-80` `theorem step_square (d) (x) : P.classState (P.nativeStep d x) = P.bettiStep d (P.classState x)`. `grep -c RealizesAmbientOnPoints\|FiniteClosedCorrespondence` in `GSTPersistentDFoldCore.lean`, `GSTDFoldBirthColumnFactory.lean`, `GSTFundamentalClassWeightOne.lean` = **0**. `foldOperator`: 0 files. `QuantaFlux` is a namespace (`GSTQuantaFlux.lean:6` `namespace GSTSConstructionField.QuantaFlux`; `GSTSUniversalRead.lean:9`). `GSTG0DLawsAtArbitraryV`: 1 file (KernelBridge). Other D-fold files are graphs/schedules (`GSTPersistentDFoldGraphCore.lean:43-78` `graph`, `schedule`, `reachable_node`), i.e. combinatorics.
* `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:113-120` `noncomputable def nativeOperator (K : FiniteClosedCorrespondence V) (p : Nat) : codimensionCycles V.X p →ₗ[ℚ] codimensionCycles V.X p := … (compactCyclePresentationLinearEquiv V.X p).toLinearMap.comp ((K.presentationOperator p).comp (compactCyclePresentationLinearEquiv V.X p).symm.toLinearMap)` — the LINEAR extension of the point action (`W02` quotes `:120-148` `targetAtomPresentation`/`transition`/`nativePointImage`: `Finsupp.single ⟨K.right z, hz⟩ (pointResidueWeight K.right z)` if `coheight (K.right z) = p`, else `0`; `Transport:54` `pointResidueWeight f x = (residueDegree f x : ℚ)` = `[κ(z) : κ(f z)]`, set-theoretic).
* `GSTClassicalHodgeFiniteClosedCorrespondenceOperator.lean:231-237` `RealizesAmbientOnPoints K T := ∀ x : CodimensionPoint V.X p, H.cycleClass p (K.nativePointImage p x) = T (H.cycleClass p (codimensionPointCycle V.X p x))`; `…RealizedClosedCorrespondenceAlgebra.lean:67-76` `structure RealizedFiniteClosedCorrespondence V H p` (`geometry`, `cohomologyOperator`, `realizes_on_points`).
* usc §3 (`universal-strict-converse.md:126-152`): "For a globally generated bundle E on X of rank r≥m, take r−m+1 general sections of F = pr_X^* E ⊗ pr_P^* O(k) on X×P and let D be their rank-drop locus. The usual maximal-minor construction makes D finite flat over X for sufficiently large k." … "The top Chern test on a P-fiber is binom(r,m) k^m times the point class, so no fiber is empty." … "Thom–Porteous gives [D]=c_m(F)∩[X×P]." … "the coefficient of [P] in the proper push of the flat pull of [W] to D is ∫_X cl(W)c_m(E)." … ":167-169" "The FINAL carrier K of §2 thus individually realizes R_(E,Z)(α) = (∫_X α c_m(E)) cl(Z) on all point atoms for the canonical Betti map."
* usc §2 (`:100-116`): "Now choose any integral Z⊂X of dimension m, and a finite surjective map g:Z→P^m, obtained by a linear projection from a projective embedding with disjoint center. … The carrier K = L ×_P Z ⊂ X×Z ⊂ X×X is genuinely closed and left-finite. Over a point c∈L_x that does not dominate P, the right images on Z are all smaller dimensional, so not counted in the native codimension-p rule. If c dominates P, set k=κ(P), M=κ(c), F=κ(Z). The generic fiber above c is Spec(M⊗_k F), a product of fields since characteristic is zero. Every term maps to the generic point of Z, and the sum of right-residue degrees over F is dim_F(M⊗_k F)=[M:k]. There is no left length missing. … The exact native output on [W] is therefore s_W(L)[Z]."
* DOT 10:53 §3(c): "For the actual char0 blowup with P_lines(N), E|E=−ξ, π_E*ξ^(c−1+j)=s_j(N), q(π_*E^p)=(-1)^(p−1) q_C. A genuine original codim-p prime follows from signed actual Segre class." §4: "Exact actual CH_Q identity for ALL m≥0, p≥c: Δ^p ch_p(I^m)=−i_*s_(p−c)(N)=(-1)^p π_*E^p."
* W02 §2 checklist (still valid): G5 "the compiler carrier: rank-drop locus D ⊂ X×P, finite flat over X … ASSUMED. The structure FiniteClosedCorrespondence exists; no instance of this shape is constructed"; G6 weights = right residue degree, set-theoretic, "agree [with scheme lengths] only if the compiler's fibres are reduced. ASSUMED"; G8 honest `cl (at x) = [W_x]` ASSUMED for the owner's free `cycleClass`.

## Result

### 1. The owner's D-fold (Task 1)
The "D-fold" is `GSTPersistentDFoldCore.Program`: an abstract PAIR of operator families `nativeFold : D → End(A)`, `bettiFold : D → End(B)` over an abstract
cycle-class map `cl : A →ₗ[ℚ] B`, plus a naturality square (`step_square`: `classState ∘ nativeStep = bettiStep ∘ classState`, i.e. the native fold and the Betti fold
commute with `cl` up to the `birth` terms). It is **not** a `FiniteClosedCorrespondence`, carries no `carrier`, no `leftFiber_finite`, no `nativePointImage`, and
**no licence on points**: none of the three D-fold files mentions `RealizesAmbientOnPoints` or `FiniteClosedCorrespondence` (count 0). `QuantaFlux` is a namespace of
the S-field (`GSTSConstructionField.QuantaFlux`), also combinatorial (`W06 §2`: the only fold OPERATOR is `quadricFoldOperatorOf α β f g := LinearMap.smulRight f β`, abstract).
So the fold operator on cycles/cohomology is an operator pair with a class-level square; its "realization on points" is NOT supplied by any theorem — the ONLY owner
structure with a point licence is `RealizedFiniteClosedCorrespondence` (`realizes_on_points : geometry.RealizesAmbientOnPoints cohomologyOperator`), and the only
owner carriers with such a licence are graphs and point-pairs (W02 §2 table; W06 §1: "No owner term builds a carrier that is a finite cover of degree > 1 on the left").

### 2. DOT's genuine finite-left carrier (Task 2)
DOT's latest three reports (10:53, 10:23, 09:53) do not build a new carrier; they MANUFACTURE sources (residual-world, Segre lifts of blow-up centres, ideal-power waves).
The one genuine finite-left carrier DOT names is usc §2–§3's, which 09:53 (c928fd7:L13) invokes: "use standard existing actual auxiliary-P finite-left compiler
with θ=H^p and full actual V to realize same rank-one strict word". Its data on the original `X` (dim `n`, grade `p`, `m := n − p` = dimension of the cycles):
`E` globally generated of rank `r ≥ m`; `P` auxiliary projective space; `k ≫ 0`; `D ⊂ X×P` the rank-drop locus of `r−m+1` general sections of `F = pr_X^*E ⊗ pr_P^*O(k)`;
`Z ⊂ X` integral of dimension `m` with finite surjective `g : Z → P^m =: P`; `K := D ×_P Z ⊂ X × Z ⊂ X × X`, `left = pr_X ∘ (D ×_P Z → D)`, `right = pr_Z → X`.
**Sheets.** For a genuine codimension-`p` point `x = η_W` (W integral, dim `m`): the left fibre `K_x` is finite. Its points are indexed by pairs `(c, i)`:
`c` runs over the points of the finite algebra `L_x = D ×_X κ(x)` (dimension `N = binom(r,m)·k^m` over `κ(x)`, so `Σ_c [κ(c):κ(x)] = N`), and only the `c` that
DOMINATE `P` (image `= η_P`) count; over each such `c` the fibre of `K → D` is `Spec(κ(c) ⊗_k F)` (`k = κ(P)`, `F = κ(Z)`, both finite extensions inside `κ(c)`… `κ(Z)`),
a product of fields `∏_i F_{c,i}` in characteristic 0; each factor is ONE sheet `z_{c,i}`.
**Right weight per sheet.** `pointResidueWeight K.right z_{c,i} = residueDegree = [F_{c,i} : F] = [κ(z_{c,i}) : κ(η_Z)] ≥ 1`, a positive integer; `coheight (right z) = p`
always (the image is the generic point of `Z`, dim `m`), so no sheet is dropped. Sum over the sheets above one `c`: `Σ_i [F_{c,i}:F] = dim_F (κ(c) ⊗_k F) = [κ(c):k]`.
Sum over all `c`: `Σ_{c dom P} [κ(c):k] = s_W(L) = ∫_W c_m(E)` (usc: the coefficient of `[P]` in the push of `(W×P)·[D]`; the `pr_P`-vertical part of `c_m(F)` is
contracted and pushes to `0`, so only the `pr_X^*c_m(E)` part survives). Sheets above a non-dominating `c` have `coheight (right) > p` ⇒ weight `0` (dropped, FCC:126-130).
**Point image** (with `W_x` the closure of `x`, `[W_x]` its class):
    nativePointImage p x  =  ( ∫_{W_x} c_m(E) )  •  at(η_Z)        (an integer multiple; every sheet has weight ≥ 1, so NO cancellation inside one carrier).
    cl (K.nativeOperator p z)  =  Σ_{x ∈ supp z} z(x) · ⟨cl(at x), c_m(E)⟩ · cl(Z)  =  r(cl z) • cl(Z),   r(y) := ⟨y · c_m(E), [X]⟩.
Status on the original `V.X`: the determinantal cover `D` (existence, flatness, degree `N`) — ASSUMED (W02 G5; nothing in owner Lean); `Z`, `g` — ASSUMED; the carrier
literal `K` as a `FiniteClosedCorrespondence V` — ASSUMED (structure exists, no instance); the weights `[κ(z):κ(right z)]` — CONSTRUCTED by the owner's DEFINITION
(`Transport:54`) once `K` exists, but equal to the scheme lengths only for reduced fibres — ASSUMED (W02 G6); `cl (at η_W) = [W]` — ASSUMED (G8). The letter
`(K, r ⊗ cl(Z), h)` is then a `RealizedFiniteClosedCorrespondence` by definition, `h` being the point identity above.

### 3. The scalar on `X = (P¹)⁴`, `p = 2`, bank `{h₁h₄, h₁h₂, h₁h₃}` (Task 3)
Data: `n = 4`, `p = 2`, `m = 2`; `E := O(1,1,1,1)^{⊕2}` (globally generated, `r = 2 = m`), `k ≥ 4` (usc's all-fibre check needs `k ≥ ell−1`, `ell > n = 4`), so `N = binom(2,2)·k² = k²` sheets generically
(`k = 4`: 16). `c₂(E) = c₁(O(1,1,1,1))² = (h₁+h₂+h₃+h₄)² = 2·(h₁h₂+h₁h₃+h₁h₄+h₂h₃+h₂h₄+h₃h₄)`. `Z := {pt}×P¹×P¹×{pt}` (integral, `≅ P¹×P¹`), `g` := the `(1,1)`-conic in `P²`
(`Z → P²` finite onto a conic; usc's "linear projection … with disjoint centre"), `w := cl Z = h₁h₄`. Read `r(y) = ⟨y · c₂(E), [X]⟩`, so `r(h_i h_j) = 2` for every `i < j`.
Bank: `z₁ = at η_{S₁}`, `S₁ = {pt}×P¹×P¹×{pt}` (class `h₁h₄`); `z₂ = at η_{S₂}`, `S₂ = {pt}×{pt}×P¹×P¹` (class `h₁h₂`); `z₃ = at η_{S₃}`, `S₃ = {pt}×P¹×{pt}×P¹` (class `h₁h₃`). Hodge class `y := h₁h₂ = cl z₂` (take `c = z₂`).

Readings `q i (image of z i)`, sheet by sheet (operator `T = r ⊗ w`, `T(cl z_i) = r(cl z_i) • w = 2 • h₁h₄`):
| `i` | `z_i` | sheets over `η_{S_i}`: `Σ_c [κ(c):k] = ∫_{S_i} c₂(E)` | `cl(nativeOperator p z_i) = T(cl z_i)` | `q i (image)` |
|---|---|---|---|---|
| 1 | `h₁h₄` | `⟨h₁h₄ · c₂(E)⟩ = 2·⟨h₁h₄ h₂h₃⟩ = 2` → one group of sheets, total right weight `2` | `2 h₁h₄` | `2 q₁(h₁h₄)` |
| 2 | `h₁h₂` | `⟨h₁h₂ · c₂(E)⟩ = 2·⟨h₁h₂ h₃h₄⟩ = 2` | `2 h₁h₄` | `2 q₂(h₁h₄)` |
| 3 | `h₁h₃` | `⟨h₁h₃ · c₂(E)⟩ = 2·⟨h₁h₃ h₂h₄⟩ = 2` | `2 h₁h₄` | `2 q₃(h₁h₄)` |
(Each line's total `2` is distributed over the sheets above the dominating `c`'s as positive integers `[F_{c,i}:F]` summing to `2`; the distribution depends on the
general sections, the SUM does not — usc "the coefficient of [P] … is ∫_X cl(W)c_m(E)".) Cancellations: NONE — every sheet weight is `≥ 1`, every image point is the same `η_Z`,
and no negative sign occurs in a single carrier. Hence
    S(R) = Σ i, q i (cl (K.nativeOperator p z_i)) = 2·q₁(h₁h₄) + 2·q₂(h₁h₄) + 2·q₃(h₁h₄) = 2 · (q₁ + q₂ + q₃)(h₁h₄).
The occurring `q` (brief: `B = Σ i, q i y • z i`, `cl B ∉ ℚ • y`): `cl B = q₁(y) h₁h₄ + q₂(y) h₁h₂ + q₃(y) h₁h₃` lies outside `ℚ h₁h₂` iff `(q₁(y), q₃(y)) ≠ (0,0)`.
* Detected: `q^✓` := `q₁ = h₁h₂* + h₁h₄*` (dual basis), `q₂ = q₃ = 0`. Then `q₁(y) = 1` ⇒ `cl B = h₁h₄ ∉ ℚ y` (occurring) and `S(R) = 2·(1 + 0 + 0) = 2 ≠ 0`.
* Occurring but NOT detected by this `R`: `q^✗` := `q₁ = h₁h₂*`, `q₂ = q₃ = 0`: `cl B = h₁h₄ ∉ ℚ y`, `S(R) = 2·q₁(h₁h₄) = 0`.

Fully explicit sheet count on a smaller fixture (PROVED-PAPER): `X = P¹×P¹`, `p = 1`, `E = O(1,1)^{⊕2}`, `P = P¹`, `k = 1`, `N = binom(2,1)·1 = 2`; `D = {det = 0}`, `det` a `(2,2,2)` form
on `X×P¹`; `Z` = diagonal, `w = H+V`. For a curve `W` of class `αH+βV`: `∫_W c₁(E) = (αH+βV)(2H+2V) = 2α+2β`. If `δ|_W` (`δ` = the discriminant of `det(x,·)`) is not a square in `κ(W)`,
`D_x` is ONE point `c` with `[κ(c):κ(x)] = 2`; if it is a square, TWO points `c_±` of degree `1`; in both cases `Σ_c [κ(c):k] = deg(t_c|_W)·[κ(c):κ(x)] = 2α+2β` (the
projection `W → P¹`, `(a,b) ↦ t_c`, has degree `α+β`). Sheets above each `c`: `Spec(κ(c) ⊗_{ℂ(t)} ℂ(z))`; weights positive, sum `2α+2β`. E.g. `W = Δ` (`α=β=1`): `nativePointImage = 4 • at η_Δ`; `W` a
`(1,2)` curve: `6 • at η_Δ`; a contracted/non-dominating `c` would contribute `0`. Again no cancellation.

### 4. For which `q` is `S(R) ≠ 0`? (Task 4)
For ONE carrier `R = (K, r ⊗ w, h)` of DOT's shape: `S(R) = Σ i q i (ρ_i • w)` with `ρ_i := ⟨cl z_i, c_m(E)⟩`, so
    S(R) = ( Σ i ρ_i q_i ) (w).   (PROVED-PAPER: pure linear algebra.)
* If some `ρ_i ≠ 0` (true for `E = O(1,1,1,1)^{⊕2}`: `ρ = (2,2,2)`) and `w ≠ 0`, then `q ↦ Σ ρ_i q_i` is a SURJECTIVE linear map `Q := (E*)³ → E*`, and `{φ : φ(w) = 0}` is a hyperplane in `E*`;
  its preimage `{q : S(R) = 0}` is a HYPERPLANE in `Q` (codimension 1). Hence `S(R) ≠ 0` for a dense Zariski-open set of `q`: a generic `q` is detected, and the detected set is
  exactly `{q : (q₁+q₂+q₃)(h₁h₄) ≠ 0}` in our instance (in general `{q : (Σ ρ_i q_i)(w) ≠ 0}`).
* The zero set is NOT everything (`ρ ≠ 0`), and it is never smaller than a hyperplane for a single carrier. A WORD of such carriers gives `S = Σ_i q_i(u_i)` with
  `u_i := T(cl z_i)` fixed vectors, still linear in each `q_i`; it is identically `0` only if all `u_i = 0` (e.g. the zero word), otherwise again a hyperplane.
* OBSTRUCTED (witness `q^✗`): no single `R` — carrier or word — detects EVERY occurring `q`. Proof: `S(R) = Σ_i q_i(u_i)` is linear in `q`; if `(u_i) ≠ 0`, `ker S` is a hyperplane
  `H ⊂ Q`, while the occurring set is `Q \ V` with `V = {q : q₁(y) = q₃(y) = 0}` of codimension `2`; `dim H = dim Q − 1 > dim V`, so `H ⊄ V`, so `H` meets the occurring set. If `(u_i) = 0`, `S ≡ 0`.
* Positive half: every occurring `q` on `(P¹)⁴` IS detected by SOME carrier of DOT's shape. For `q ≠ 0` pick `i` with `q_i ≠ 0` and a coordinate surface `h_j h_k` (`≅ P¹×P¹`, finite `g` onto a conic)
  with `q_i(h_j h_k) ≠ 0`; take `Z` = that surface (`≅ P¹×P¹`, finite onto `P²` as above) and `E` with `c₂(E) = h₂h₃`, namely `O(0,1,0,0) ⊕ O(0,0,1,0)`
  (`c₂(L⊕L') = c₁(L)c₁(L')`; globally generated, rank 2), which gives `ρ = (1,0,0)` on the bank — or permute the factors to get `ρ = e_i` — so `S = q_i(w) ≠ 0`.
  (The `ρ` range over all of `ℚ³` because the three bank classes are linearly independent and `c_m(E)` of globally generated `E` spans `A_m` over `ℚ`, usc §3.) But the carrier depends on `q`
  (through `Z` and `E`): the choice is made AFTER seeing `q`, which is legitimate for "for the GIVEN `q`" but means one fixed `R` cannot serve all `q`.
* Consistency with the brief's heuristic: with `w = y` (target `Z` the support of `c`) the scalar is `Σ_i ρ_i q_i(y)`, the coefficient of `T(cl B)` for `T = r ⊗ y`; a zero scalar
  there really means `T(cl B) = 0`, e.g. `q₁(y) = 1, q₃(y) = −1` with `ρ = (1,0,1)` — that letter kills `B`, another letter is needed.

## Lean file
None (read-only assignment; no Lean written).

## What remains (exact statement, every quantifier)
1. (REDUCED, the exact missing input on a general `X`) For every `V` with `V.X` smooth projective of dimension `n`, every `p`, every globally generated `E` of rank `r ≥ n−p` on `V.X`, every integral
   `Z ⊂ V.X` of dimension `n−p` with a finite surjective `g : Z → P^{n−p}`, and some `k`: a term `K : FiniteClosedCorrespondence V` whose `carrier` is `D ×_P Z`, together with
   `h : K.RealizesAmbientOnPoints (H := H) (p := p) ((⟨· · c_m(E), [X]⟩).smulRight (H.cycleClass p (codimensionPointCycle V.X p η_Z)))`. Nothing of this exists in owner Lean
   (`D`, `Z`, `g`, `K` are all ASSUMED; the D-fold gives no point licence). In particular on an ABSTRACT `V.X` no `R` with a computed nonzero `S(R)` can be produced.
2. (REDUCED, G8) `∀ x : CodimensionPoint V.X p, H.cycleClass p (codimensionPointCycle V.X p x) = [closure of x]` for the owner's free `cycleClass`; and
   `K.nativeOperator p (codimensionPointCycle V.X p x) = K.nativePointImage p x` (LEAN-UNCHECKED: follows from the definition at Operator:113-120 through `compactCyclePresentationLinearEquiv`, lemma name not located).
3. (REDUCED, G6) the equality of the owner's set-theoretic `residueDegree` weights with the sheet weights `[F_{c,i}:F]` above, which requires reduced fibres of `K → X` at the genuine points
   (usc's "There is no left length missing" is a paper statement; for non-reduced fibres the owner's definition records NO length).
4. (PROVED-PAPER) On `X = (P¹)⁴`, `p = 2`, for the W8 bank and `y = h₁h₂`: the carrier `(E = O(1,1,1,1)^{⊕2}, Z = {pt}×P¹×P¹×{pt})` has `S = 2·(q₁+q₂+q₃)(h₁h₄)`, nonzero exactly off a hyperplane;
   `q^✓` is detected (`S = 2`), `q^✗` is not; every occurring `q` is detected by some carrier of this shape, none by all.
