# W27 cross-audit — "Acquire a coherent nonerasable global node bank" (D.27)

Independent cross-audit by GLM worker 27 (universal-construction). Date 2027-01-01. Branch `glm53/universal-gst-word`
(head 136ef5b9). Inputs: DOT `research/proof-assembly/gst-auto-runs/2027-01-01-0823-ist.md` §2, §6, §7; DOT
`2027-01-01-1023-ist.md` §4; session-037 `W27-node-bank.md`; `GLMProposed/GLMS37W27.lean`; `session-037/SLICES.md:259-267`.
Read-only; no lake/lean; arithmetic by `python3 -I` (labelled CHECK, not a proof).
Labels: OWNER (file:line), GLM-PROPOSED (Lean, unchecked), GLM-INFERENCE (paper argument), CHECK (python), OPEN.

## 1. Target statement (BRIEF F1 shape)
`∀ V : SmoothProjectiveComplexScheme` (GSTProjectiveOverC.lean:75)`, ∀ H : HodgeBigradedBettiData V`
(GSTGeometricRealizationStage2G.lean:126)`, ∀ p : ℕ, ∀ α ∈ rationalHodgeSubspace (H.hodgeBigrading p)`
(GSTGeometricRealizationStage2G.lean:103)`, ∀ q : RationalSingularCohomology H.analytification (2*p) →ₗ[ℚ] ℚ`
(GSTGeometricRealizationStage2F.lean:96, abbrev) with `q α ≠ 0, ∃ Z : codimensionCycles V.X p`
(GSTGeometricRealizationStage2D.lean:42) with `q (H.cycleClass p Z) ≠ 0`, equivalently `ChartHodgeStatement V H p`
(GSTStratificationGate.lean:115). D.27 asks for a bank `A : Fin n → CH^p(X)` of genuine cycle classes, independent of `q`,
such that every `q` with `q α ≠ 0` reads some component — and for the bank to be *coherent* (uniform residue) and
*nonerasable* (not killed by DOT §2's erasure).

## 2. (a) What the parallel session claims, and owner-name verification
Main theorem of `session-037/W27-node-bank.md` (lines 7-14): "The node-bank 'transfer' is a linear-algebra
contrapositive … the only nonerasable source DOT exhibits on arbitrary `X`, the determinant/nodal carrier, has class a
scalar multiple of the ample power and is blind to every detector that kills `H^p`; no coherent nonerasable bank with a
q-visible component on arbitrary `X` is constructed." Label `REDUCED` + `HODGE-STRENGTH` (:13-14). Its surviving
statement (:121-123) is exactly §1 above. Owner names cited, each verified in the working tree:

| name cited (session line) | found at | status |
|---|---|---|
| `ample_carrier_blind` (:26, `GLMS37W09.lean:53-57`) | `GLMProposed/GLMS37W09.lean:54` | present (GLM module, unchecked) |
| `exists_native_cycle_constructive` (:81-82) | `GSTClassicalHodgeRangeLiftedSpectralOperator.lean:509` | present |
| `constructive_hodge_of_local_cyclic_realizations` (:83) | same file `:535` | present |
| `cycleClassRangeSection` (:85) | same file `:56` (`noncomputable def`) | present |
| `every_hodge_class_has_native_cycle` (:87-88) | `GSTClassicalHodgeAlgebraicArsenalSaturation.lean:84` | present (same name also at `…FullLimitlessCrown.lean:277`, `…NativePointSeedSaturation.lean:107`) |
| `AlgebraicArsenalSeed`, field `orbit_algebraic` (:88-89) | same file `:46`, `:53` | present |
| `arsenalOrbitSpan_eq_top` (:90) | `GSTClassicalHodgeArsenalOrbitSaturation.lean:83` | present |
| `bigradedBettiHodge_of_universalTwoSlot` (:93-94) | `GSTClassicalHodgeUniversalTwoSlotSaturation.lean:97`; `UniversalTwoSlotInvariant` def `:43` | present |
| `LocalCyclicRealization` (:82) | `GSTClassicalHodgeLocalCyclicCriterion.lean:124` (structure) | present |
| DOT quotes `:67 :69 :71 :73` | `2027-01-01-1023-ist.md` lines 67, 69, 71, 73 (each quoted substring found on the stated line) | verbatim |

Audit of the claims: the ℤ-skeleton (`a − b = a' − b' ↔ ∃ k, …`), the blindness of a scalar-multiple-of-`h` carrier and
the contrapositive transfer are correct abstract linear algebra (GLM-PROPOSED; file audited in §5). The sentence "the
only nonerasable source DOT exhibits … is the determinant/nodal carrier" is INCOMPLETE: DOT `0823:109-119` exhibits a
second, explicit, non-blind source — the double cover of §3 — with nonzero self-intersection and a uniform node bank.
The session's note never mentions it (it audits DOT 1023 §4 only). Its conclusion for the *prescribed* `X` is right and
agrees with DOT's own caveat (`0823:119`, `:125`), but the one-sentence answer should read: no bank on arbitrary `X`;
one explicit coherent bank on a *constructed* double cover.

## 3. (b) Independent re-derivation of DOT's double cover (`0823:111-117`)
OWNER `0823:112-114`: "X: z²=a²+Σ_(i=1)^p f_i g_i, deg a=b, deg f_i=d_i, deg g_i=2b−d_i … Actual W={f_i=0} smooth p-fold,
Z_±={f_i=0,z=±a} genuine smooth graph cycles in this X. Δ=[Z+]−[Z−] is primitive … And Δ²=2(−1)^p deg_H(Y) ∏_i d_i(2b−d_i) ≠0."
Setup (GLM-INFERENCE): `Y` smooth projective of dimension `2p`, very ample `H`, `π : X → Y` the double cover
`X = Spec(O_Y ⊕ O_Y(−b))` branched on `B = {a² + Σ f_i g_i = 0} ∈ |2bH|`; `dim X = 2p`; `H_X := π*H`.
* Graph cycles. On `W = {f_1 = … = f_p = 0}` (smooth, `[W] = ∏d_i·H^p`, `∫_W H^p = deg Y·∏d_i`) we have `z² = a²`, so
  `π^{-1}(W) = Z_+ ⊔ Z_-` with `Z_± = {f = 0, z = ±a} ≅ W` smooth, and `[Z_+] + [Z_-] = π*[W] = (∏d_i)H_X^p`.
* Primitivity. `a|_{Z_+}` and `a|_{Z_-}` are sections of `O(b)|_W` with the SAME zero subscheme `R = {f = 0, a = 0}`
  (on both sheets `a = 0 ⇔ z = 0`). Hence `bH·[Z_±] = [R]` as cycles on `X` and `bH·Δ = 0` (DOT `:113`). Cross-check
  p=1 by adjunction: `Z_+|_{Z_+} = (d_1 − b)H|_W` while `H·Z_+ = d_1·deg Y` on both sheets — equal.
* Normal sequence (DOT `:115`). In `M = Y × A¹` (local trivialisation of `O(b)`), `Z_+ = V(f_1,…,f_p, z − a)` is a
  codim-`(p+1)` complete intersection and `X = V(z² − a² − Σf_ig_i) ⊂ M`, so
  `0 → N_{Z_+/X} → ⊕O(d_i) ⊕ O(b) → O(2b) → 0`, the map `(s_1,…,s_p,u) ↦ −Σ s_i g_i + 2a·u`, surjective off the
  common zero of `(g_1,…,g_p,a)` on `W` (empty for generic sections). Hence `c(N) = (1+bt)∏(1+d_i t)/(1+2bt)`.
* Top Chern coefficient. `(1+bt)/(1+2bt) = ½ + ½/(1+2bt)`, so
  `[t^p] c(N) = ½∏d_i + ½·Σ_k e_{p−k}(d)(−2b)^k = ½∏d_i + ½∏(d_i − 2b)` (DOT `:115`). CHECK: symbolic expansion of the
  numerator times `Σ(−2b)^k t^k` over exponent-tuple polynomials in `(b, d_1..d_p)`: identity holds for p = 1, 2, 3.
* Self-intersection. `Z_+² = ∫_W [t^p]c(N) = deg Y·∏d_i·(½∏d_i + ½∏(d_i−2b))`; `Z_-² = Z_+²` (deck involution);
  `(Z_+ + Z_-)² = (∏d_i)²·H_X^{2p} = 2(∏d_i)²·deg Y`; therefore `Δ² = 4Z_+² − 2(∏d_i)²deg Y = 2(−1)^p deg Y ∏d_i(2b−d_i)`.
  CHECK: symbolic identity true for p = 1, 2, 3; numerics `(b, d) = (2,[1]): Δ² = −6`, `(2,[1,1]): 18`, `(2,[1,1,1]): −54`.
* Nodes of `D = π^{-1}({f_1 = 0}) ∈ |d_1 H_X|` (DOT `:117`). `D → Y_1 = {f_1=0}` is a double cover branched on
  `B ∩ Y_1`; it is singular where `2a·da + Σ_{i≥2}(g_i df_i + f_i dg_i) ≡ 0` mod `df_1`, i.e. (generic jets) at
  `S = {f_1 = … = f_p = 0, a = 0, g_2 = … = g_p = 0}`. Local model at `s ∈ S` (`g_1(s) ≠ 0`): on `X`,
  `f_1 g_1 = z² − a² − Σ_{i≥2} f_i g_i`, so `D` is the quadric cone `z² − a² − Σ_{i≥2} f_i g_i = 0` in the `2p`
  coordinates `(z, a, f_2..f_p, g_2..g_p)` — an ordinary double point (DOT `:117`).
* Node count. `S` is cut on `Y` by `p + 1 + (p−1) = 2p` equations of degrees `d_1..d_p, b, (2b−d_2)..(2b−d_p)`:
  `N = deg Y · b · ∏_i d_i · ∏_{i≥2}(2b − d_i)` (DOT `:117`). CHECK: equation count = 2p and product verified for
  p = 1, 2, 3; p = 1 gives `N = b·d_1·deg Y` = number of branch points of `D → W`.

All numbers match DOT `0823:114-115, 117`. The session's note contains no arithmetic to compare with.

## 4. (c) "Coherent", "nonerasable", the blow-up coefficient, and which `X`
Meaning in DOT's note. OWNER `0823:117-119`: "Both graph primes contact EVERY node mult1, opposite rulings (tangent
p-planes share p−1 vector dims). On blowup of X at S, π*Δ=[Z̃+]−[Z̃−] because equal exceptional pullback correction. Strict
D' class d1H−2E smooth; … bH([Z̃+]−[Z̃−])=Σ(A_i−B_i). Actual excess/divisor restriction yields ν*Δ=(d1/b−2)
Σ_i j_{i*}([A_i]−[B_i]). Every coefficient same nonzero, q on Z̃+ evaluates (d1/b−2)(−1)^(p−1)N=Δ²/2 exactly. … a genuinely
coupled nonambient extra-node bank with explicit actual global detector and nonerasable support, not hypothesized residue."
`0823:125`: "the special genuine double-cover bank pays the coherent residue exactly but must NOT be substituted for the
universal target."
* *Coherent* = the residue of `Δ` on the resolution is the SAME nonzero multiple `(d_1/b − 2)` of the ruling difference
  `[A_i] − [B_i]` on EVERY node `s_i` (no signed cancellation, "not independent local odd nodes", `:125`); it vanishes iff `d_1 = 2b`.
* *Nonerasable* = `Δ` is primitive (`bH·Δ = 0`) but `Δ² ≠ 0`, so `Δ` is not an ambient multiple of `H^p`, is read by no
  detector killing `H^p`, and cannot be removed by DOT §2's half-degree/strict erasure (`:27-31`), which produces classes
  with zero residue on every remaining node; here the residue is nonzero on all `N` nodes.
* *Explicit detector*: `q := ⟨Δ, ·⟩`; `q(Δ) = Δ² ≠ 0` certifies `Δ ≠ 0` in `CH^p(X)_ℚ` by self-intersection, not by an
  independent residual Hodge direction (DOT: "No artificial q assigned: q=Δ read verified", `:115`).

My excess-intersection computation (GLM-INFERENCE; `ν : X̃ → X` blow-up of `S`, `E_i ≅ P(T_{s_i}X) = P^{2p−1}`,
`Q_i = D̃ ∩ E_i = {q = 0} ≅ Q^{2p−2}`, `D̃ = d_1H̃ − 2ΣE_i` smooth strict transform):
1. `Z_±` are smooth through `s_i` with multiplicity 1, so the exceptional corrections of `ν*[Z_+]` and `ν*[Z_-]` coincide;
   hence `ν*Δ = [Z̃_+] − [Z̃_-]` in `CH^p(X̃)`.
2. `L_± := Z̃_± ∩ E_i = P(T_{s_i}Z_±)` with `T_{s_i}Z_± = ⟨∂_{g_2..g_p}, ∂_a ± ∂_z⟩` — two maximal isotropic `P^{p−1}`'s on
   `Q_i` meeting along `P^{p−2}`; since `p − 2 ≢ p − 1 (mod 2)`, they lie in OPPOSITE rulings (`0823:117` ✓). In the chart
   `w ≠ 0`, `E_i = {z = 0}` and `Z̃_+ = V(f_i/z, 1 − a/z)` with independent differentials: `E_i·[Z̃_±] = [L_±]`, multiplicity 1.
3. `bH̃ = div(a∘ν) = (a=0)' + ΣE_i`; `div(a|_{Z̃_±}) = R̃ + Σ_i[L_±]` with the SAME strict `R̃` on both sheets. Therefore
   `bH̃·([Z̃_+] − [Z̃_-]) = Σ_i ([L_{i,+}] − [L_{i,-}])` as cycles (`0823:117` ✓). NOTE: in `CH_{p−1}(X̃)` this is ZERO
   (`L_{i,+} ~ L_{i,-} = h^p` on `E_i ≅ P^{2p−1}`), as it must be since `bH̃·ν*Δ = ν*(bH·Δ) = 0`.
4. Excess (Fulton 6.2) for `Z̃_± ⊂ D̃`: `D̃·[Z̃_±] = c_1(O(D̃)|_{Z̃_±}) ∩ [Z̃_±] = d_1H̃·[Z̃_±] − 2Σ_i[L_{i,±}]`. Reading step 3
   on `D̃` (where `[L_{i,+}] − [L_{i,-}] =: j_{i*}([A_i] − [B_i])`, `j_i : Q_i → D̃`, is NOT zero — for `p = 2`,
   `D̃·j_{i*}[A_i] = 2[pt_{A_i}]`) gives, in `CH_{p−1}(D̃)_ℚ`,
   `D̃·ν*Δ = (d_1/b)·Σ_i j_{i*}([A_i]−[B_i]) − 2·Σ_i j_{i*}([A_i]−[B_i]) = (d_1/b − 2)·Σ_i j_{i*}([A_i]−[B_i])`.
   Coefficient `(d_1/b − 2)` CONFIRMED. Cross-check p = 1 by curve arithmetic: `D̃ = Z̃_+ ⊔ Z̃_-` (disjoint),
   `Z̃_+² = d_1·(H̃·Z̃_+) − 2N = d_1²·deg Y − 2N`, `ν*Δ·[Z̃_+] = Z̃_+² = deg Y·d_1(d_1 − 2b) = (d_1/b − 2)·N`
   (e.g. `b = 2, d_1 = 1, deg Y = 1`: `N = 2`, `Z̃_+² = −3`, `(1/2 − 2)·2 = −3`; also `(b,d_1) = (3,2)`: `N = 6`,
   `Z̃_+² = −8`, `(2/3 − 2)·6 = −8`). CHECK (symbolic): `b·Δ·Z_+ = (d_1 − 2b)(−1)^{p−1}N` holds for p = 1, 2, 3.
5. `Δ·[Z_+] = Z_+² − Z_+·Z_- = (−1)^p deg Y ∏d_i(2b−d_i) = Δ²/2 = (d_1/b − 2)(−1)^{p−1}N` (`0823:119` ✓). CHECK symbolic
   for p = 1, 2, 3 (`Δ·Z_+ = −3, 9, −27` for `b = 2`, all `d_i = 1`).

Precision defect in DOT `:118`: as written, `ν*Δ ∈ CH^p(X̃)` (dimension `p`) is equated with `Σ_i j_{i*}([A_i]−[B_i])`
(dimension `p − 1`). The identity is true only after the divisor restriction (DOT's "divisor restriction"), i.e. as
`D̃·ν*Δ = (d_1/b − 2)·Σ_i j_{i*}([A_i]−[B_i])` in `CH_{p−1}(D̃)`; pushed to `X̃` both sides are `0`. Consequence for the
§2 "cardinal code" (`:37`): the vectors `v_i = j_{i*}(opposite ruling difference)` are zero in `CH_{p−1}(X̃)` and must be
read in `CH_{p−1}(D̃)` or on the `Q_i`. Not a substantive error; it changes where the code lives.
Which `X`: the bank is on the CONSTRUCTED double cover `X` of an arbitrary base `Y` with a specially chosen branch section
(a square plus `p` products). It is NOT on the BRIEF's original prescribed `X = V.X`. DOT says so (`:119` "constructed
double-cover X is not prescribed arbitrary original X; detects distinguished Δ only, cannot claim universal"; `:125`). The
balanced count `(2p+1)·C(b+2p,2p)/C(2b+2p,2p) → (2p+1)/4^p` (`:119`) — `3/4, 5/16, 7/64` for `p = 1, 2, 3`, all `< 1` —
shows these branches are a proper subfamily of all double covers. What the example PROVES (paper level): a family of
smooth projective `2p`-folds with an algebraic, primitive, numerically non-trivial `p`-cycle whose node bank on `D̃` carries
one uniform nonzero residue, and an explicit self-detector. What it does NOT prove: anything about a prescribed `X`;
acquisition of a cycle for a given Hodge class `α` (the detector is built from the constructed cycle — BRIEF rule 2
"target defined as source image" forbids counting this as an acquisition; the Chern computation only AUTHENTICATES
nonvanishing); the genericity claims (smoothness of `B, W, Z_±`, `g_1 ≠ 0` on `S`, no further nodes) are OWNER paper
assertions, unverified here.

## 5. (d) Audit of `GLMProposed/GLMS37W27.lean` (168 lines, `import Mathlib` only)
* Forbidden tokens: grep for the BRIEF-forbidden proof placeholders (`sorry`, `admit`, `native_decide`), `axiom`,
  `opaque`, `set_option`, `maxHeartbeats`, `implemented_by`: none. No repo
  imports. `#print axioms` for all 12 declarations. Complies with BRIEF rules 1-2 as text; NOT compiled here.
* Mathlib names against `/tmp/mathlib-src/mathlib4-4.33.0-rc2` (repo `lake-manifest.json` pins mathlib4 rev 51e6992e…,
  not mapped here to that source snapshot):
  - found: `Quotient.lift_mk` (Mathlib/Data/Quot.lean:297; explicit `(f) (h) (q)` matches line 77);
    `Submodule.span_le` (Mathlib/LinearAlgebra/Span/Defs.lean:82, `span R s ≤ p ↔ s ⊆ p`); `top_unique`
    (Mathlib/Order/BoundedOrder/Basic.lean:173); `smul_zero` (Mathlib/Algebra/GroupWithZero/Action/Defs.lean:59);
    `Function.Injective` (namespace confirmed, Mathlib/Logic/Basic.lean:1032).
  - NOT declared under the used name: `LinearMap.map_smul` (file lines 102, 110, 119). No theorem or alias of that name
    exists in this Mathlib; the lemma is `LinearMapClass.map_smul` (Mathlib/Algebra/Module/LinearMap/Defs.lean:336).
    `LinearMap.map_sum` (file line 118) is expected to follow the same rename (`LinearMapClass.map_sum`) — not checked.
    The session verified these names only by grep in owner files (:74-77), not against Mathlib. Compile risk; fix is to use
    the `LinearMapClass` names (or the generic `map_smul`/`map_sum`).
  - Lean-core names, not in the Mathlib tree (no toolchain here to grep `Init/Core.lean`): `Quotient.lift`,
    `Quotient.inductionOn` (the `induction … using Quotient.inductionOn with | h x =>` pattern is used in a CI-green
    owner file, GSTGraphV2CausalComponents.lean:77-79), `Quotient.sound`, `Setoid`.
  - `Finset.sum_const_zero`: no explicit declaration found; expected as the `to_additive` image of `Finset.prod_one`
    (integrator to confirm, or replace by `Finset.sum_eq_zero`).
* Statement fidelity vs. the note: (a) `contact_iff` = note §1 ✓; `contactMap` injective on `ℤ×ℤ ⧸ contactSetoid` ✓
  (ℤ-skeleton only — the note says so at :35). (b) `det_nodal_carrier_blind`, `det_nodal_sector_blind` = note §2 ✓
  (abstract `cl W = c•h`, `q h = 0 ⇒ q (cl W) = 0`; the geometric input "W is a complete cut of class `c•h`" is OWNER
  `1023:71`, not in the file). (c) `transfer_honest` = note §3 ✓ with `hlink`, `hread` named as supplied ✓.
  (d) `eq_top_iff_subset_of_span` ✓. Header lines 2 and 31 label everything ABSTRACT-LEAN-UNCHECKED and state that
  nothing constructs a q-visible component on an arbitrary `X` ✓.
* Other risks (unchecked): a global `instance contactSetoid : Setoid (ℤ × ℤ)` may trigger linters or clash with later
  instances. The mathematical content is elementary and correct.

## 6. (e) Verdict and candidate Lean statement
VERDICT: PARTIAL.
* AGREED: the session's abstract laws are correct (GLM-PROPOSED, unchecked); its conclusion "no coherent nonerasable bank
  with q-visible component on arbitrary `X`" is correct and is DOT's own position (`0823:119`, `:125`); every owner name
  and DOT quote it cites is verbatim at the stated line.
* DISAGREED (incompleteness): "the only nonerasable source DOT exhibits on arbitrary X is the determinant/nodal carrier"
  omits DOT's double-cover bank (`0823:109-119`), which is non-blind, coherent, and has an explicit detector — on a
  constructed `X`, not on a prescribed one. The note's one-sentence answer should be amended.
* DOT arithmetic (`0823:114-119`): reproduced independently (CHECK p = 1, 2, 3): Chern coefficient, `Δ²`, `N`,
  `Δ·Z_+ = (d_1/b−2)(−1)^{p−1}N = Δ²/2`, blow-up coefficient `(d_1/b − 2)`. One precision defect (`:118`, codimension;
  the identity lives in `CH_{p−1}(D̃)`).
* Status of D.27: on the prescribed `X` — OPEN / HODGE-STRENGTH (the §1 statement). On the constructed double cover —
  GLM-INFERENCE, paper level, not an acquisition of the BRIEF target.
* Lean file: content faithful; two Mathlib names (`LinearMap.map_smul`, likely `LinearMap.map_sum`) do not exist in the
  audited Mathlib snapshot and need the `LinearMapClass` names before any compile.

Candidate Lean statement for the integrator (Mathlib-only arithmetic; the finite content of DOT `0823:114-115` that is
independent of geometry). Statements only — no proof bodies, no Lean file. `E d k` is the `k`-th elementary symmetric
function as a finite sum; `E d k = 0` for `k > p` automatically (`powersetCard k` of `Fin p` is empty).
```lean
/-- Elementary symmetric function `E d k = Σ_{|S| = k} Π_{i∈S} d i` (`E d 0 = 1`). -/
def E {p : ℕ} (d : Fin p → ℚ) (k : ℕ) : ℚ := ∑ S ∈ Finset.univ.powersetCard k, ∏ i ∈ S, d i

/-- CHECK A (core): expansion of `∏ (d i + x)`. Route: `Finset.prod_add`
(Mathlib/Algebra/BigOperators/Ring/Finset.lean:171), regrouping `powerset` by cardinality. -/
theorem prod_add_expand {p : ℕ} (d : Fin p → ℚ) (x : ℚ) :
    ∑ k ∈ Finset.range (p + 1), E d k * x ^ k = ∏ i, (d i + x)

/-- DOT `0823:115`: `[t^p] (1 + bt) ∏(1 + d_i t)/(1 + 2bt) = ½∏d_i + ½∏(d_i − 2b)`, as the coefficient of `t^p` in
`(1+bt)∏(1+d_i t) · Σ_k (−2b)^k t^k` (coefficient of `t^{p−k}` in `(1+bt)∏(1+d_i t)` is `E (p−k) + b·E (p−k−1)`,
second term absent for `k = p`). Route: CHECK A at `x = −2b` for `p` and `p − 1`, using `b·(−2b)^k = −½(−2b)^{k+1}`. -/
theorem chern_top_double_cover {p : ℕ} (b : ℚ) (d : Fin p → ℚ) :
    ∑ k ∈ Finset.range (p + 1),
        (E d (p - k) + if k < p then b * E d (p - k - 1) else 0) * (-2 * b) ^ k
      = (∏ i, d i) / 2 + (∏ i, (d i - 2 * b)) / 2

/-- DOT `0823:114` per unit `deg Y`: `Δ² = 4·(∏d)·[t^p]c(N) − 2(∏d)² = 2(−1)^p ∏d_i (2b − d_i)`. Route: `ring_nf`
with `∏(2b − d_i) = (−1)^p ∏(d_i − 2b)` (`Finset.prod_neg_distrib` / `Finset.prod_sub`). -/
theorem delta_self_intersection {p : ℕ} (b : ℚ) (d : Fin p → ℚ)
    (hct : ∑ k ∈ Finset.range (p + 1),
        (E d (p - k) + if k < p then b * E d (p - k - 1) else 0) * (-2 * b) ^ k
      = (∏ i, d i) / 2 + (∏ i, (d i - 2 * b)) / 2) :
    4 * (∏ i, d i) * ((∏ i, d i) / 2 + (∏ i, (d i - 2 * b)) / 2) - 2 * (∏ i, d i) ^ 2
      = 2 * (-1 : ℚ) ^ p * (∏ i, d i) * ∏ i, (2 * b - d i)
```
The node count `N = deg Y·b·∏d_i·∏_{i≥2}(2b−d_i)` is Bézout for `2p` equations — a definition, not a theorem.

## Appendix — Checks run (`python3 -I`, CHECK only)
Symbolic multivariate polynomials over `Fraction` with exponent-tuple keys, p = 1, 2, 3: Chern-top identity `True`;
`Δ² = 2(−1)^p ∏d(2b−d)` `True`; `Δ·Z_+ = Δ²/2` `True`; `b·Δ·Z_+ = (d_1 − 2b)(−1)^{p−1}N` `True`; node equations `2p`.
Numeric table `(b, d) → Z_+², Z_+·Z_−, Δ², N, Δ·Z_+`: `(2,[1]) → −1, 2, −6, 2, −3`; `(2,[1,1]) → 5, −4, 18, 6, 9`;
`(2,[1,1,1]) → −13, 14, −54, 18, −27`. Hand arithmetic (p = 1 blow-up): `b·(d_1² − 2bd_1) = (d_1 − 2b)·b·d_1`.
