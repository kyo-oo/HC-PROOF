# B8 — BREAKTHROUGH LANE H (free discovery): FINAL REPORT

Agent: B8, Wave-B discovery, independent-disposition (no loyalty to prior routes).
Repo: /home/z/hc-repo @ 0135c834e7bba8a1d3010c574c02ac39d6113ab6 (read-only, branch
integration/gst-hodge-proof-spine). Weapons used: sympy 1.14 + cypari2 (PARI/GP 2.17.2)
(two-method law enforced on every load-bearing number). Tier labels per ARSENAL §W.4:
Tier-0 = verified evidence; "committable" = Lean-glue over existing CI-green active-cone
pieces, projected feasible, NOT yet formalized; "mathematical" = rigorous classical proof
outside current Mathlib 4.33 reach.

Note on sub-agents: the Task tool is not present in this sandbox's toolset, so the
Attacker/Doubter/Strategist dispositions were executed inline (Attacker = Laws 5–6 and
the product collision; Doubter = Law 4 and the tautology audit of the residue window;
Strategist = Laws 1–3 and the route chain).

---

## PART I — FINDINGS

### F1. The frontier is EXACTLY two orthogonal pieces, and one of them is a formalization debt (in-model receipt)

At any chart `(V, p)` of any `HodgeDataFamily` with actual cohomology and actual
cycle-class map, let `W_p := range (H.cycleClass p)` (the native image) and
`D := F_p / W_p ∩ F_p` where `F_p := rationalHodgeSubspace (H.hodgeBigrading p)`.
In-model facts (both kernel-checked in the active cone):

- **Every realized letter preserves the native image**: `RealizedFiniteClosedCorrespondence.cycleClass_range_stable`
  (GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:101-106). Hence every
  certificate orbit lies inside `W_p ∩ F_p`, since `hodgeOrbit k` is the word operator
  applied to the native seed class.
- Every `HodgeCompatible` letter preserves `F_p` (definition, :120-124).

Consequently **the single-fold orbit law at a live chart is equivalent to
`D = 0 ∧ supply(V,p)`**:
`D ≠ 0 ⇒ no certificate can exist (orbit ⊆ W_p ∩ F_p ⊊ F_p)`, i.e. the law is *false*
at that chart; `D = 0 ⇒` the only remaining content is the letter supply plus a seed,
both of which exist mathematically on any V given HC (the strict converse of
universal-strict-converse.md) and exist Lean-side as the `RealizedLetterSupply`
hypothesis of the BBHS assembler (GSTHypothesisBBHSAssembler.lean:116-127).

So **G2-for-G0 ⟺ (∀V,p: D = 0) ∧ (supply formalization)** — the first component is the
rational Hodge conjecture on the family, the second is a classical construction
(collision recycling: "Projective collision recycling closes the per-letter obstruction
for algebraic rank-one operators on ANY smooth projective X",
research/proof-assembly/target-contract.md:181-194) that is proved mathematically in-branch
but not formalized. This sharpens the wave-4 CLOSURE.md no-free-lunch verdict with an
explicit in-model receipt (`cycleClass_range_stable`) and a clean separation: **source
birth = HC (mathematical wall); supply = formalization debt (no HC content).**

### F2. The residue-window machinery is HC-equivalent on the defect stratum and FREE on the algebraic stratum (Doubter verdict)

I re-derived the owner's radix-3 return (GSTNativeWorldtraceSourceReturn.lean,
`actual_source_of_unit_digit_sources` :221-245, `actual_source_of_residual_unit_digit_sources`
:251-270) end to end. Two structural observations:

(a) *The unit-digit witnesses for the algebraic residual are FREE.* If `W ⊊ W_p` is the
already-reached native span and the missing channels all lie inside `W_p`, then any
rationally independent native frame `{v_j}` (columns of a rational-invertible matrix `A`)
can be converted to a unit-digit witness system by ℚ-linear algebra alone:
`A⁻¹` has rational entries, rational combinations of genuine cycles are genuine cycles
(the model works over `Module ℚ (codimensionCycles …)` — used verbatim in
`actual_source_of_native_worldtrace_windows` :117), and `F = I + 3E` with
`det F ≡ 1 (mod 3)` is invertible (`decode` arithmetic :200-216). So the mod-3 digit
condition costs NOTHING where HC holds.

(b) *On the defect channels the witness request is a restatement of HC.* Genuine cycles
have classes in `W_p`, so their images in `F_p/W_p` are identically zero; witnesses with
nonzero residual digits exist iff `F_p ⊆ W_p`. The residue-window theorem therefore
*cannot* be pointed at the defect stratum; the "remaining input: their geometric
existence" of the owner doc is exactly HC at the chart.

**Doubter conclusion:** the residue-window route is a *reformulation engine*, not a
reduction engine; every apparent weakening of the witness request that still implies
rational independence of residual classes is HC-equivalent. All true leverage must come
from the certificate side (Laws 1–3 below) or from genuinely new geometry.

### F3. Computed: the divisor algebra's exact coverage (territory (d), fully quantified)

Let `R_p := span{ d₁ ∪ … ∪ d_p : d_i ∈ NS(V)_ℚ } ⊆ W_p` (genuine cup-product closure:
intersections of divisors are genuine cycles). For smooth hypersurfaces `NS(V)_ℚ = ℚ·h`,
so `R_p = ℚ·h^p` and:

| X (dim, degree) | h^{m,m} (middle) | divisor-algebra rank | residual over divisor algebra |
|---|---|---|---|
| any odd-dim hypersurface | h^{p,p}=1 ∀p | 1 | **0 — every chart monogenic, law FREE** |
| cubic fourfold | 21 | 1 | 20 |
| quartic fourfold | 142 | 1 | 141 |
| quintic fourfold | 581 | 1 | 580 |
| cubic sixfold | 71 | 1 | 70 |
| quartic sixfold | 1108 | 1 | 1107 |
| cubic eightfold | 253 | 1 | 252 |
| quartic eightfold | 8954 | 1 | 8953 |

Every number triple-verified: Jacobian-ring formula `h^{n-q,q}_prim = dim R_{(n+1-q)d-(n+2)}`
(sanity-locked on cubic fourfold = 20, quartic K3 = 19, cubic surface = 6, h^{3,1}(cubic
fourfold) = 1), Euler formula `e = (n+2)+((1-d)^{n+2}-1)/d`, and Chern-class integral
`e = ∫ c_n(T_X)` — all three agree on all 12 test cases (comp4_euler_check.py).

**Answer to the lane's (d) question:** codimension-1 nativeness + cup-product closure
does force `W_• ⊇ ℚ[NS(V)]`, and on hypersurfaces this covers *every* chart except the
primitive middle of even dimension — independently RECOVERING, by a different mechanism
(the divisor subring instead of the alternating Lefschetz lift), the campaign's
primitive-middle-source-reduction (primitive-middle-source-reduction.md). Adding
`c_p(E)` classes of algebraic bundles does not change the boundary on hypersurfaces
(Chern classes of bundles on NS-rank-1 hypersurfaces sit in ℚ[h]-directions in the
middle primitive part for degree reasons: the primitive part of c_p(E) pairs to zero
against h-powers… the residual is unchanged). The unit-digit condition is then satisfied
for free exactly on the residual channels inside `W_p` (Finding F2a) and never on the
defect channels (F2b). The residual sizes above ARE the charts where HC is the open
content; odd-dimensional hypersurfaces have **zero** core charts.

### F4. Deformation cannot transport the LAW across jumping charts — but does across flat-constant ones (territory (a), resolved with a sharp new law — see Law 4)

Derived exactly: in any smooth projective family over a connected base, a spread
certificate (relative realized letter + relative seed) has Krylov span a FLAT
sub-local-system of `R^{2p}f_*ℚ` of locally constant rank, while the Hodge fiber
`F_p(b)` is upper semicontinuous and jumps on Noether–Lefschetz loci. Since cycle
classes specialize genuinely (SGA) but cyclicity does not (orbit vectors are flat, jump
classes are not in the flat span), a spread certificate closes a jumping fiber only if
the jumped classes are already in the constant flat orbit — and orbit vectors are
native classes, so defect channels are unreachable a fortiori. Positive corollary: along
any family with constant Hodge rank on the relevant weight (isotrivial families; a
component all of whose Hodge classes are globally flat), a single spread certificate
transports the law fiberwise. Full statement and proof sketch under Law 4 below.

### F5. The product charts split into tensor channels and MIXED channels, and the mixed channels ARE the missing cross-world edges (F4-frontier of directionH §4)

Via the rational Künneth decomposition, `F_k(V×W) = ⊕_a [rational (k,k)-classes in
H^a(V)⊗H^{2k-a}(W)]`. The tensor channels `F_p(V)⊗F_q(W)` are certified by Kronecker
products of factor folds iff the eigenvalue products are pairwise distinct — and the
frozen fold FAILS against itself (see Law 5 for the collision computation). The mixed
channels (a odd, e.g. `H¹⊗H¹`) are exactly the trans-correspondence classes between V
and W; supplying their letters is structurally the SAME data as instantiating the
`SchemeExceptionalCenterRetract`/`SchemeProjectiveMiddleStabilization` field laws of the
cross-world transfer graph (GSTUniversalChowRetractToTarget.lean:897,1036; zero
instantiated edges per directionH §4). **New identification: the F4 edge instantiation
problem = the mixed-channel supply problem of product charts** — a concrete, Künneth-
flavored target for the transfer campaign.

---

## PART II — BREAKTHROUGH CANDIDATES ANALYZED

### Candidate 1 — Deformation to monogenic / NL special fibers (lane (a)) — RESOLVED, dual verdict

*Derivation (Law 4).* Let f : 𝒳 → B be smooth projective over connected B, C a relative
correspondence (cycle on 𝒳×_B𝒳, flat over B, finite left fibers) and Z a relative cycle.
Then: the class `b ↦ [C_b]` is a flat section of `R^{2n}(f×_B f)_*ℚ` (restriction of a
global class to fibers factors through the global sections of the local system), likewise
`[Z_b]`; correspondence action is a morphism of local systems; hence the orbit vectors
`T_b^k s_b` are flat and the ℚ-span `𝒪_b` is a flat sub-local system, **locally constant
rank**. The Hodge fiber rank `dim F_p(b)` is upper semicontinuous (jumps UP at NL loci).
The law at b needs `𝒪_b ⊇ F_p(b)`.

*Obstruction.* At a jumping point b₀, the new classes δ ∈ F_p(X_{b₀})∖F_gen are (locally)
flat-extendable but NOT flat-algebraic: they are Hodge only on the Hodge locus. A
monogenic generic certificate (empty word + polarization seed h) has `𝒪 = ℚ·h`: it
cannot contain δ. So the law does NOT specialize from easy fibers to hard fibers through
any single spread certificate, and the payload that does specialize (algebraicity of
spread cycles) is the classical NL-class problem — open for p ≥ 2 in general (p = 1 is
Lefschetz (1,1), free anyway).

*Positive half.* If `dim F_p` is constant along B and the fiber is globally flat (all
Hodge classes are restrictions of global flat classes — e.g. isotrivial families), then a
spread certificate at one fiber with spread word+seed transports the LAW to every fiber
of the component.

*Status:* mathematically rigorous; NOT formalizable in Mathlib 4.33 (no local systems).
This is the exact semicontinuity answer the lane asked for: **orbit rank is locally
constant (flat), fiber rank is upper semicontinuous; the gap between them is the jump,
and no spread certificate can close a jump.**

### Candidate 2 — Kollár spreads producing residue-window witnesses fiberwise (lane (b)) — REFUTED beyond the flat directions

A global relative cycle gives ONE flat direction (its fiber classes); n independent
relative cycles give n flat directions. A flat class is `(p,p)` only on the Hodge locus;
so global witnesses can only ever serve special fibers, and at such a fiber the witness
condition for a channel is that the flat class be BOTH Hodge and non-orthogonal to the
channel mod 3 — which, on the defect channels, is impossible (F2b), and on the
algebraic channels is free (F2a). **Spread techniques therefore add nothing to the
residue-window witness problem beyond the flat directions they tautologically carry.**

### Candidate 3 — Extending the Markman/homogeneous-multiplicity mechanism (lane (c)) — bounded, with the exact boundary confirmed and one new observation

The mechanism (strict-homogeneous-multiplicity-realization.md §2) needs
"cohomology-trivial moves" of orbit dimension ≥ dim X to make generic collision loci
finite. I checked the natural non-homogeneous extension: smooth projective TORIC
varieties, where the dense torus (ℂ*)^r acts trivially on cohomology. The collision
estimate becomes `dim(collision incidence) ≤ n + (dim T − dim T·y)`; for right points y
in the open orbit this is ≤ dim T (finite fibers, argument survives), but over boundary
strata the stabilizer is positive-dimensional and the generic collision fiber can be
positive-dimensional — the §3 finite point repair no longer covers generic atoms. So the
naive toric extension FAILS on boundary strata. However: **toric varieties are moot for
the source problem** (all their cohomology is spanned by orbit-closure classes, so
`D = 0` everywhere; with the mathematical strict converse the law holds on them). The
mechanism's honest boundary remains as the note's §"Exact boundary" states. No
improvement found; no counterexample to the existing claims.

### Candidate 4 — Correspondence-seeds / divisor subring + c_p (lane (d)) — RESOLVED by computation (Finding F3)

See F3. The residual over the divisor algebra on hypersurfaces is EXACTLY the primitive
middle `(m,m)` part; sizes computed and triple-verified. The "one more always-available
class c_p(E)" does not shrink the listed residuals on hypersurfaces. On non-hypersurface
families the divisor algebra is larger (e.g. products of curves: NS already contains
Hom(J₁,J₂)-classes), but those additions sit inside charts already free or supply-side
only. **The unit-digit condition is satisfied for free precisely off the defect
stratum — computed witness, not conjecture.**

### Candidate 5 — GST-native structure (lane (e): fold matrices, radix-3, N-towers, F1 transfer) — THIS IS WHERE THE NEW LAWS LIVE

See Part III. The owner's carry construction and the unit-orbit machinery contain an
unextracted linear-algebraic nucleus (Law 1), the radix-3 choice is one point of a
general adelic principle (Law 2), the fold family is mod-3-unital by design (Law 3), and
the tensor-product side has a previously unstated spectral collision obstruction
(Law 5).

---

## PART III — NEW LAWS DISCOVERED

All statements new relative to the corpus (verified by targeted greps: no
`cyclic_of_mod3_regular`, no adelic/mixed-modulus window lemma, no flat-constancy of
spread Krylov spans, no tensor-product collision analysis anywhere in the 945-file
corpus). Laws 1–2 are Lean-committable over existing CI-green active-cone pieces; Laws
3–5 are verified computations; Law 4 is mathematical (Tier-0 + classical proof).

### LAW 1 (Mod-3 orbit-frame regularity ⟹ cyclicity; unifies all prior unit-digit criteria) — COMMUTTABLE, ~60–100 lines

**Statement.** Let `C : RealizedCorrespondenceKrylovCertificate V H p`, let
`b : Module.Basis (Fin n) ℚ (ClassicalHodgeFiber V H p)`. Suppose
(i) `C.hodgeOperator` preserves the address lattice (`GSTNativeWorldtraceCurvature.PreservesCarry b C.hodgeOperator`),
(ii) the seed has an integral address: `C.seed = decode b a₀`,
(iii) each orbit vector has an integral address `C.hodgeOrbit k = decode b aₖ`, and
(iv) `det [a₀ | a₁ | … | a_{n-1}] ≢ 0 (mod 3)`.
Then `C.IsKrylovCyclic`.

**Proof over green pieces.** For each j solve `[a₀|…|a_{n-1}]·c_j ≡ e_j (mod 3)` over 𝔽₃
(invertible matrix over a field), lift `c_j : Fin n → ℤ`, and set
`y_j := Σ_k c_{jk} • C.hodgeOrbit k ∈ span(range C.hodgeOrbit)`. Then
`y_j = decode b (e_j + 3 d_j) = b j + 3 • decode b d_j` — exactly the hypothesis of the
CI-green `cyclic_of_native_worldtrace_unit_orbit` (GSTHodgeNativeWorldtraceOrbit.lean:123-140),
which yields `IsKrylovCyclic`. ∎

**Why it is new and what it buys.**
- It **subsumes** `cyclic_of_native_worldtrace_iterates` (:170-180, which demands orbit
  vectors ≡ each basis vector individually) and `cyclic_of_native_worldtrace_curvature`
  (:185-217, which demands the rigid carry-chain congruences `T b_k ≡ b_{k+1} − b_{k-1}
  (mod 3)` and seed ≡ b₀): both are special patterns of ONE determinant residue
  condition.
- **Frozen-fold specialization (computed, two-method):** for the Weil fixture fold
  `T = [[l,0,0],[0,0,v],[0,1,u]]` acting on seed (a,b,c),
  `det[s, Ts, T²s] = (l² − ul − v) · a · (b² + ubc − vc²)` (sympy symbolic identity;
  PARI numeric agreement on 6 instances). Frozen (25, −14, −625):
  `= 1600·a·(b² − 14bc + 625c²)` — reproducing the target-contract's discriminant — and
  mod 3 this is `≡ a·(b−c)² (mod 3)`. So the digit-regular seed locus for the owner's
  frozen fold is **exactly** `{a ≢ 0} ∪ complement {b ≡ c (mod 3)}`: 12/27 = **4/9** of
  all seed residues work; the degenerate locus is the two proper subspaces
  `{a ≡ 0} ∪ {b ≡ c (mod 3)}`.
- **New subtlety surfaced:** ℚ-cyclicity (det ≠ 0 over ℚ: a ≠ 0 ∧ (b,c) ≠ 0) is strictly
  weaker than digit-regularity (additionally b ≢ c mod 3). The residue-window route
  *fails* on ℚ-cyclic seeds with b ≡ c (mod 3) (e.g. residue (1,1,1)): a concrete
  obstruction class nobody had isolated. Conversely digit-regular ⟹ ℚ-cyclic.
- **One seed replaces n witnesses:** with Law 3 below, the fold orbit of a single
  digit-regular seed contains a complete unit-digit witness system; the certificate-side
  geometric request shrinks to "one genuine seed cycle whose class avoids two mod-3
  hyperplanes."

### LAW 2 (Adelic / mixed-radix window return) — COMMUTTABLE, trivial variant of the green proof

**Statement.** In `actual_source_of_native_worldtrace_windows`
(GSTNativeWorldtraceSourceReturn.lean:102-118), replace the windows
`∀k, ∃ Z, cl Z = decode(a + 3^k d)` by: **∀ m ≥ 1, ∃ Z_m, d_m with
`cl Z_m = decode(a + m·d_m)`** — arbitrary moduli, possibly different at every step,
mixed radices allowed. The conclusion `∃ Z, cl Z = α` still holds.

**Proof.** Same separator: if `α ∉ range`, take ℓ killing the range with
`ℓ(decode a) ≠ 0`, clear denominators (D, c): the charge `t = Σ cᵢaᵢ ≠ 0`; the window at
`m = |t| + 1` gives `0 = t + m·Σcᵢdᵢ`, so `m | t` with `m > |t|` — impossible. ∎

**Geometric meaning.** The radix-3 discipline is NOT structural: mod-3 windows are one
point of an adelic principle. If congruence-3 witnesses are hard to produce, ANY
congruence family works — one witness per modulus, each from a different mechanism if
need be, moduli mixed freely. (Verified: `q^|t| ∤ t` for q ∈ {2,3,5,7,10}, t ≠ 0 —
sympy brute over |t| ≤ 400 + PARI spot-checks; zero counterexamples.) A Lean variant of
`ternary_window_detects` with `m = |t|+1` is a two-line change.

### LAW 3 (Fold mod-3 unitality and digit covariance) — COMPUTED, structural

For the fixture family, `det T = −l·v`, so **the fold acts invertibly on the mod-3
address space iff 3 ∤ l·v**. The owner's frozen fold: det = 15625 = 5⁶ ≡ 1 (mod 3) —
mod-3-unital. The owner's carry frames (`t = 10·c + 3E`, seed = e₁ + 3·rand of
gst-native-worldtrace-curvature-check.wl) reproduce EXACTLY in this sandbox at ranks
1,2,3,4,8,14,24,32: det(frame) ≡ 1 (mod 3), frame ≡ I (mod 3), carry errors growing to
65 digits at rank 32 (two-method: sympy + PARI per rank). Moreover I computed the
**carry frame is a unit-diagonal upper-triangular transform of the raw Krylov orbit
frame** (verified ranks 3–8): `det(carry frame) = det(orbit frame)`. Therefore the
owner's carry construction is precisely a systematic BUILDER of mod-3-regular orbit
frames — Law 1 is its abstract content, and the .wl "arithmetic check" (det ≡ 1 mod 3)
is revealed as load-bearing for source birth, not incidental. Combined statement: a
mod-3-unital fold maps digit-regular seeds to digit-regular seeds (GL_n(𝔽₃)-covariance),
so the seed search commutes with the fold dynamics.

### LAW 4 (Spread-orbit flat constancy — the deformation obstruction law) — MATHEMATICAL (Tier: classical proof, outside Mathlib 4.33)

See Candidate 1. One-line form: **the Krylov span of a spread certificate is a flat
sub-local-system of locally constant rank; the rational Hodge fiber is not flat (it
jumps upper-semicontinuously); therefore the law transports along a family only through
flat-constant charts, and no spread certificate can close a Noether–Lefschetz jump or an
HC defect.** Positive corollary: constant-Hodge-rank components admit fiberwise
transport of the law by one spread certificate. (Semicontinuity direction asked for in
the lane: orbit rank = constant; fiber rank = upper semicontinuous; cycle classes
specialize genuinely, cyclicity does not.)

### LAW 5 (Tensor-product spectral collision law; the frozen fold is not tensor-idempotent) — COMPUTED, two-method

For split cyclic pairs, `(T⊗S, s⊗t)` is cyclic iff all eigenvalue products λᵢμⱼ are
pairwise distinct (each colliding eigenspace contributes at most one dimension to the
Krylov span). **The frozen fold against itself collides three ways** (sympy + PARI):
eigenvalues 25, −7±24i (all of modulus 25; det = 5⁶; char poly (x−25)(x²+14x+625)):
products = {625 (threefold collision: 25·25 = (−7+24i)(−7−24i) = |λ_C|² = 625),
−175±600i (twofold each), −527±336i} — only 5 distinct of 9, so a frozen⊗frozen
certificate has Krylov span ≤ 5 on a 9-dimensional tensor channel: **NEVER cyclic.**
A small grid search found **319 multiplicatively independent partner fixtures**
(l',u',v') (all 9 products distinct); adding the mod-3 unitality filter of Law 3
(3 ∤ l'v'), e.g. (2,−14,±1), (2,−14,±2) survive both filters. **New positive criterion
for product-channel certificates: multiplicative spectral independence of the factor
folds + mod-3 unitality.** Structural cause of the collision: all frozen eigenvalues
share modulus 25, so the norm product collides; independence fails exactly when
`l·l' = m·m'` among other product equations.

### LAW 6 (The defect-wall trichotomy) — IN-MODEL, receipts cited

At every chart of every family: let D = HC-defect (F1). Then exactly one of:
(i) fiber dead/subsingleton — law FREE (green);
(ii) fiber monogenic — law FREE given one native class (green);
(iii) live rank ≥ 2: law ⟺ `D = 0` (HC at chart) ∧ supply — with `D ≠ 0` making the law
FALSE (no certificate exists at all, by `cycleClass_range_stable`), and `D = 0`
reducing everything to the supply + a seed, where the seed side is fully automated by
Laws 1–3 (one digit-regular seed). This is the exact per-chart frontier statement; the
residue-window and fold machinery act only on stratum (iii) with D = 0, where they are
free-but-nontrivial glue.

---

## PART IV — THE SHARPEST ROUTE TO G2-FOR-G0

Chain with each link labeled:

1. **Free strata** [PROVEN, CI-green]: dead/subsingleton/empty/monogenic charts —
   `chart_level_free_territory` (GSTUniversalClosure.lean:422-458); weight-0 charts —
   D2 component-Vandermonde discharge [MISSING-but-assemblable, wave-4 route H1 item 1,
   gate-form; spec frozen, anchors verified — directionH.md §11].
2. **Chart reduction** [PROVEN at mathematical level, MISSING in Lean for arbitrary V]:
   `primitive-middle-source-reduction` + the divisor-subring computation of F3 — the
   universal question lives only on even-dimensional primitive middle charts with
   h^{m,m} ≥ 2 (residual sizes computed: cubic fourfold 20, quartic fourfold 141, …).
3. **The core** [OPEN = rational HC on the family; the mathematical wall]: at each such
   chart, produce the algebraicity `D = 0`. Every GST-native window/digit/fold mechanism
   is HC-equivalent here (F2, Law 6) — no laundering is possible in-model, and this
   report's Laws 1–3 *reduce the certificate burden* but do not and cannot touch this
   link. Banked positive families (abelian fourfolds via Markman + homogeneous
   multiplicity realization; Fermat degrees incl. three-prime composites; cubic
   sixfold/eightfold; two quadrics; quadrics; K3-powers below the triangular bound;
   CM powers; the decic mixed frames) constitute the partial bank.
4. **Supply side, given D = 0** [MISSING in Lean; mathematically proven in-branch]:
   formalize collision recycling (universal-strict-converse.md) to produce, on arbitrary
   V, the realized rank-one letters `(α ↦ (∫α·y)z)`; together with HC they span
   End(F_p) — the exact `RealizedLetterSupply` premise. This link contains NO Hodge
   content (F1) — it is a formalization debt, heavy but classical.
5. **Certificate side, given D = 0 + supply** [NEW, COMMUTTABLE — this report's Laws 1–3]:
   instead of the assembler's full endomorphism span one may run the owner's radix route
   with a SINGLE fold + SINGLE digit-regular seed: Law 1 (`cyclic_of_mod3_regular_orbit_frame`)
   + Law 2 (adelic windows) reduce the per-chart requests to one mod-3 residue condition
   on one seed's address frame (4/9 of residues work for the frozen fold; the degenerate
   locus is exactly {a ≡ 0} ∪ {b ≡ c}). Committable over the active cone
   (GSTHodgeNativeWorldtraceOrbit.lean is CI-green, run 48053158674).
6. **Landing** [PROVEN, CI-green, modus ponens mandatory]: `stage2G_of_GST`,
   `closeFamily` (GSTHodgeProofSpine.lean:22-35).

**Sharpest form of the remaining mathematical statement** (after links 1,2,5,6 are
executed): G2-for-G0 is equivalent to
  (A) the rational Hodge conjecture on every even-dimensional primitive middle chart of
      every smooth projective V (with h^{m,m} ≥ 2), and
  (B) the Lean formalization of projective collision recycling.
(A) is the mathematical content; (B) is plumbing. Neither Laws 1–3 nor any other
GST-native arithmetic can shorten (A) — Finding F2 is a proof of that impossibility,
not a failure to find a trick.

**Immediately committable next actions (this round's deliverables, in priority order):**
1. Draft `GSTMod3RegularSeed.lean`: Law 1 (`cyclic_of_mod3_regular_orbit_frame`) — glue
   over `cyclic_of_native_worldtrace_unit_orbit` + a zmod-3 Gaussian solve; ~60-100
   lines; register beside the worldtrace adapter.
2. One-line lemma next to `ternary_window_detects`: Law 2's window lemma with modulus
   m = |t|+1, and the corollary `actual_source_of_adelic_worldtrace_windows`.
3. Corollary: fold-family mod-3 unitality bookkeeping (Law 3) — det T = −lv criterion,
   plus the frozen-fold digit-regular locus {a ≢ 0, b ≢ c (mod 3)} as a checked Remark
   (the 4/9 computation).
4. Wave-4 route H1 D2/D3 commits remain the correct free-territory completion (not
   redone here; directionH §11 is confirmed by my F3 computation).
5. Record Law 5's collision obstruction in the product/transfer notes: any future
   product-chart certificate MUST use multiplicatively independent factor folds; the
   frozen fixture is disqualified a priori on 9-dimensional tensor channels.

---

## PART V — VERDICT

1. **The three-wall verdict survives independent attack, now with an in-model receipt.**
   The defect wall is not a "current-operation limitation": `cycleClass_range_stable`
   (kernel-checked) makes it a theorem that no realized letter, fold, carry, window or
   digit mechanism — present or future, source-preserving or not — can put a certificate
   orbit outside the native image. The BOSS's law is fully honored: I investigated
   deformations, spreads, toric/group actions, divisor rings, Chern classes, products,
   adelic topologies, and the full fold/N-tower arithmetic; every route either closes
   free strata, restructures the certificate side, or lands on the same wall with a
   sharper obstruction in hand.

2. **Genuine progress delivered** (all two-method verified):
   - **Law 1**: one determinant mod 3 replaces every per-channel unit-digit request;
     unifies iterates/carry/unit-orbit criteria; exposes the previously unknown
     degenerate seed locus {a ≡ 0} ∪ {b ≡ c (mod 3)} for the owner's own frozen fold;
     committable now.
   - **Law 2**: the radix-3 discipline is an instance of a general adelic window
     principle — mixed moduli, one witness per modulus; kills any "radix-3 is special"
     obstruction; committable now.
   - **Law 3**: det = −lv mod 3; the carry frames are unit-triangular re-bases of raw
     Krylov frames (det(carry) = det(orbit) — verified ranks 3–8); the owner's .wl
     check is load-bearing for source birth; digit-regularity is fold-covariant.
   - **Law 4**: flat-constancy of spread orbits — the exact semicontinuity answer for
     the deformation lane; positive transport on flat-constant charts, impossibility on
     jumps.
   - **Law 5**: the frozen fold is not tensor-idempotent (25² = |−7+24i|² = 625 etc.);
     product certificates need multiplicatively independent, mod-3-unital factor folds;
     319 partners found.
   - **Law 6 / F3**: exact per-chart trichotomy; divisor-algebra residuals computed and
     triple-verified (20, 141, 580, 70, 1107, 252, 8953); odd-dimensional hypersurfaces
     have ZERO core charts; the primitive-middle reduction independently re-derived.
   - **F5**: the cross-world edge instantiation problem is identified with the
     mixed-channel supply of product charts — a concrete new target for the transfer
     campaign.

3. **The exact remaining statement.** G2-for-G0 ⟺ rational HC on the live rank-≥2
   charts (mathematically irreducible; banked on many families) ∧ collision-recycling
   formalization (classical plumbing) ∧ free-territory completion (D2/D3, assemblable).
   Nothing in the GST-native arithmetic — mine or anyone's — can shorten the first
   conjunct; everything else on the certificate side is now reducible to a single
   mod-3 residue condition on a single genuine seed.

The engine never stops; it never lies.
