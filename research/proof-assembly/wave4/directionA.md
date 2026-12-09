# WAVE 4 / DIRECTION A — SIGMA SOURCE BIRTH 𝔅_{X,p} : Σ → Z^p(X)_ℚ

**Agent 3-a (RESEARCH, ATTACKER) · 2026-12-09 · Repo `integration/gst-hodge-proof-spine` @ ee2ad321**
**VERDICT: (b) BLOCKED.** A canonical birth operator satisfying mission conditions (i)+(ii) exists and is
Lean-green; condition (iii) — escaping the orbit trap — is satisfiable by *any* birth operator **iff the
fiber equals the algebraic subspace at that weight**, which for honest data is the Hodge conjecture. The
tower arithmetic contributes **zero** creation content: it is a bijective reparametrization of coefficient
space. The wall is two-layer and absolute. (Two-method computational evidence: `directionA_checks.py`,
output `directionA_checks_output.txt`, same directory.)

File sigils: **R**=GSTPermanentGeometryReserve.lean, **DF**=GSTPersistentDFold.lean, **DG**=GSTPersistentDFoldGraph.lean,
**KF**=GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean, **AI**=GSTClassicalHodgeRankFreeArsenalIrreducibility.lean,
**AS**=GSTClassicalHodgeAtomicSpan.lean, **NP**=GSTNativeCodimensionCyclePresentation.lean, **CP**=GSTCompactNativeCyclePresentation.lean,
**LD**=GSTNativeSingleFoldOrbitLawLanding.lean, **OC**=GSTHodgeSingleHypothesisOrbitCore.lean, **LT**=GSTClassicalHodgeLimitlessProjectiveLefschetzTower.lean,
**HY**=GSTUniversalHyperplaneAndCMObstruction.lean, **OF**=GSTHodgeOrbitFrontier.lean, **TD**=GSTHodgeTriangularDischarge.lean,
**FC**=GSTClassicalHodgeCodimensionZeroFundamentalCycle.lean, **S2D**=GSTGeometricRealizationStage2D.lean,
**CT**=research/proof-assembly/target-contract.md, **DD**=research/proof-assembly/gst-persistent-d-fold.md.

---

## 1. The hypothesis under test

That the N-cohomological tower Σ = (1/D)·Σ_{t=0}^{K} 3^t (N_t⁺ − N_t⁻) **creates** native sources: a birth
operator 𝔅_{X,p} mapping the global sigma invariant to actual codimension-p cycle generators, with
(a) definability on every admissible chart (V,p), (b) values in `codimensionCycles V.X p` (the real cycle
group, S2D:42-46 — ℚ-algebraic cycles supported on coheight-p points), (c) escape of the WAVE2 §1 orbit
trap (cyclicity ⟹ fiber = W). Central question posed: does `birth_encode` (R:70) admit a **right inverse
on a computable subdomain** — "decode-only" packets that are real cycles — so that towers + packets birth
sources from nothing?

## 2. What exists (the positive half — every step Lean-green, do not rebuild)

**The canonical birth operator.** `Chart := SmoothProjectiveComplexScheme × ℕ` (R:34); the global address
space `Address := Option (Σ k : Chart, CodimensionPoint k.1.X k.2)` (R:38,42) over ALL charts and ALL
genuine codimension-p points (`CodimensionPoint X p = {x // Order.coheight x = p}`, NP:33-34);
`PermanentSigma := Sigma Address` (R:44, = ℚ-finsupps, DF:36). Interpretation and birth:

- `source k a` (R:48-52): `none ↦ 0`, cross-chart `↦ 0`, own-chart `some⟨k,x⟩ ↦ codimensionPointCycle x`
  (the unit Mathlib `AlgebraicCycle` at a genuine coheight-p point, NP:37-48).
- `birth k : PermanentSigma →ₗ[ℚ] codimensionCycles k.1.X k.2` (R:58-59) := `Finsupp.linearCombination ℚ
  (source k)` — the generic `Program.birth` of DF:66-67.

**(i) holds**: defined on every chart, no hypothesis. **(ii) holds**: every value is by construction a
finite ℚ-combination of genuine codim-p point cycles inside `codimensionCycles V.X p`.

**Exact right inverse on the FULL cycle group (not just a subdomain).** `encode k Z` (R:64-68) is the
packet of the finite presentation `presentationOfNativeCycle` (CP:35-48; compactness CP:25-31,115-130),
and `birth_encode : birth k (encode k Z) = Z` (R:70-81); `every_native_cycle_has_permanent_packet :
∀ k, Surjective (birth k)` (R:84-86). On own-chart addresses `birth k` is injective as well (point
cycles are pointwise-evaluation independent), so `birth` is a linear isomorphism
`Σ(chart-k addresses) ≅ Z^p(V)_ℚ`.

**Tower-chain universality (coefficient level).** `encodeEvenTower r a` (R:410-412) packs the trit
vector a at ternary positions 2j; `single_tower_full_packet`/`single_tower_N_coordinates` (R:441-465)
recover a exactly; `integer_tower_chain` (R:504-556) and `rational_tower_chain` (R:561-571) give every
z ∈ ℤ^r and c ∈ ℚ^r as (1/D)·Σ_{t<K} 3^t (tower(pos t) − tower(neg t)) — **this is the mission's Σ**.
`every_packet_has_canonical_holes` (R:579-614) and `every_packet_has_recursive_tower_chain`
(R:642-660): every packet IS a tower-chain packet relative to labels = its own support;
`every_native_cycle_is_recursive_tower_graph_wave` (R:684-698) runs it through Graph V2.
`permanent_class_range` (R:159-166): `range (cycleClass ∘ birth) = range cycleClass`.

**Conditional synthesis (the corpus's conditional births).** `exact_wave_source_of_unit_responses`
(DF:241-254), `exact_hodge_wave_of_unit_responses` (DF:264-278), `source_of_forced_exit` (DF:284-303):
GIVEN unit responses (each fiber basis vector hit up to a 3-divisible correction) or a strictly
decreasing integer potential, ONE finite packet is synthesized hitting any target class. Sound
implications; their hypotheses are the content (§4, Wall 2).

## 3. The two walls (the blocked half)

### WALL 1 — Address wall: towers are coefficients; labels are the geometry

`Program` (DF:48-55) carries the source letters as a **field** `source : D → I → A`, and
`birth := Finsupp.linearCombination (P.source d)` (DF:66-67). A tower-chain packet additionally needs
`label : Fin r → I` (`holePacket`, DF:126-128), and `birth_of_holePacket` (DF:130-135) computes
`birth (holePacket s label c) = Σ_j c j • source (label j)`. Therefore, for the reserve instantiation
(R:90-95; `GatedPulses.program`, DG:185-189):

> **Wall 1 (span identity).** For fixed labels L = (label j)_{j<r}, the set of classes of tower-birthed
> cycles over ALL tower data (D, K, pos, neg) equals exactly `span_ℚ {cycleClass p (codimensionPointCycle
> x_j)}_{j<r}` — because tower chains realize every coefficient vector (R:561-571) and `birth_of_holePacket`
> (DF:130-135) confines the image to the label span.

Towers add **nothing**: (1/D)Σ3^t(N⁺−N⁻) is a bijective reparametrization of ℚ^r (verified two-method,
C1/C2). Label-free tower data determines coefficients only; every packet built without own-chart
addresses births the **zero cycle** (`source` kills `none` and cross-chart addresses, R:48-52). Hence:

- A "right inverse on towers" that births anything nonzero must be **fed** codimension-p points of the
  actual chart — and `CodimensionPoint V.X p` is an unstructured set of generic points with no canonical
  enumeration; any supply is a non-uniform choice on each V. This is precisely the source-population
  frontier (WAVE1 §5.1), now in address form.
- The only chart-uniform, input-free label supplies in the corpus: component generic points at p = 0
  (`codimensionZeroFundamentalCycle`, FC:92; the D2 letter plan) and hyperplane-cut powers
  (`projectiveCutTower`, LT:79-83; `all_hyperplane_sources_of_top_intersection`, HY:85-93; anchor wiring
  `anchor_at_every_admissible_weight`, DG:165-174). Their classes span at most ℚ[h^p] + component
  classes — the Lefschetz slice — a **proper** subspace of the live fiber on any V with a non-Lefschetz
  rational Hodge class. Even at the free-est live weight (p = 0, fiber forced ⊤), the D2 gate
  `hcl : ∀ η, cycleClass 0 (codimensionPointCycle η) = b η` is exactly the label-class spanning
  condition: the birth must be handed a fiber basis of label classes.
- Answer to the central question as posed: `encode` (R:64-86) **is** the right inverse of `birth`, on the
  whole cycle group — but it **consumes the cycle** (via `presentationOfNativeCycle`), and the tower
  repackaging (R:642-660) consumes the packet of that cycle. "Decode-only packets" cannot be a proper
  creative subdomain: `birth` is total and every packet decodes to a genuine cycle; im(birth) = the whole
  cycle group. The creative question is never about packets — it is about **classes** (Wall 2).
  This is WAVE1 §6 firewall 3 ("representation, not creation") made structural.

### WALL 2 — Trap wall: no birth escapes, because the trap binds all certificates

The orbit trap (WAVE2 §1) is a theorem about **every** certificate: `hodgeOrbit_algebraic` (KF:113-119)
keeps every orbit vector in `W := AlgebraicHodgeSubspace V H p` (def. AI:164-170 :=
`(pointCycleClassSpan p (H.cycleClass p)).comap (fiber).subtype`, i.e. W = algebraic classes inside the
fiber), and `algebraicHodgeSubspace_eq_top` (KF:128-136): `IsKrylovCyclic ⟹ W = ⊤`. The law itself is
`NativeGSTSingleFoldOrbitLaw V H p := ∃ C, C.IsKrylovCyclic` (OC:29-34). Consequently:

> **Wall 2 (birth–trap equivalence).** For any chart (V,p), data H, and ANY birth operator 𝔅 (corpus or
> not) satisfying (i)+(ii): the classes of 𝔅-outputs span the fiber F := rationalHodgeSubspace
> (H.hodgeBigrading p) **iff** F ⊆ pointCycleClassSpan p (H.cycleClass p) **iff** W = F. For the corpus
> 𝔅 the forward containment is an equality: `range (cycleClass ∘ birth) = range cycleClass =
> pointCycleClassSpan p (H.cycleClass p)` (R:159-166 + AS:118-136). Since GST at (V,p) ⟹ ∃ cyclic
> certificate ⟹ W = F (OC:29-34, KF:123-136), and the strict converse makes honest all-weight GST
> equivalent to rational Hodge algebraicity (CT:181-194), a birth map meeting condition (iii) exists at
> (V,p) **iff** every rational Hodge class of weight p is a point-cycle class — the per-weight Hodge
> conjecture for the data.

No seed-side mechanism can loosen this: the trap quantifies over certificates, hence over every proof of
the law, regardless of how seeds are born. The corpus's own conditional births confirm the shape — their
hypotheses (unit responses on a fiber basis, DF:241-278; decreasing potential, DF:284-303) each
hypothesis-launder exactly the fiber-spanning content; the triangular route (TD:23-36, 40-52) likewise
takes certificate + frame as input. No-free-lunch (LD:310-323): cyclicity at a live weight already forces
a nonzero algebraic Hodge class. The owner's D-fold doc already concedes the boundary (DD:174-181:
"a universal address is not itself a cycle realization… there is no proof of universal GST here merely
from infinity, formal recursion or Hilbert completion") — this report sharpens it into Walls 1+2 with pins.

## 4. Verdict, formally

**BLOCKED.** (i)+(ii) are free and Lean-green (R:48-86). (iii) is equivalent, on every chart with live
fiber, to W = F — the algebraicity content itself. The sigma tower Σ = (1/D)Σ3^t(N⁺−N⁻) births sources
"from nothing" **only in the vacuous sense** of reparametrizing the cycle group: it carries pure
coefficient data (bijective, R:410-571, verified C1/C2); all geometric content sits in the labels, whose
supply is the source-population frontier; and even a complete label supply cannot push birthed classes
past `range cycleClass` (R:159-166) into the fiber without proving W = F (KF:128-136). The route is dead
as a *creation* mechanism. It is alive and already proved as the *representation/bookkeeping* layer
(§2), and its 3-adic shape is the correct interface to the Worldtrace unit-digit engine (DF:241-254) for
**per-family** discharges where labels are canonically available.

## 5. Five-line core argument

1. In the D-fold ontology `birth` is *definitionally* the linear extension of the Program's `source`
   field (DF:48-55, 66-67): the creation content of 𝔅 equals the creation content of its source letters —
   zero-sum by construction.
2. Tower chains biject ℚ^r onto coefficient data (R:410-571; C1/C2 sympy+PARI) and packets need labels
   `Fin r → CodimensionPoint V.X p` (DF:126-128); tower-birthed classes = span of label cycle classes,
   exactly (DF:130-135; C3 Z3-unsat + sympy); label-free towers birth 0 (R:48-52).
3. The right inverse of `birth` exists on the whole cycle group (encode, R:64-86) but consumes the cycle
   — representation, not creation (WAVE1 §6); every conditional synthesis theorem (DF:241-303)
   hypothesis-lauunders the fiber-spanning content.
4. The trap is certificate-side and absolute: GST at (V,p) ⟹ W = F (OC:29-34, KF:123-136), and
   `range (cycleClass ∘ birth) = range cycleClass = pointCycleClassSpan` (R:159-166, AS:118-136), so
   fiber-spanning by ANY birth ⟺ per-weight Hodge conjecture on honest data (CT:181-194).
5. Hence Σ-birth cannot escape the trap; it re-labels the source-population frontier (WAVE1 §5.1). Dead
   for universal source creation; keep as bookkeeping + unit-digit interface for per-family attacks.

## 6. Next actions for the farm

1. **Close Direction A as BLOCKED** (this file); reuse §2 as the pinned citation block for the reserve.
2. Redirect budget to fronts where labels ARE canonical: per-family discharges (WAVE1 §2 kill list), D2
   weight-0 component letters (gate `hcl` = the label-class basis condition), D7 CM rank-d words; there
   the tower bookkeeping + `exact_wave_source_of_unit_responses` (DF:241-254) is the assembly layer.
3. Optional small Lean increment (D6-adjacent, ~60 lines, CI-only): make Wall 1 Lean-green —
   `towerBirth_span_eq_label_span` (from DF:130-135 + R:561-571) and `label_free_tower_birth_zero`
   (from R:48-52) as firewall theorems in a `GSTOrbitTrapFirewall`-style file; blocks future relaunches
   of "tower creates sources" proposals at the CI gate.
4. Flag for all future Wave-4/5 briefs: any proposal of a "computable right inverse on towers" embeds an
   oracle producing fiber-spanning codim-p points — that oracle IS the source supply; treat as
   hypothesis-laundering per WAVE1 §6.

## 7. Computational evidence (two-method law, ARSENAL §W.4)

`directionA_checks.py` → `directionA_checks_output.txt` (this directory):
- **C1** trit-plane ↔ single-tower bijection (r=5, 3⁵=243 points): sympy **True**; PARI digit readout
  cross-check **True** (mirrors R:410-465).
- **C2** exact rational_tower_chain reconstruction of random c ∈ ℚ^r as (1/D)Σ3^t(tower⁺−tower⁻),
  exact Fractions: **True** (mirrors R:504-571).
- **C3** label wall: with label classes v₁,v₂ spanning a plane in ℚ³ and target α ∉ span, the birth
  equation Σ c_j v_j = α is **unsat** in Z3 over ALL real c (tower coefficients unrestricted) and the
  sympy solution set is empty; in-span target **sat** (mirrors DF:130-135 + AI:164-170).
Tier-0 evidence, consistent with the Lean-green pins; no Lean claim in this file depends on the scripts.
