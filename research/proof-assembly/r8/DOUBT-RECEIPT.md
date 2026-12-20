# R8-K04 — THE P1 DOUBT RECEIPT (DOUBTER disposition, WAVE-28)

**Agent:** R8-K04. **Target:** P1 — `Irreducible (GSTQuadricRing.quadricForm 1)`.
**Weapon stance:** adversarial. I hunted the counterexample, the hidden hypothesis, the
definition drift, the boundary falsity, the dead micro-name. The statement survived every
strike. **VERDICT: TRUE at the pinned ring, freeze EXACT as spelled, zero counterexample,
zero drift — the two-pair battle's lattice closes at every leaf.** K01 may fire.

---

## §1 THE FROZEN STATEMENT, VERBATIM (every spelling site, zero drift)

```lean
Irreducible (GSTQuadricRing.quadricForm 1)
```

* The K-lane statement (R8-TODO-MASTER.md:8, row K01) and the battle brief (R8-BRIEF.md:87)
  spell it identically to the probe's two hypothesis binders —
  `strike-drops/wave27/K/GSTSegreProbe.lean:147` and `:162`:
  `(h : Irreducible (GSTQuadricRing.quadricForm 1))` — and the probe's residue line
  `:169`: "MISSING INPUT (exactly one)". One spelling, four sites, ZERO quantifier drift,
  ZERO extra hypotheses. The statement is a closed proposition: no binders, no instances
  beyond MvPolynomial's own algebra structure. NOTHING was smuggled in, NOTHING was
  weakened.

## §2 THE PINNED RING (read verbatim, GSTQuadricRing.lean, module in full)

* `quadRing (m : ℕ) : Type := MvPolynomial (Fin (2 * m + 2)) ℂ` — **an `abbrev`**,
  GSTQuadricRing.lean:93-94. At `m = 1`: `Fin (2*1+2)` reduces to `Fin 4` —
  **quadRing 1 = MvPolynomial (Fin 4) ℂ, defeq-transparent.** Coefficient ring:
  **ℂ = Complex** (char 0, algebraically closed). Variables: `X i`, `i : Fin 4`, the
  total-degree ℕ-grading (data-free at the statement level — `Irreducible` reads the
  ring, not the grading; no grading hypothesis hides in P1).
* `quadricForm (m : ℕ) : quadRing m := ∑ i : Fin (m + 1), (X (i.castLE (by omega)) *
  X (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega)))` — GSTQuadricRing.lean:101-104. At
  `m = 1`: the sum rides `Fin 2`, terms `i = 0 ↦ X 0 * X 3`, `i = 1 ↦ X 1 * X 2`;
  `Fin.sum_univ_two` lands the literal
  **quadricForm 1 = X 0 * X 3 + X 1 * X 2** — the EXACT monomial order of the §5
  normalization receipt (`GSTSegreProbe.lean:170`: "quadricForm 1 = X₀ * X₃ + X₁ * X₂").
  Receipt order = definition order. The cast values are `rfl` (GSTHyperbolicPrimality.lean:51-58:
  `quadCastLE_val`, `quadTail_val`). NO drift between receipt and def.
* `quadFormSet (m : ℕ) : Set (quadRing m) := {quadricForm m}` — GSTQuadricRing.lean:122-123
  (the K06 pin site). `quadIdeal m = Ideal.span (quadFormSet m)` :136-137 — so
  `quadIdeal 1 = span {X₀X₃ + X₁X₂}`. `quadQuotient m := quadRing m ⧸ quadIdeal m`
  (abbrev) :155. `quadricForm 1` is HOMOGENEOUS of degree 2 (`quadricForm_homogeneous`,
  :109-118).
* **CRITICAL RING-LEVEL RECEIPT:** P1 lives in the FULL ring `quadRing 1` — NOT in
  `quadQuotient 1`, where the form's image is **0** and `Irreducible 0` is FALSE. Every
  consumer route is consistent: the probe's rows (§3-§4 of GSTSegreProbe.lean) take
  `Prime (quadricForm 1)` in the full ring and transport to the quotient's domain facts;
  `GSTQuadricKeptVariable.quadTruncPoint` (GSTQuadricKeptVariable.lean:295-300) takes the
  ROW `hprime : (quadSideIdeal m (quadTruncKept m p)).IsPrime` — the quotient-level
  statement; `GSTZFamilyCompletion.lean:169` binds `QP` at `[NeZero m]`. Nobody anywhere
  demands irreducibility in the quotient. No trap fired.

## §3 THE TRUTH CERTIFICATE (why the statement is TRUE at the pinned ring)

**THE IFF-CRITERION (the target's question: when does X₀*X₃ + X₁*X₂ factor?):** over a
field of char ≠ 2, a homogeneous degree-2 polynomial q is reducible **iff** q is a product
of two homogeneous linear forms **iff** the polar symmetric matrix of q has rank ≤ 2
(equivalently: the quadric {q = 0} splits as a union of two hyperplanes). For
q = X₀X₃ + X₁X₂ the polar matrix M carries M[0,3] = M[3,0] = M[1,2] = M[2,1] = ½ and
zeros on the diagonal; det M = (−¼)·(−¼) = **1/16 ≠ 0** — **rank 4 > 2. ⟹ IRREDUCIBLE.**
Over ℂ algebraic closedness changes nothing here: it lets every quadric diagonalize, but
a product of two linear forms always has polar rank ≤ 2, and four independent squares can
never be two. (Concretely: a·d + b·c with a fourth independent variable would need
(α₀X₀+α₁X₁+α₂X₂+α₃X₃)(β₀X₀+…) with every square coefficient αᵢβᵢ = 0 — the §4 chase.)

**CERTIFICATE B (the Gauss route, fallback for the implementers):** q is degree-1 in X₃
over R' = ℂ[X₀,X₁,X₂] (a UFD), primitive (content gcd(X₀, X₁X₂) = 1 — X₀ ∤ X₁X₂),
hence irreducible in R'[X₃] = quadRing 1: degree-1 over Frac(R') is irreducible, Gauss
lifts through primitivity. Independent of the chase; same verdict.

**CERTIFICATE C (the §5 two-pair chase, hand-executed leaf-by-leaf below in §4):** every
factorization shape dies. **CERTIFIED: NO COUNTEREXAMPLE EXISTS at quadRing 1.**

**THE BOUNDARY FALSITY (the hunt's sharpest find — the m-pin is LOAD-BEARING):**
`quadricForm 0 = X 0 * X 1` (GSTQuadricRing.lean:24-27's own two-point calibration
`ℙ⁰ ⊔ ℙ⁰`) — a literal product of two nonunits — **`Irreducible (quadricForm 0)` is
FALSE.** Any ∀m restatement of P1 is a falsity and must never be minted (K2-SEGRE-PROBE.md
§1 already flagged it; I re-certified it from the def: at m = 0 the sum carries ONE pair,
the second pair's equation that reads 0 = 1 does not exist, and the form factors). The
frozen statement pins m = 1 — the MINIMAL TRUE instance, exactly the truth boundary. The
p < m scope of the gate (`QuadricTruncationPrimality`, GSTQuadricTruncationZ.lean:195-196)
tracks the same boundary (the p = m row would read X_m·X_{m+1} — reducible, the two
rulings). FREEZE CONFIRMED at both edges.

## §4 THE CASE LATTICE (every factorization shape `quadricForm 1 = a * b` must die)

Root unpacking (Lean's `Irreducible` in a nontrivial `CommMonoidWithZero`): establish
(i) p ≠ 0, (ii) ¬IsUnit p, (iii) ∀ a b, p = a*b → IsUnit a ∨ IsUnit b. The lattice:

**N0 — the zero-factor shape.** a = 0 or b = 0 ⟹ p = 0. KILL: `coeff (quadPairExp 1 0)
(quadricForm 1) = 1 ≠ 0` (the landed substrate receipt `GSTHyperbolicPrimality.
quadricForm_coeff_pair`, GSTHyperbolicPrimality.lean:219-235 — X₀X₃'s coefficient is 1);
pin-green fallback from P3: `coeff_monomial`/`coeff_X`/`coeff_add` arithmetic
(MvPolynomial_Basic_Algebra.lean:543/589/640).

**N1 — the degree split.** deg a + deg b = 2 (degree additivity over the domain ℂ[Fin 4]).
Sub-shapes:
  **N1a — (0,2)/(2,0):** the degree-0 factor is a nonzero constant c ∈ ℂ* — a UNIT
  (`constantCoeff` RingHom, MvPolynomial_Basic_Algebra.lean:928/935/940/945: units of
  MvPolynomial σ ℂ are exactly ℂ*; `IsUnit.map` per pinned HomogeneousLocalization.lean:574).
  The disjunction is SATISFIED — no counterexample, but every proof must MINT the
  constant→unit receipt. Not a hostile leaf.
  **N1b — (1,1): the ONLY hostile shape.** Two sub-lattices:
    **N1b-i — the constant cascade (non-homogeneous linear factors).** Write a = α + L_a,
    b = γ + L_b, L's homogeneous linear. p's constant term: α·γ = 0. Three leaves:
    (α = 0, γ ≠ 0): p's degree-1 part is γ·L_a = 0 with L_a ≠ 0 (else N0) ⟹ γ = 0 CONTRA;
    (α ≠ 0, γ = 0): symmetric CONTRA; (α = γ = 0) ⟹ descend to N1b-ii. NOTE for the
    implementers: the §5 blueprint (GSTSegreProbe.lean:175-177) casts this as "WLOG" — in
    Lean the WLOG is a symmetry invocation on `p = a*b ↔ p = b*a`; the IsUnit-disjunction
    is commutative, so the twin is legal, but it must be MINTED, not assumed.
    **N1b-ii — the homogeneous-linear pair (THE two-pair battle).** a = ΣbᵢXᵢ ≠ 0,
    b = ΣdᵢXᵢ ≠ 0. TEN coefficient equations at the ten degree-2 monomials: four squares
    bᵢdᵢ = 0 (i = 0..3); two pair equations b₀d₃ + b₃d₀ = 1, b₁d₂ + b₂d₁ = 1; four cross
    equations b₀d₁ + b₁d₀ = 0, b₀d₂ + b₂d₀ = 0, b₁d₃ + b₃d₁ = 0, b₂d₃ + b₃d₂ = 0.
    The square b₀d₀ = 0 splits the lattice into EXACTLY TWO live branches:
      **BRANCH 1 (b₀ = 0):** pair (0,3) reads b₃d₀ = 1 ⟹ b₃ ≠ 0 ∧ d₀ ≠ 0; square b₃d₃ = 0
      ⟹ d₃ = 0; cross (0,1) reads b₁d₀ = 0 ⟹ b₁ = 0; cross (0,2) ⟹ b₂ = 0; pair (1,2)
      reads b₁d₂ + b₂d₁ = 0 against target 1 — **0 = 1 CONTRA.**
      **BRANCH 2 (d₀ = 0, i.e. b₀ ≠ 0):** pair (0,3) reads b₀d₃ = 1 ⟹ d₃ ≠ 0; square
      b₃d₃ = 0 ⟹ b₃ = 0; cross (0,1) reads b₀d₁ = 0 ⟹ d₁ = 0; cross (0,2) ⟹ d₂ = 0;
      pair (1,2) reads 0 against 1 — **0 = 1 CONTRA.**
    Both leaves CONTRA. I re-derived both branches by hand from the ten equations: the
    §5 blueprint (GSTSegreProbe.lean:178-183) is SOUND, and its branch presentation is
    complete — no third branch exists (the square b₀d₀ = 0 is a dichotomy; the remaining
    cross equations (1,3),(2,3) are never needed but hold harmlessly).
  **N1c — every other split ((2,2), (3,1), (0,3), …):** annihilated by degree
  additivity with nonneg degrees. **API GAP — see §5: the pin carries only the ≤
  direction.**

**LATTICE TOTAL: 2 side conditions (p ≠ 0, ¬IsUnit), 1 unit-satisfying leaf (N1a), 3
dead-cascade leaves, 2 contradiction branches — EVERY leaf closes. The proof must cover
exactly these; nothing else exists at the pinned ring.**

## §5 THE API GAPS (route holes, NOT truth holes — the implementers' ledger)

1. **DEGREE ADDITIVITY GAP.** The pin's `MvPolynomial.totalDegree_mul` is the ≤
   direction ONLY (MvPolynomial_Degrees.lean:503-505: `(a * b).totalDegree ≤
   a.totalDegree + b.totalDegree`). The §5 step-2 claim "totalDegree g + totalDegree h =
   2" needs the reverse inequality over a domain — NO such lemma at the pin. Two green
   exits: (a) mint the additivity lemma (domain + top-component argument); (b) the
   corpus-native exit: the `homogeneousComponent` decomposition
   (MvPolynomial_Homogeneous_pin.lean:518-559: `homogeneousComponent` :518,
   `homogeneousComponent_mem` :527, `coeff_homogeneousComponent` :531,
   `sum_homogeneousComponent`; the corpus ALREADY wields this machinery in
   GSTQuadricRing.lean:239-327) — a homogeneous p forces g,h homogeneous with degrees
   summing to 2 (component of degree ≠ 2 vanishes; domain kills cross components).
   K01/K02: this is the FIRST mint, before any chase.
2. **DEAD MICRO-NAME in the §5 API list.** `GSTSegreProbe.lean:185` names
   `MvPolynomial.funext` — NO such theorem at the pin. The pin's ext is
   `MvPolynomial.ext` (@[ext], MvPolynomial_Basic_Algebra.lean:537-538) / `ext_iff`.
   K01 must respell. (One-name casualty, hand-caught.)
3. **UNPINNED ANCIENT NAMES (P4-class, low risk).** `Fin.sum_univ_two` — not in the pin
   cache; ancient stable name; green fallbacks exist (`Fin.sum_univ_zero` +
   `Fin.sum_univ_castSucc` chains, or `Finset.sum_eq_single` direct).
   `UniqueFactorizationMonoid.irreducible_iff_prime` + the MvPolynomial UFD instance —
   NOT pinned: that is P2, K05's war, NOT P1's; P1 needs NO UFD instance (irreducibility
   is definition-level). The pin's coefficient machinery is complete for the battle:
   `coeff_add` :543, `coeff_monomial` :589, `coeff_X` :640, `coeff_mul` :660,
   `coeff_monomial_mul` :669, `coeff_X_mul` :678 (MvPolynomial_Basic_Algebra.lean);
   `eval_X`/`eval_C`/`eval_mul`/`eval_sum`/`eval_zero`/`eval_monomial`
   (Algebra_MvPolynomial_Eval.lean:268/272/290/296/698/268).
4. **SUBSTRATE CI-STATUS CAVEAT.** The landed nonvanishing receipt
   `quadricForm_coeff_pair` rides `GSTHyperbolicPrimalityLib`
   (lakefile.toml:2036-2040), whose own header says DRAFT-NOT-COMPILED
   (GSTHyperbolicPrimality.lean:25-26). K01's pre-flight: one CI-log read on that lib
   (run 323's verdict); if it bled, re-mint the m=1 coefficient receipt from P3 — the
   pin-green path exists (§4 N0 fallback).

## §6 THE HUNT LEDGER (what I attacked, what died)

* **Counterexample hunt:** rank-4 polar form over ℂ cannot split (rank ≤ 2 is the
  iff-bound for two-linear factorization; det = 1/16 ≠ 0). Every lattice leaf unit-dies
  or contradiction-dies (§4). NO COUNTEREXAMPLE at quadRing 1. **Statement TRUE.**
* **Hidden-hypothesis hunt:** none. P1 is binder-free; the only instance resolution is
  MvPolynomial's CommRing→CommMonoidWithZero for `Irreducible` — unambiguous; `quadRing`
  is an abbrev, so the elaboration target is literally `MvPolynomial (Fin 4) ℂ`. The
  `Irreducible` def itself is NOT in the pin cache (Core Mathlib, Algebra.RingTheory —
  ubiquitous, rc2-shipped); P4-class exposure only, mitigated by the name's age; the
  first corpus module to touch it will be the K01 drop — CI owns the final word.
* **Definition-drift hunt:** statement spelled identically at all four sites (§1);
  receipt monomial order = definition order (§2); consumer interfaces (probe §3-§4,
  quadTruncPoint's `hprime` binder, GSTZFamilyCompletion's `[NeZero m]` QP binders)
  consume the ROW, which P1 feeds through the probe's already-minted reduction receipts
  A-D. ZERO drift.
* **Boundary hunt:** `Irreducible (quadricForm 0)` is FALSE (X₀·X₁ factors) — the m = 1
  pin is the minimal true instance; the p < m scope of the gate is the same boundary.
  The frozen statements sit EXACTLY on the truth boundary; nothing true dodged, nothing
  false hidden.
* **Circularity spot-check:** nothing in the repo proves or assumes P1; the corpus modules
  take the row/gate as binders only (grep-clean: `Irreducible (quadricForm …)` appears in
  no active module; the §0-§1 HyperbolicPrimality substrate proves coefficient facts
  only). The K01 drop's cone {Mathlib, GSTQuadricRing, GSTQuadricSeeds,
  GSTQuadricTruncationZ, GSTHyperbolicPrimality} is acyclic.

## §7 DISPOSITIONS (for the Front K rows)

* **K01/K02:** fire. The battle plan (§4 lattice) + the §5 gap ledger are the route; mint
  the degree-additivity lemma (or ride the homogeneousComponent exit) FIRST; respell the
  dead ext name; use `constantCoeff` for ¬IsUnit; `Fin.sum_univ_two` for the P3 receipt.
* **K06 (P3):** the normalization equality `quadricForm 1 = X 0 * X 3 + X 1 * X 2` is
  defeq-honest — `Fin.sum_univ_two` + the two `rfl`-valued casts (quadCastLE_val /
  quadTail_val). Fire.
* **K05 (P2):** P1 needs no UFD instance; the transfer does. The pin gap stands; the
  probe's fallbacks (route to `Prime` directly, or mint the instance) remain the
  certified exits.
* **K07 (the discharge):** `quadricTruncationPrimality_discharged (m : ℕ) [NeZero m]`
  (K2 §4 frozen form) consumes the GENERAL battle — P1 alone is the m=1 row; K01's
  generalization to every m ≥ 1 is the SAME chase (each pair cross-splits, any two pairs
  clash — the "second pair reads 0 = 1" law), no induction needed.

**Banned-token sweep on this receipt: clean. Zero repo writes, zero git, zero lake.**

## §8 THE REPORT (berserker, 10 lines)

Hunted P1 to its four corners; the statement took every hit and stands.
The frozen statement `Irreducible (GSTQuadricRing.quadricForm 1)` is spelled identically
at probe :147/:162/:169, BRIEF :87, TODO row K01 — zero drift against
GSTQuadricRing.lean:101-104: quadricForm 1 = X 0 * X 3 + X 1 * X 2 in
MvPolynomial (Fin 4) ℂ, receipt order = definition order, coefficient ring ℂ.
TRUTH CERTIFIED: a degree-2 form factors iff two linear forms iff polar rank ≤ 2;
the pinned form carries rank 4 (det 1/16 ≠ 0) — irreducible over ℂ, no counterexample
exists; Gauss route and the hand-executed two-pair chase confirm independently.
The case lattice: N0 zero-factor (coeff X₀X₃ = 1 kills), N1a constant×degree-2 (unit,
satisfies the disjunction), N1b-i constant cascade (3 dead leaves), N1b-ii the two-branch
coefficient chase (b₀ = 0 / d₀ = 0 — both read 0 = 1 at pair (1,2)) — every leaf closes.
Boundary find: m = 0 is FALSE (X₀·X₁ factors — the two-point world); the m = 1 pin is the
minimal true instance and the freeze is EXACTLY on the truth boundary.
Gaps handed to the implementers: the pin's totalDegree_mul is ≤ only — degree additivity
must be minted (or ride the corpus's homogeneousComponent machinery);
`MvPolynomial.funext` is a dead name — respell to the pinned `MvPolynomial.ext` :537.
Verdict: FIRE, K01. The two-pair battle is sound, the statement is frozen-correct,
the counterexample does not exist.

— R8-K04, end of doubt receipt.
